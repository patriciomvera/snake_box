import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s22971 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008892084880637976) (lf 90117) (lf 90117)) (node (lf 11068532865974057410572) (lf 109958679838792) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1008921229322190992) (lf 7969930285327948841008) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712130791)) (node (node (lf 81000833945388945089052676) (lf 7379472334386467536924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4094009373) (lf 1035951066711900256) (lf 4094009373) (lf 4094009373)) (lf 16711885001) (lf 3260711)) (node (node (lf 10256524826167014998022) (lf 9150485875051465343020) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8412670172896167501956) (lf 7969741112153366380552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 123710025212113) (lf 3252619)) (node (node (lf 1318945) (lf 7822320312737077985344) (lf 1318945) (lf 1318945)) (node (lf 100344827939107644646129676) (lf 747685501624123412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 925797) (lf 1035933474257109003))) (node (node (node (lf 1597575) (lf 981890277923356696) (lf 1597575) (lf 1597575)) (node (lf 4228243499) (lf 1008918474234003532) (lf 4228243499) (lf 4228243499)) (lf 48933972254741) (lf 2105565)) (node (node (lf 81605370723245044590002182) (lf 8265042150715703230492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1441187618913386528) (lf 720652914045222924) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 999920078253867162) (lf 3522881)) (node (node (lf 48930482233353) (lf 8486484153190006341676) (lf 48930482233353) (lf 48930482233353)) (node (lf 40136939708425) (lf 7674737322161552801800) (lf 40136939708425) (lf 40136939708425)) (lf 9445746397716005191840) (lf 3359103)) (node (node (lf 123705863938193) (lf 9150539929242110165056) (lf 123705863938193) (lf 123705863938193)) (node (lf 8117504253868195217548) (lf 7231844335302459260950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7315742797) (lf 1117002667811340360))) (node (node (node (lf 13221568645) (lf 981896874993221656) (lf 13221568645) (lf 13221568645)) (node (lf 7583703085) (lf 8412724220483030745172) (lf 7583703085) (lf 7583703085)) (lf 14967054487) (lf 3482023)) (node (node (lf 1187857) (lf 954848890426392604) (lf 1187857) (lf 1187857)) (node (lf 13624713411) (lf 747672307484491784) (lf 13624713411) (lf 13624713411)) (lf 14832853205) (lf 3391829)) (node (node (lf 15944730714125) (lf 1116987273641803820) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286921) (lf 891789696731086860) (lf 5973286921) (lf 5973286921)) (lf 15906676963) (lf 119855827861528)) (node (node (lf 1417379) (lf 9150620994035402981440) (lf 1417379) (lf 1417379)) (node (lf 14027448523) (lf 8191246163922941165590) (lf 14027448523) (lf 14027448523)) (lf 7449960527) (lf 119855828041818))) (node (node (node (lf 110510650499205) (lf 119854284357656) (lf 110510650499205) (lf 110510650499205)) (node (lf 16577454263) (lf 1008926170412744794) (lf 16577454263) (lf 16577454263)) (lf 1777753) (lf 3227925)) (node (node (lf 14026940553) (lf 1116978477548781596) (lf 14026940553) (lf 14026940553)) (node (lf 125908377182403) (lf 8191029983444245594120) (lf 125908377182403) (lf 125908377182403)) (lf 15101321423) (lf 3375461)) (node (node (lf 4228128799) (lf 8412670160794827784246) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 8781442889593360089100) (lf 58829979623499) (lf 58829979623499)) (lf 1071983720075411622) (lf 1035922479140667403)) (node (node (lf 8486322024707295297670) (lf 8486484168583169130568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192777) (lf 7010555472807673069606) (lf 62128917192777) (lf 62128917192777)) (lf 811091) (lf 125351842578443)))) (node (node (node (node (lf 155659) (lf 1116978477548142616) (lf 155659) (lf 155659)) (node (lf 15906218155) (lf 8265096220299510841420) (lf 15906218155) (lf 15906218155)) (node (lf 6107603027) (lf 7674737355146901635140) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 112711552868493) (lf 7822239228152575868956) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228309023) (lf 1117015860944126048) (lf 4228309023) (lf 4228309023)) (lf 136904298930377) (lf 3391789)) (node (node (lf 12282159251) (lf 8412634126500250615852) (lf 12282159251) (lf 12282159251)) (node (lf 12027736542807803314182) (lf 7231916385199915925512) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 141302345490641) (lf 3449251)) (node (node (lf 53328528777241) (lf 900825486107148352) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912724082829) (lf 999887084514967572) (lf 114912724082829) (lf 114912724082829)) (lf 8121098313) (lf 1116998269764829248))) (node (node (node (lf 1335443) (lf 105560230330392) (lf 1335443) (lf 1335443)) (node (lf 7449600047) (lf 9150611993433217990732) (lf 7449600047) (lf 7449600047)) (lf 102762974726248130400518164) (lf 210014640652382)) (node (node (lf 1433745) (lf 900805694897848348) (lf 1433745) (lf 1433745)) (node (lf 106115691323553) (lf 909823889604427824) (lf 106115691323553) (lf 106115691323553)) (lf 1810525) (lf 3260743)) (node (node (lf 10404368998033136959498) (lf 8412724198492798189612) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5973286983) (lf 7969903241739952013320) (lf 5973286983) (lf 5973286983)) (lf 1859683) (lf 3473791)) (node (node (lf 1008894837821505680) (lf 981890278997311552) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8707854109071898083468) (lf 7305658333195195957270) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584194605) (lf 1117004866834595916))) (node (node (node (lf 1105927) (lf 112157300195352) (lf 1105927) (lf 1105927)) (node (lf 106114751783085) (lf 9150593983432754987092) (lf 106114751783085) (lf 106114751783085)) (lf 14967005383) (lf 3227913)) (node (node (lf 2214731785) (lf 8486484144393913319452) (lf 2214731785) (lf 2214731785)) (node (lf 14161600707) (lf 909801896485748744) (lf 14161600707) (lf 14161600707)) (lf 15101305037) (lf 3359067)) (node (node (lf 85837127663780156267462668) (lf 7822320307239519846454) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 114912455614601) (lf 999876089398591500) (lf 114912455614601) (lf 114912455614601)) (lf 1892455) (lf 126450682494987)) (node (node (lf 1876141) (lf 7822338331533634011208) (lf 1876141) (lf 1876141)) (node (lf 13893198023) (lf 7305631313796454940698) (lf 13893198023) (lf 13893198023)) (lf 16040902830) (lf 1035951066443415563))) (node (node (node (lf 109960357789828) (lf 123152819290136) (lf 109960357789828) (lf 109960357789828)) (node (lf 1107989974220062870) (lf 1026940568922259546) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 66526426865737) (lf 3277079)) (node (node (lf 7674638256168252833928) (lf 8264961094718503436332) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 125908377215173) (lf 6493974564656153624584) (lf 125908377215173) (lf 125908377215173)) (lf 1008928926708908190) (lf 3391851)) (node (node (lf 4228112407) (lf 981884781841825846) (lf 4228112407) (lf 4228112407)) (node (lf 8043708269824413548682) (lf 7674737324360576057356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584145509) (lf 900819990092513334)) (node (node (lf 401417) (lf 8412724213885960978504) (lf 401417) (lf 401417)) (node (lf 101553901350691461298454544) (lf 7969876236634862157862) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023635) (lf 126452897808486)))) (node (node (node (node (lf 548883) (lf 94565113888792) (lf 548883) (lf 548883)) (node (lf 130304007577741) (lf 9150539935839179931724) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 8191327254005001420868) (lf 14295916739) (lf 14295916739)) (lf 16712130777)) (node (node (lf 6346382602072256233604) (lf 7379562406379015110684) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953575583) (lf 9150621013826612281444) (lf 12953575583) (lf 12953575583)) (lf 12765570287955625000986) (lf 3244337)) (node (node (lf 13745439023113) (lf 8043735273822407524396) (lf 13745439023113) (lf 13745439023113)) (node (lf 127007083520195) (lf 7674701293364533772296) (lf 127007083520195) (lf 127007083520195)) (lf 123709890961569) (lf 3219847)) (node (node (lf 87045020344130017658339344) (lf 8265060184905422045248) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 121510062301381) (lf 891820483057057812) (lf 121510062301381) (lf 121510062301381)) (lf 61030076604459) (lf 1008916276754251848))) (node (node (node (lf 872488965) (lf 954873077803057176) (lf 872488965) (lf 872488965)) (node (lf 16040468655) (lf 1117004865827848268) (lf 16040468655) (lf 16040468655)) (lf 118761551708356) (lf 17249018081)) (node (node (lf 1695883) (lf 8265060165114212745244) (lf 1695883) (lf 1695883)) (node (lf 17248559265) (lf 5903588682303826657288) (lf 17248559265) (lf 17248559265)) (lf 6241869853) (lf 3440973)) (node (node (lf 120407060603027) (lf 9150593961442522431532) (lf 120407060603027) (lf 120407060603027)) (node (lf 5436416069) (lf 675616911396077580) (lf 5436416069) (lf 5436416069)) (lf 15369789635) (lf 85770966892555)) (node (node (lf 1008911880453062800) (lf 8486511185782886891584) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6376005711) (lf 7969786155846221561878) (lf 6376005711) (lf 6376005711)) (lf 15906676941) (lf 1035944471588290644))) (node (node (node (lf 581639) (lf 1026937269984591896) (lf 581639) (lf 581639)) (node (lf 97318457409680) (lf 1035944469642133588) (lf 97318457409680) (lf 97318457409680)) (lf 14966907031) (lf 3195149)) (node (node (lf 5436088337) (lf 8486511165991677591580) (lf 5436088337) (lf 5436088337)) (node (lf 1613893) (lf 1071931485487005704) (lf 1613893) (lf 1613893)) (lf 14832738461) (lf 3490139)) (node (node (lf 121506572230797) (lf 900819988146356278) (lf 121506572230797) (lf 121506572230797)) (node (lf 119310502109321) (lf 7674521151578461880332) (lf 119310502109321) (lf 119310502109321)) (lf 61029808136231) (lf 819740903148535836)) (node (node (lf 6912663591) (lf 9150503904843137646664) (lf 6912663591) (lf 6912663591)) (node (lf 16040714439) (lf 7305658338692754096160) (lf 16040714439) (lf 16040714439)) (lf 7584211025) (lf 1117015860944044043))) (node (node (node (lf 614411) (lf 125351842578456) (lf 614411) (lf 614411)) (node (lf 16644571318) (lf 1035947768579670106) (lf 16644571318) (lf 16644571318)) (lf 53332287234073) (lf 3490073)) (node (node (lf 10403111059) (lf 8412580083304722071596) (lf 10403111059) (lf 10403111059)) (node (lf 117111747289221) (lf 7674566185375712411656) (lf 117111747289221) (lf 117111747289221)) (lf 53332689952801) (lf 3539307)) (node (node (lf 14966595743) (lf 1008906379203444790) (lf 14966595743) (lf 14966595743)) (node (lf 1679437) (lf 720658405899026452) (lf 1679437) (lf 1679437)) (lf 8121098343) (lf 1035927978913873974)) (node (node (lf 11611234467) (lf 9150593976835685220424) (lf 11611234467) (lf 11611234467)) (node (lf 123709085573321) (lf 8191327237512327004198) (lf 123709085573321) (lf 123709085573321)) (lf 958565) (lf 1117019159478976523)))) (node (node (node (node (lf 1335429) (lf 981884780365135896) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 981896876469731404) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 8781623070961850581072) (lf 1728659) (lf 1728659)) (lf 892989)) (node (node (lf 7527046286980775231620) (lf 8412580074508629049372) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1581121) (lf 126451354255462) (lf 1581121) (lf 1581121)) (lf 122610245066955) (lf 3375425)) (node (node (lf 48929945346057) (lf 954857686519414828) (lf 48929945346057) (lf 48929945346057)) (node (lf 1646665) (lf 7674728314962298044424) (lf 1646665) (lf 1646665)) (lf 141302345441441) (lf 3441021)) (node (node (lf 106113677910173) (lf 8265096213702441074752) (lf 106113677910173) (lf 106113677910173)) (node (lf 130306155323533) (lf 999907975236206612) (lf 130306155323533) (lf 130306155323533)) (lf 13355929156955920744490) (lf 1035937872303685643))) (node (node (node (lf 4630618117) (lf 109958276907032) (lf 4630618117) (lf 4630618117)) (node (lf 12819226791) (lf 8486484175180238897236) (lf 12819226791) (lf 12819226791)) (lf 14564352199) (lf 3195139)) (node (node (lf 1433759) (lf 8265096193911231774748) (lf 1433759) (lf 1433759)) (node (lf 4765294659) (lf 7305541231908302716936) (lf 4765294659) (lf 4765294659)) (lf 6241820749) (lf 3211601)) (node (node (lf 8043492070650799079562) (lf 1035922479409578028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4899512329) (lf 765688905285664780) (lf 4899512329) (lf 4899512329)) (lf 1035953273856082082) (lf 105562176487448)) (node (node (lf 1859747) (lf 1026926275271098432) (lf 1859747) (lf 1859747)) (node (lf 7449731147) (lf 7969876227838769135638) (lf 7449731147) (lf 7449731147)) (lf 1957999) (lf 1008926172358901850))) (node (node (node (lf 1630343) (lf 1117009263874179096) (lf 1630343) (lf 1630343)) (node (lf 34638307680295) (lf 1117009263874359380) (lf 34638307680295) (lf 34638307680295)) (lf 1108007568621060246) (lf 3260687)) (node (node (lf 11879456909) (lf 1026906484464451612) (lf 11879456909) (lf 11879456909)) (node (lf 112713432342723) (lf 7231799291609604079624) (lf 112713432342723) (lf 112713432342723)) (lf 12913153249393756454942) (lf 3408225)) (node (node (lf 120956816408716) (lf 8265060179407863906358) (lf 120956816408716) (lf 120956816408716)) (node (lf 972888033719779464) (lf 7674566187574735667212) (lf 972888033719779464) (lf 972888033719779464)) (lf 131407143297191) (lf 1035913683047514123)) (node (node (lf 819750800901554310) (lf 954873079279550536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843434569) (lf 7674701306558673305632) (lf 62127843434569) (lf 62127843434569)) (lf 13577312605488510795824) (lf 125353386131556))) (node (node (node (lf 1663115) (lf 1117019159478976536) (lf 1663115) (lf 1663115)) (node (lf 12752076954) (lf 1117012562409291866) (lf 12752076954) (lf 12752076954)) (lf 14564368585) (lf 3522845)) (node (node (lf 83418980732527781374738436) (lf 8412616112101741101100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7822338331541218279556) (lf 7010510420318724866056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 12986944728738600517664) (lf 3457393)) (node (node (lf 12819095703) (lf 1035927977370370102) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 936831191234035732) (lf 44535388872717) (lf 44535388872717)) (lf 991335) (lf 900825487919087680)) (node (node (lf 33538393350187) (lf 9150611991234194735176) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085524113) (lf 7969876242132420296752) (lf 123709085524113) (lf 123709085524113)) (lf 8121147495) (lf 136348502524016))))) (node (node (node (node (node (lf 155653) (lf 1026906483658555416) (lf 155653) (lf 155653)) (node (lf 11879686315) (lf 1117002666804592712) (lf 11879686315) (lf 11879686315)) (node (lf 1008921229322158224) (lf 8191327243009885143088) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2040055)) (node (node (lf 81000834017446539126980612) (lf 8043555121041219354652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1564735) (lf 1035951067114553440) (lf 1564735) (lf 1564735)) (lf 123709622493385) (lf 3309863)) (node (node (lf 10256632912558071889926) (lf 7822338316140471222316) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 56630151028807) (lf 7305676339897124077576) (lf 56630151028807) (lf 56630151028807)) (lf 123710025179345) (lf 3375481)) (node (node (lf 53328528793629) (lf 8412616123096857378880) (lf 53328528793629) (lf 53328528793629)) (node (lf 114912724082885) (lf 792721498568917012) (lf 114912724082885) (lf 114912724082885)) (lf 8121000009) (lf 105562176831552))) (node (node (node (lf 1204363) (lf 1008911876090232856) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 9150593979034708475980) (lf 7449468971) (lf 7449468971)) (lf 102762974726248130400632900) (lf 1941725)) (node (node (lf 1187979) (lf 8412616103305648078876) (lf 1187979) (lf 1187979)) (node (lf 12953575601) (lf 792710508083281932) (lf 12953575601) (lf 12953575601)) (lf 999920078253801626) (lf 3547567)) (node (node (lf 10330573015638421454868) (lf 981879283881033772) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 48933703852103) (lf 7969885227341442498568) (lf 48933703852103) (lf 48933703852103)) (lf 9445746397716005126304) (lf 3383707)) (node (node (lf 123708011454621) (lf 8265123235300205346880) (lf 123708011454621) (lf 123708011454621)) (node (lf 8707800064226900869260) (lf 7969714098252183502870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315742765) (lf 1026932874287022156))) (node (node (node (lf 1155205) (lf 1008918473160097816) (lf 1155205) (lf 1155205)) (node (lf 62126769446957) (lf 8486511196778003169364) (lf 62126769446957) (lf 62126769446957)) (lf 16577667271) (lf 3514795)) (node (node (lf 1140957193) (lf 9150539909450900865052) (lf 1140957193) (lf 1140957193)) (node (lf 14161584323) (lf 792708304429285384) (lf 14161584323) (lf 14161584323)) (lf 14832853197) (lf 3424597)) (node (node (lf 18143888187405) (lf 1116987273641852972) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912455614661) (lf 909804095509004300) (lf 114912455614661) (lf 114912455614661)) (lf 15369789637) (lf 123154362794008)) (node (node (lf 15369347235) (lf 105560633327680) (lf 15369347235) (lf 15369347235)) (node (lf 14027448519) (lf 7674755344256643710998) (lf 14027448519) (lf 14027448519)) (lf 7449960495) (lf 1117012563415990362))) (node (node (node (lf 79174032212100) (lf 1117012562409111576) (lf 79174032212100) (lf 79174032212100)) (node (lf 12282290327) (lf 1008926170815397978) (lf 12282290327) (lf 12282290327)) (lf 53332287332425) (lf 3162391)) (node (node (lf 11879587985) (lf 1116978477548830748) (lf 11879587985) (lf 11879587985)) (node (lf 117111747322053) (lf 5903651732698609958920) (lf 117111747322053) (lf 117111747322053)) (lf 15101321375) (lf 3424613)) (node (node (lf 6375612447) (lf 8265123229802647207990) (lf 6375612447) (lf 6375612447)) (node (lf 99740291179273090748661770) (lf 7674701295563557027852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1108012517094375590) (lf 1116987274648551468)) (node (node (lf 3288653833) (lf 981894677043822664) (lf 3288653833) (lf 3288653833)) (node (lf 53331750363153) (lf 7305703377987562766374) (lf 53331750363153) (lf 53331750363153)) (lf 679987) (lf 1117018060974129252)))) (node (node (node (node (lf 286731) (lf 900814488306286616) (lf 286731) (lf 286731)) (node (lf 130303739125901) (lf 8412670172889455689804) (lf 130303739125901) (lf 130303739125901)) (node (lf 5704933395) (lf 7969885260326791331908) (lf 5704933395) (lf 5704933395)) (lf 2023607)) (node (node (lf 112710479093893) (lf 8043600157037493141532) (lf 112710479093893) (lf 112710479093893)) (node (lf 11732417495893667069982) (lf 1117015860944175200) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1117015867454554312) (lf 3457325)) (node (node (lf 12282224791) (lf 918828889097732140) (lf 12282224791) (lf 12282224791)) (node (lf 12027736546106405347334) (lf 7305703361494888349704) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 123710025113761) (lf 3506553)) (node (node (lf 53330676293661) (lf 9150485886046581620800) (lf 53330676293661) (lf 53330676293661)) (node (lf 130305886871749) (lf 792724797103849492) (lf 130305886871749) (lf 130305886871749)) (lf 991345) (lf 1116998268757737483))) (node (node (node (lf 1597587) (lf 105560632983576) (lf 1597587) (lf 1597587)) (node (lf 11879702699) (lf 1035940071998275660) (lf 11879702699) (lf 11879702699)) (lf 121510599237829) (lf 210014640652350)) (node (node (lf 1695889) (lf 9150485866255372320796) (lf 1695889) (lf 1695889)) (node (lf 141300197744801) (lf 999895882152001584) (lf 141300197744801) (lf 141300197744801)) (lf 6510321755) (lf 3342663)) (node (node (lf 10671595675) (lf 8486511174787770613804) (lf 10671595675) (lf 10671595675)) (node (lf 48933166964745) (lf 7969930263337716285448) (lf 48933166964745) (lf 48933166964745)) (lf 7181475939) (lf 3506559)) (node (node (lf 1008911880453079196) (lf 981890279399964736) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1695823) (lf 7674593214670058078230) (lf 1695823) (lf 1695823)) (lf 7315693645) (lf 981901276059746388))) (node (node (node (lf 73735) (lf 112157702848536) (lf 73735) (lf 73735)) (node (lf 106114751766673) (lf 1026937270387376212) (lf 106114751766673) (lf 106114751766673)) (lf 14967005335) (lf 3260681)) (node (node (lf 3288473609) (lf 981870488190664732) (lf 3288473609) (lf 3288473609)) (node (lf 15235342531) (lf 936823494652624904) (lf 15235342531) (lf 15235342531)) (lf 15101304989) (lf 3391835)) (node (node (lf 85837127663781805736230924) (lf 8265042165009354391606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119310502125705) (lf 1071933684510261260) (lf 119310502125705) (lf 119310502125705)) (lf 7449927751) (lf 9060614168)) (node (node (lf 1876101) (lf 8412634141893413404744) (lf 1876101) (lf 1876101)) (node (lf 14966972619) (lf 7305793443383040573466) (lf 14966972619) (lf 14966972619)) (lf 16040706222) (lf 123154362876000))) (node (node (node (lf 106507) (lf 1117015860944044056) (lf 106507) (lf 106507)) (node (lf 1581239) (lf 1026940569324912730) (lf 1581239) (lf 1581239)) (lf 48933972287513) (lf 3293463)) (node (node (lf 1204243) (lf 7379562415175108132908) (lf 1204243) (lf 1204243)) (node (lf 117111478853765) (lf 7010483398720960593928) (lf 117111478853765) (lf 117111478853765)) (lf 1843297) (lf 3441003)) (node (node (lf 6375596055) (lf 9150566945342316298294) (lf 6375596055) (lf 6375596055)) (node (lf 927853687049044106) (lf 7969903243938975268876) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121016421) (lf 954863185621057590)) (node (node (lf 1400875) (lf 8486511190180933402696) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461164236816) (lf 7674737338654227218470) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859795) (lf 126451354222603)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94565516541976) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906218125) (lf 8265123241897275113548) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 7969930297422576746566) (lf 14295916691) (lf 14295916691)) (lf 17249018073)) (node (node (lf 7526974222789667537028) (lf 7822284264148849655836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819292335) (lf 125351842627684) (lf 12819292335) (lf 12819292335)) (lf 12765570287955624935450) (lf 3162431)) (node (node (lf 48929945346069) (lf 8265096202707324796972) (lf 48929945346069) (lf 48929945346069)) (node (lf 15503794375) (lf 7969849198544423469064) (lf 15503794375) (lf 15503794375)) (lf 123709890896033) (lf 3375485)) (node (node (lf 87046200935750735069642768) (lf 8412634137495366893632) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 130306155323589) (lf 936856480001851412) (lf 130306155323589) (lf 130306155323589)) (lf 13355938164705535475786) (lf 1008916274136809483))) (node (node (node (lf 1409359877) (lf 1008916274136809496) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 1117004865827897420) (lf 11745452199) (lf 11745452199)) (lf 120960574963908) (lf 17249018049)) (node (node (lf 1302663) (lf 918820093407363100) (lf 1302663) (lf 1302663)) (node (lf 141300197630113) (lf 6124949611188743929864) (lf 141300197630113) (lf 141300197630113)) (lf 6510321749) (lf 3457357)) (node (node (lf 14698127515) (lf 1026915280154820652) (lf 14698127515) (lf 14698127515)) (node (lf 44535120437257) (lf 693631310173995020) (lf 44535120437257) (lf 44535120437257)) (lf 15369789603) (lf 100064618266635)) (node (node (lf 2886000675) (lf 1008911876761583680) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 7674701301061115166742) (lf 7449747535) (lf 7449747535)) (lf 15906676909) (lf 1035944469373550603))) (node (node (node (lf 1122439) (lf 1035944469373550616) (lf 1122439) (lf 1122439)) (node (lf 105564995960976) (lf 1035944470044786772) (lf 105564995960976) (lf 105564995960976)) (lf 16577519767) (lf 3244301)) (node (node (lf 5436219409) (lf 1008892085552283676) (lf 5436219409) (lf 5436219409)) (node (lf 46734412161093) (lf 5903633718300100444168) (lf 46734412161093) (lf 46734412161093)) (lf 1826911) (lf 3318163)) (node (node (lf 87971467575436) (lf 900819988549009462) (lf 87971467575436) (lf 87971467575436)) (node (lf 972891882211819716) (lf 7969669056758351577100) (lf 972891882211819716) (lf 972891882211819716)) (lf 131407143526567) (lf 954848891969896476)) (node (node (lf 88859811120685952352403462) (lf 8265096218100487585864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 7674593220167616217120) (lf 16040845519) (lf 16040845519)) (lf 7584210993) (lf 1117015862219309152))) (node (node (node (lf 1155211) (lf 1117018059967332376) (lf 1155211) (lf 1155211)) (node (lf 12819194011) (lf 9150621008329054142554) (lf 12819194011) (lf 12819194011)) (lf 66526963769369) (lf 3162395)) (node (node (lf 14161240211) (lf 864785693971841068) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 7969714090555602108424) (lf 125907840311429) (lf 125907840311429)) (lf 53332555735073) (lf 3285391)) (node (node (lf 10671579287) (lf 9150593966940080570422) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 747680004065902612) (lf 44535388921925) (lf 44535388921925)) (lf 7584145481) (lf 100064618741814)) (node (node (lf 11745452195) (lf 8486529204579442917448) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556937) (lf 7969903260431649685546) (lf 123709085556937) (lf 123709085556937)) (lf 958549) (lf 1117019160754192486)))) (node (node (node (node (lf 1597573) (lf 1008906378532012056) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 9150566957436944203852) (lf 4228259887) (lf 4228259887)) (lf 14698569923) (lf 761917)) (node (node (lf 253969) (lf 8486367050803601473564) (lf 253969) (lf 253969)) (node (lf 35738356162593) (lf 1117019159479009382) (lf 35738356162593) (lf 35738356162593)) (lf 122610245066907) (lf 3408193)) (node (node (lf 18143619751945) (lf 9150539918246993887276) (lf 18143619751945) (lf 18143619751945)) (node (lf 44535120453701) (lf 7969876220142187741192) (lf 44535120453701) (lf 44535120453701)) (lf 141302345375905) (lf 3473789)) (node (node (lf 123705863954589) (lf 8412670166292385923136) (lf 123705863954589) (lf 123705863954589)) (node (lf 121509793800333) (lf 936859778536783892) (lf 121509793800333) (lf 121509793800333)) (lf 1941613) (lf 109960223391816))) (node (node (node (lf 4630683653) (lf 109958679560216) (lf 4630683653) (lf 4630683653)) (node (lf 16040452263) (lf 981901274113589332) (lf 16040452263) (lf 16040452263)) (lf 14564352151) (lf 3252619)) (node (node (lf 1695903) (lf 8412670146501176623132) (lf 1695903) (lf 1695903)) (node (lf 5033746499) (lf 7969624018563054534664) (lf 5033746499) (lf 5033746499)) (lf 6241820701) (lf 3244369)) (node (node (lf 1286173) (lf 1035922479812231212) (lf 1286173) (lf 1286173)) (node (lf 5973352521) (lf 792710503452540940) (lf 5973352521) (lf 5973352521)) (lf 1876069) (lf 109960223064088)) (node (node (lf 11476983971) (lf 1026926275673751616) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 8191237156723686408214) (lf 6375989319) (lf 6375989319)) (lf 7584211051) (lf 1026940570868416602))) (node (node (node (lf 1122313) (lf 1008926169741606936) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 1117009263874408532) (lf 34638307581975) (lf 34638307581975)) (lf 1108004269683425430) (lf 3293455)) (node (node (lf 14026940557) (lf 9150611967044938924060) (lf 14026940557) (lf 14026940557)) (node (lf 117111478853827) (lf 7305586267904576503816) (lf 117111478853827) (lf 117111478853827)) (lf 15101321435) (lf 3440993)) (node (node (lf 120957017759884) (lf 9150503894947532996662) (lf 120957017759884) (lf 120957017759884)) (node (lf 972891882211819656) (lf 7969714092754625363980) (lf 972891882211819656) (lf 972891882211819656)) (lf 135805189808295) (lf 85770967580700)) (node (node (lf 1035923583015338118) (lf 954873079682203720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 7674728328156437577760) (lf 53331750395977) (lf 53331750395977)) (lf 974965) (lf 125353654567012))) (node (node (node (lf 1155085) (lf 7517061144) (lf 1155085) (lf 1155085)) (node (lf 1392794) (lf 1026943867457142880) (lf 1392794) (lf 1392794)) (lf 16711885013) (lf 3211553)) (node (node (lf 10182981046450943836164) (lf 8486403088396713525292) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8412634141899923931268) (lf 7231871349203642138632) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 12986944728738600452128) (lf 3482023)) (node (node (lf 14966579351) (lf 9150620988537844842550) (lf 14966579351) (lf 14966579351)) (node (lf 100344827939109294114947140) (lf 972859988789870612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 843849) (lf 981890280943468608)) (node (node (lf 26941055131661) (lf 1035937872572366920) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322191048) (lf 7674737344151785357360) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8121147447) (lf 136348770959472))))) (node (node (node (node (node (lf 286725) (lf 1035913683047514136) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 1117002666804641864) (lf 97318390292621) (lf 97318390292621)) (node (lf 1008921229187940496) (lf 8781623053369664536624) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16712130743)) (node (node (lf 95118293082253) (lf 9150359765465805717532) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362592311) (lf 9150621011627589025888) (lf 4362592311) (lf 4362592311)) (lf 136904298930389) (lf 3195179)) (node (node (lf 10256632915856673923078) (lf 8043699245025388494892) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12027628456416746422278) (lf 7969759126551875895304) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 141302345490649) (lf 3408249)) (node (node (lf 53328528793625) (lf 8486403099391829803072) (lf 53328528793625) (lf 53328528793625)) (node (lf 121510062301387) (lf 891800691847462932) (lf 121510062301387) (lf 121510062301387)) (lf 991333) (lf 105562176880704))) (node (node (node (lf 1335435) (lf 1026926274868150296) (lf 1335435) (lf 1335435)) (node (lf 4228243495) (lf 1026932872340865100) (lf 4228243495) (lf 4228243495)) (lf 102762974726248130400632852) (lf 17181802716)) (node (node (lf 1187975) (lf 8486403079600620503068) (lf 1187975) (lf 1187975)) (node (lf 12953575585) (lf 792721503199559712) (lf 12953575585) (lf 12953575585)) (lf 990912328639266970) (lf 3162439)) (node (node (lf 10330573015638421438472) (lf 981879284283686956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 5436416071) (lf 8191246156226359771144) (lf 5436416071) (lf 5436416071)) (lf 9445746397715736690848) (lf 3408255)) (node (node (lf 123708011454609) (lf 8412697187890150195264) (lf 123708011454609) (lf 123708011454609)) (node (lf 8707854109071898132620) (lf 8191075027137100775446) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194661) (lf 1035940073541779532))) (node (node (node (lf 13221601413) (lf 1026932871938015256) (lf 13221601413) (lf 13221601413)) (node (lf 7583834161) (lf 1008922871877861460) (lf 7583834161) (lf 7583834161)) (lf 14564253847) (lf 3383707)) (node (node (lf 2214731789) (lf 8265123215508996046876) (lf 2214731789) (lf 2214731789)) (node (lf 15235326147) (lf 882780298318872584) (lf 15235326147) (lf 15235326147)) (lf 14832853149) (lf 3473749)) (node (node (lf 85837127663781805736280084) (lf 8043645207327418089526) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 110514274869385) (lf 936825693675880460) (lf 110514274869385) (lf 110514274869385)) (lf 15906676933) (lf 125353386082328)) (node (node (lf 1876131) (lf 1116998268758081600) (lf 1876131) (lf 1876131)) (node (lf 14966989007) (lf 7969930271034297679894) (lf 14966989007) (lf 14966989007)) (lf 7449927759) (lf 1117012563684425818))) (node (node (node (lf 900799099506311300) (lf 1026943867054456856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16577388711) (lf 9150593986731289870426) (lf 16577388711) (lf 16577388711)) (lf 66526963769429) (lf 3211543)) (node (node (lf 14027071633) (lf 7379517379178834346028) (lf 14027071633) (lf 14027071633)) (node (lf 125907840344261) (lf 7305604282303086018568) (lf 125907840344261) (lf 125907840344261)) (lf 14967070927) (lf 3506533)) (node (node (lf 2080595991) (lf 8412697182392592056374) (lf 2080595991) (lf 2080595991)) (node (lf 120410416455883) (lf 7305793435686459179020) (lf 120410416455883) (lf 120410416455883)) (lf 1108016365720617126) (lf 1116987274916986924)) (node (node (lf 401447) (lf 981894677446475848) (lf 401447) (lf 401447)) (node (lf 101553310987325458780586000) (lf 7969786164642314584102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13651122103079349665842) (lf 1117018061242564708)))) (node (node (node (node (lf 548875) (lf 981879282806915096) (lf 548875) (lf 548875)) (node (lf 11879686285) (lf 954875278302806092) (lf 11879686285) (lf 11879686285)) (node (lf 1745107) (lf 7969903274725300846660) (lf 1745107) (lf 1745107)) (lf 2039929)) (node (node (lf 112711552835717) (lf 8264961085922410414108) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953575607) (lf 1035953265735155812) (lf 12953575607) (lf 12953575607)) (lf 1794139) (lf 3506477)) (node (node (lf 819742003734659206) (lf 918828889500385324) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12027736546106338197510) (lf 7969786148149640167432) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141302345490593) (lf 3539321)) (node (node (lf 53328528744465) (lf 7822338327135587500096) (lf 53328528744465) (lf 53328528744465)) (node (lf 112713566560397) (lf 972868784883023892) (lf 112713566560397) (lf 112713566560397)) (lf 925769) (lf 918844284206678088))) (node (node (node (lf 1597603) (lf 1116998268757737496) (lf 1597603) (lf 1597603)) (node (lf 11879702695) (lf 9150621000632472748108) (lf 11879702695) (lf 11879702695)) (lf 990910679573217476) (lf 210014640521278)) (node (node (lf 1302667) (lf 7822338307344378200092) (lf 1302667) (lf 1302667)) (node (lf 12953460897) (lf 630578715964833800) (lf 12953460897) (lf 12953460897)) (lf 6241869909) (lf 3195211)) (node (node (lf 120407194837147) (lf 1008900881645305900) (lf 120407194837147) (lf 120407194837147)) (node (lf 4899528713) (lf 8191291192222633558024) (lf 4899528713) (lf 4899528713)) (lf 7181492323) (lf 3539327)) (node (node (lf 8265006124671624773776) (lf 9150566950839874437184) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436465227) (lf 7969741119849947774998) (lf 5436465227) (lf 5436465227)) (lf 7315693613) (lf 1008922873824018516))) (node (node (node (lf 188423) (lf 1117004865827602456) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 1026937270790029396) (lf 864788446912544912) (lf 864788446912544912)) (lf 14161600663) (lf 3326217)) (node (node (lf 5435957257) (lf 9150566931048665137180) (lf 5435957257) (lf 5435957257)) (node (lf 14161633475) (lf 972852292208459784) (lf 14161633475) (lf 14161633475)) (lf 14832804045) (lf 3440987)) (node (node (lf 88521223397517) (lf 8412616117599299239990) (lf 88521223397517) (lf 88521223397517)) (node (lf 119311039013061) (lf 7231799293808627335180) (lf 119311039013061) (lf 119311039013061)) (lf 7449927719) (lf 136348502523928)) (node (node (lf 125355869618308) (lf 8486421118188385828936) (lf 125355869618308) (lf 125355869618308)) (node (lf 16040714443) (lf 7969885237237047148570) (lf 16040714443) (lf 16040714443)) (lf 131407076245678) (lf 123154362925152))) (node (node (node (lf 221195) (lf 1035953265466703896) (lf 221195) (lf 221195)) (node (lf 2039991) (lf 9150612001129799385178) (lf 2039991) (lf 2039991)) (lf 66526426865689) (lf 3326231)) (node (node (lf 1543675923) (lf 8043645201829859950636) (lf 1543675923) (lf 1543675923)) (node (lf 125907571875973) (lf 7231844327605877866504) (lf 125907571875973) (lf 125907571875973)) (lf 53332690051105) (lf 3457387)) (node (node (lf 10805829787) (lf 8412724203990356328502) (lf 10805829787) (lf 10805829787)) (node (lf 981897982156300426) (lf 7969930265536739541004) (lf 981897982156300426) (lf 981897982156300426)) (lf 6913040457) (lf 981884783385329718)) (node (node (lf 10994466657705893576714) (lf 1008916274808094792) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912858317001) (lf 7969885243834116915238) (lf 114912858317001) (lf 114912858317001)) (lf 16510632146) (lf 1117019159478976519)))) (node (node (node (node (lf 1106053) (lf 1116987273641295896) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 8412697194487219961932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794259) (lf 7969930299621600002122) (lf 1794259) (lf 1794259)) (lf 140754200477912)) (node (node (lf 7527046280383705464964) (lf 8043645193033766928412) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819292319) (lf 1117018059967381604) (lf 12819292319) (lf 12819292319)) (lf 12765561280206010400794) (lf 3309887)) (node (node (lf 18143619768329) (lf 8412670155297269645356) (lf 18143619768329) (lf 18143619768329)) (node (lf 15503843527) (lf 7305793433487435923464) (lf 15503843527) (lf 15503843527)) (lf 141302345441489) (lf 3391869)) (node (node (lf 87046201075363972919820304) (lf 918839884616663104) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912724033677) (lf 936857579513495572) (lf 114912724033677) (lf 114912724033677)) (lf 13355938164705535475754) (lf 1026930675263766600))) (node (node (node (lf 4630585349) (lf 1026930672914726936) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 8265123246295321624660) (lf 12819226795) (lf 12819226795)) (lf 120960776315076) (lf 17248821441)) (node (node (lf 1433735) (lf 9150503880653881835548) (lf 1433735) (lf 1433735)) (node (lf 1153027620231053472) (lf 6493884492663606050824) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 6510321741) (lf 3490125)) (node (node (lf 14698143899) (lf 1026915280557473836) (lf 14698143899) (lf 14698143899)) (node (lf 5973286981) (lf 720652908340871180) (lf 5973286981) (lf 5973286981)) (lf 15504007363) (lf 85770966892568)) (node (node (lf 1368227) (lf 1008911877164236864) (lf 1368227) (lf 1368227)) (node (lf 5302214727) (lf 7453367393773962166294) (lf 5302214727) (lf 5302214727)) (lf 15906480301) (lf 116557293158484))) (node (node (node (lf 1237127) (lf 116555346771992) (lf 1237127) (lf 1237127)) (node (lf 105564995944592) (lf 9150621005030519259220) (lf 105564995944592) (lf 105564995944592)) (lf 1108007568621060294) (lf 3162383)) (node (node (lf 9731940489) (lf 1008892085954936860) (lf 9731940489) (lf 9731940489)) (node (lf 55531042054213) (lf 6124994647185017716744) (lf 55531042054213) (lf 55531042054213)) (lf 6510338139) (lf 3342687)) (node (node (lf 120957017759898) (lf 9150485880549023481910) (lf 120957017759898) (lf 120957017759898)) (node (lf 7969930299079227113608) (lf 7305604284502109274124) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 127008828350631) (lf 1026906486007955484)) (node (node (lf 127005875298467) (lf 8412670170690432434248) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 8191102054232423186464) (lf 1712209) (lf 1712209)) (lf 62129856716849) (lf 1035953267681312868))) (node (node (node (lf 1269899) (lf 126450951569432) (lf 1269899) (lf 1269899)) (node (lf 1556650) (lf 119854284488794) (lf 1556650) (lf 1556650)) (lf 66526426767385) (lf 3244315)) (node (node (lf 115459056910483) (lf 9150449846254446313516) (lf 115459056910483) (lf 115459056910483)) (node (lf 125908377182341) (lf 8191075019440519381000) (lf 125908377182341) (lf 125908377182341)) (lf 53332287299617) (lf 3375473)) (node (node (lf 12819095707) (lf 1026920778115612726) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 792716001010696212) (lf 44535388921869) (lf 44535388921869)) (lf 925799) (lf 1116992772206690358)) (node (node (lf 783720904639398026) (lf 1026930673317609544) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724066449) (lf 7969930282029413957674) (lf 114912724066449) (lf 114912724066449)) (lf 2023543) (lf 7517061131)))) (node (node (node (node (lf 1204359) (lf 1116992771199516696) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 8412724216084984234060) (lf 7449485359) (lf 7449485359)) (lf 14698569875) (lf 1711431637323710524)) (node (node (lf 647185) (lf 864776897878818844) (lf 647185) (lf 647185)) (node (lf 1441187619047702576) (lf 1117019159479058534) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 122610245001371) (lf 3440961)) (node (node (lf 48930482233365) (lf 8265123224305089069100) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933166964805) (lf 8781532959386884407304) (lf 48933166964805) (lf 48933166964805)) (lf 9445746397716005191888) (lf 3506557)) (node (node (lf 123708011454623) (lf 954868681233039424) (lf 123708011454623) (lf 123708011454623)) (node (lf 130305886822541) (lf 6125039690877872898070) (lf 130305886822541) (lf 130305886822541)) (lf 7584194667) (lf 109960491827272))) (node (node (node (lf 9463472261) (lf 1117002666804314136) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 981901274516242516) (lf 16040583343) (lf 16040583343)) (lf 14967054535) (lf 3318163)) (node (node (lf 1695919) (lf 8486457122796149047324) (lf 1695919) (lf 1695919)) (node (lf 5570617411) (lf 675614712372822024) (lf 5570617411) (lf 5570617411)) (lf 6241755165) (lf 3342673)) (node (node (lf 18143888236565) (lf 9150620983040286703660) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852041) (lf 855760899175251980) (lf 48933703852041) (lf 48933703852041)) (lf 7315693637) (lf 112159246352408)) (node (node (lf 15235080355) (lf 9150611986836148224064) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 7674737329858134196246) (lf 7449731143) (lf 7449731143)) (lf 7584211047) (lf 1035947770123173978))) (node (node (node (lf 4899151881) (lf 1026940568519524376) (lf 4899151881) (lf 4899151881)) (node (lf 12819292327) (lf 8412724223781565628506) (lf 12819292327) (lf 12819292327)) (lf 1108007568620961942) (lf 3326223)) (node (node (lf 10805715081) (lf 1035913683719208988) (lf 10805715081) (lf 10805715081)) (node (lf 125907571876035) (lf 7674521149379438624776) (lf 125907571876035) (lf 125907571876035)) (lf 123710025195727) (lf 3490145)) (node (node (lf 1302559) (lf 8043735279319965663286) (lf 1302559) (lf 1302559)) (node (lf 972891882211803272) (lf 6494001588452941152268) (lf 972891882211803272) (lf 972891882211803272)) (lf 1108016365720846534) (lf 1116978478555529244)) (node (node (lf 1035927981061849222) (lf 9150539933640156676168) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62127843418185) (lf 7674737335355692335136) (lf 62127843418185) (lf 62127843418185)) (lf 974947) (lf 125351842578439))) (node (node (node (lf 42334217805837) (lf 136347495776280) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575917) (lf 1026943867859796064) (lf 4362575917) (lf 4362575917)) (lf 15101272265) (lf 3244321)) (node (node (lf 1237015) (lf 900814490588217388) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 7305658325498614562824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 12986944728738332016672) (lf 3506545)) (node (node (lf 14966841503) (lf 1116992771199942710) (lf 14966841503) (lf 14966841503)) (node (lf 100344237589254090412032012) (lf 999881586956746772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8121098341) (lf 1008911878707740736)) (node (node (lf 11068532865974057410602) (lf 1035937872975020104) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8265082710607389065360) (lf 7969885249331675054128) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 974951) (lf 900805692213133336))))) (node (node (node (node (node (lf 548869) (lf 85769423388696) (lf 548869) (lf 548869)) (node (lf 11611234445) (lf 8043735291414593568844) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 7674737351848366751806) (lf 1728595) (lf 1728595)) (lf 2023655)) (node (node (lf 112710479126669) (lf 7379517370382741323804) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228309039) (lf 123152819372128) (lf 4228309039) (lf 4228309039)) (lf 136903762026697) (lf 3375405)) (node (node (lf 10256632915856606773254) (lf 8265060173910305767468) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 98531217785703672605851654) (lf 7010555456314998652936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 123710025179297) (lf 3424633)) (node (node (lf 35736342732825) (lf 900825485704495168) (lf 35736342732825) (lf 35736342732825)) (node (lf 130306155323595) (lf 972865486348091412) (lf 130306155323595) (lf 130306155323595)) (lf 827465) (lf 1116998268757737479))) (node (node (node (lf 1597579) (lf 1035933474257109016) (lf 1597579) (lf 1597579)) (node (lf 7449468967) (lf 1026932872743518284) (lf 7449468967) (lf 7449468967)) (lf 102762974726246480931749908) (lf 7449862207)) (node (node (lf 1302673) (lf 900805694495195164) (lf 1302673) (lf 1302673)) (node (lf 17248559295) (lf 855780694075883568) (lf 17248559295) (lf 17248559295)) (lf 999919527894007962) (lf 3227975)) (node (node (lf 1269787) (lf 9150566939844758159404) (lf 1269787) (lf 1269787)) (node (lf 44535120453641) (lf 7674755336560062316552) (lf 44535120453641) (lf 44535120453641)) (lf 9445746396616225063072) (lf 3441023)) (node (node (lf 864779649745649808) (lf 8486484164185122619456) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8707854107422429315212) (lf 7231871356900223533078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194637) (lf 1035940071326973963))) (node (node (node (lf 1613957) (lf 1035940071326973976) (lf 1613957) (lf 1613957)) (node (lf 91882494649641645491191824) (lf 1008922872280514644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 16577667223) (lf 3178761)) (node (node (lf 5435957261) (lf 8412697168098940895260) (lf 5435957261) (lf 5435957261)) (node (lf 13624729795) (lf 891787497707831304) (lf 13624729795) (lf 13624729795)) (lf 15101305045) (lf 3490133)) (node (node (lf 85837127663781805736280076) (lf 9150449851752004452406) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119311039013063) (lf 972854491231715340) (lf 119311039013063) (lf 119311039013063)) (lf 129757741859012) (lf 126452897726488)) (node (node (lf 1417349) (lf 1116998268758130752) (lf 1417349) (lf 1417349)) (node (lf 16040730831) (lf 8781587010278994346006) (lf 16040730831) (lf 16040730831)) (lf 16040902862) (lf 1035951068658057312))) (node (node (node (lf 900799099506311300) (lf 1035951066443415576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105015642742935) (lf 8486529214475047567450) (lf 105015642742935) (lf 105015642742935)) (lf 53332287332377) (lf 3227927)) (node (node (lf 14027202705) (lf 8043600165833586163756) (lf 14027202705) (lf 14027202705)) (node (lf 112713432342661) (lf 6125039683181291503624) (lf 112713432342661) (lf 112713432342661)) (lf 14967070879) (lf 3359083)) (node (node (lf 4228112411) (lf 8486484158687564480566) (lf 4228112411) (lf 4228112411)) (node (lf 120410282221763) (lf 7969876222341210996748) (lf 120410282221763) (lf 120410282221763)) (lf 9076870067985174806694) (lf 864791193073483830)) (node (node (lf 319497) (lf 9150566955237920948296) (lf 319497) (lf 319497)) (node (lf 101553901283135817486237712) (lf 7305793449980110340134) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023651) (lf 126450951569419)))) (node (node (node (node (lf 286739) (lf 1026915279751708696) (lf 286739) (lf 286739)) (node (lf 15906250925) (lf 954875278705459276) (lf 15906250925) (lf 15906250925)) (node (lf 14698586323) (lf 7969930296323065118788) (lf 14698586323) (lf 14698586323)) (lf 1693419988264583256)) (node (node (lf 112711552966797) (lf 9150404801462079504412) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953575599) (lf 1035953266137808996) (lf 12953575599) (lf 12953575599)) (lf 12765570287955625001034) (lf 3522861)) (node (node (lf 18143619768341) (lf 9150503889449974857772) (lf 18143619768341) (lf 18143619768341)) (node (lf 13490512067) (lf 7305766411889671651336) (lf 13490512067) (lf 13490512067)) (lf 123709890961617) (lf 3187075)) (node (node (lf 53330676293657) (lf 8043699256020504772672) (lf 53330676293657) (lf 53330676293657)) (node (lf 130305886871693) (lf 972874282441244692) (lf 130305886871693) (lf 130305886871693)) (lf 991305) (lf 954873081225707592))) (node (node (node (lf 7158066364012550996100) (lf 918844280247222296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819243183) (lf 112157703094348) (lf 12819243183) (lf 12819243183)) (lf 120960776315090) (lf 210014103650366)) (node (node (lf 1433739) (lf 8043699236229295472668) (lf 1433739) (lf 1433739)) (node (lf 17248559281) (lf 5682227753418909384712) (lf 17248559281) (lf 17248559281)) (lf 6241869901) (lf 3375437)) (node (node (lf 10537361555) (lf 1008900882047959084) (lf 10537361555) (lf 10537361555)) (node (lf 48933703852101) (lf 8191327221019652587528) (lf 48933703852101) (lf 48933703852101)) (lf 15504023779) (lf 9059893259)) (node (node (lf 1008911880453079184) (lf 8412724209487914467392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465223) (lf 8191102048734865047574) (lf 5436465223) (lf 5436465223)) (lf 7315497005) (lf 1026937272333533268))) (node (node (node (lf 319495) (lf 1008922871206674456) (lf 319495) (lf 319495)) (node (lf 105564995961004) (lf 9150611997831264501844) (lf 105564995961004) (lf 105564995961004)) (lf 16577716423) (lf 3178765)) (node (node (lf 3288604689) (lf 8412724189696705167388) (lf 3288604689) (lf 3288604689)) (node (lf 15235375299) (lf 999873890375335944) (lf 15235375299) (lf 15235375299)) (lf 14832803997) (lf 3473755)) (node (node (lf 121506840682651) (lf 8486403093894271664182) (lf 121506840682651) (lf 121506840682651)) (node (lf 114912455598217) (lf 7453160222693544607756) (lf 114912455598217) (lf 114912455598217)) (lf 6912794663) (lf 136348770959384)) (node (node (lf 3691372583) (lf 918844282663174216) (lf 3691372583) (lf 3691372583)) (node (lf 14966972615) (lf 6494001599448057430048) (lf 14966972615) (lf 14966972615)) (lf 131407076245678) (lf 1117015861950873696))) (node (node (node (lf 352267) (lf 125351439925272) (lf 352267) (lf 352267)) (node (lf 2040001) (lf 1035947768177016922) (lf 2040001) (lf 2040001)) (lf 66526963769417) (lf 3424537)) (node (node (lf 1812127763) (lf 8265006130714777223212) (lf 1812127763) (lf 1812127763)) (node (lf 125908377247941) (lf 7305631303900850290696) (lf 125908377247941) (lf 125908377247941)) (lf 53332690018337) (lf 3506539)) (node (node (lf 12819112095) (lf 8486511180285328752694) (lf 12819112095) (lf 12819112095)) (node (lf 981897982089117834) (lf 8781587004781436207116) (lf 981897982089117834) (lf 981897982089117834)) (lf 843877) (lf 1008906381149601846)) (node (node (lf 11745468587) (lf 1008916275210747976) (lf 11745468587) (lf 11745468587)) (node (lf 123709085573325) (lf 7969930279830390702118) (lf 123709085573325) (lf 123709085573325)) (lf 991349) (lf 1117019160485757030)))) (node (node (node (node (lf 1204357) (lf 900819985864507416) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 981896876067078220) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 8191327260602071187536) (lf 1728707) (lf 1728707)) (lf 893021)) (node (node (lf 7527046286980976582794) (lf 8265006121918684200988) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864796144030826654) (lf 1117018059967430756) (lf 864796144030826654) (lf 864796144030826654)) (lf 122610379350171) (lf 3350935)) (node (node (lf 48930482233367) (lf 954857686116761644) (lf 48930482233367) (lf 48930482233367)) (node (lf 8486430125394151096454) (lf 7453367386077380771848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 123709622460577) (lf 3416479)) (node (node (lf 87046201075363972919787536) (lf 9150503900445091135552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 121510062301325) (lf 972886377069330452) (lf 121510062301325) (lf 121510062301325)) (lf 13355938164705535279146) (lf 1035937874518523976))) (node (node (node (lf 1409392645) (lf 1035937872303685656) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 8412697198885266473044) (lf 16040452267) (lf 16040452267)) (lf 14967054547) (lf 141303889002688)) (node (node (lf 1695879) (lf 8043735265026314502172) (lf 1695879) (lf 1695879)) (node (lf 1597507) (lf 7231754255613330292744) (lf 1597507) (lf 1597507)) (lf 6510321693) (lf 3178833)) (node (node (lf 14698111123) (lf 9150611975841031946284) (lf 14698111123) (lf 14698111123)) (node (lf 48933166948361) (lf 747674506507747340) (lf 48933166948361) (lf 48933166948361)) (lf 15504007331) (lf 100064618266648)) (node (node (lf 1400995) (lf 9150593972437638709312) (lf 1400995) (lf 1400995)) (node (lf 6375989323) (lf 7674728322658879438870) (lf 6375989323) (lf 6375989323)) (lf 130307430383788) (lf 1117009264881107028))) (node (node (node (lf 1368199) (lf 116555749425176) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 116555749605460) (lf 1499191) (lf 1499191)) (lf 999917878626533526) (lf 3244303)) (node (node (lf 10805715085) (lf 9150593952646429409308) (lf 10805715085) (lf 10805715085)) (node (lf 55531042086981) (lf 6493929528659879837704) (lf 55531042086981) (lf 55531042086981)) (lf 6376087631) (lf 3375457)) (node (node (lf 990879889489084556) (lf 7822338321638029361206) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 936859236700815496) (lf 7305631306099873546252) (lf 936859236700815496) (lf 936859236700815496)) (lf 135805726941351) (lf 1035913685262712860)) (node (node (lf 127005875364007) (lf 8486457146985404858440) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750412361) (lf 7674638256163890004000) (lf 53331750412361) (lf 53331750412361)) (lf 7583965233) (lf 1035953265466703883))) (node (node (node (lf 1400971) (lf 126451354222616) (lf 1400971) (lf 1400971)) (node (lf 1556634) (lf 1117012562409242714) (lf 1556634) (lf 1556634)) (lf 15101272277) (lf 3490077)) (node (node (lf 46731190542357) (lf 8265042159511796252716) (lf 46731190542357) (lf 46731190542357)) (node (lf 8412670172896167502018) (lf 6494001586253917896712) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 12986944728738600517712) (lf 3408241)) (node (node (lf 14966579355) (lf 9150611981338590085174) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 891795194289242132) (lf 42336231399437) (lf 42336231399437)) (lf 8121016393) (lf 900825487650652224)) (node (node (lf 1417261) (lf 1026930673720262728) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 7305793455477668479024) (lf 123709085556881) (lf 123709085556881)) (lf 991351) (lf 136348502524010)))) (node (node (node (node (lf 1335431) (lf 900825483422728216) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 1008918473831350348) (lf 3154468903) (lf 3154468903)) (lf 1744981) (lf 2105581)) (node (node (lf 647199) (lf 9150449837458353291292) (lf 647199) (lf 647199)) (node (lf 1441187619047702560) (lf 136347495825514) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 999920078253867210) (lf 3506497)) (node (node (lf 48929945329673) (lf 8412697176895033917484) (lf 48929945329673) (lf 48929945329673)) (node (lf 4899528773) (lf 7453376393276635529224) (lf 4899528773) (lf 4899528773)) (lf 8302034753247350751392) (lf 3539325)) (node (node (lf 106113677893777) (lf 954868681635692608) (lf 106113677893777) (lf 106113677893777)) (node (lf 8707854109071898132676) (lf 6493974572352735019030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7315742821) (lf 1117002666804314119))) (node (node (node (lf 1122437) (lf 954875276826345496) (lf 1122437) (lf 1122437)) (node (lf 4362477613) (lf 9150566961834990714964) (lf 4362477613) (lf 4362477613)) (lf 16577716441) (lf 3350935)) (node (node (lf 7600842271574581133446) (lf 954848890023739420) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 13356277955) (lf 720650709317615624) (lf 13356277955) (lf 13356277955)) (lf 15101305051) (lf 3375445)) (node (node (lf 18143888236557) (lf 94565517049900) (lf 18143888236557) (lf 18143888236557)) (node (lf 5436416009) (lf 882782497342128140) (lf 5436416009) (lf 5436416009)) (lf 13134604257418382426180) (lf 116557292929048)) (node (node (lf 15235113123) (lf 1035933474928508992) (lf 15235113123) (lf 15235113123)) (node (lf 7449862223) (lf 7969885235038023893014) (lf 7449862223) (lf 7449862223)) (lf 7449960551) (lf 1035947767908483083))) (node (node (node (lf 79791760533807327459983364) (lf 119853881704472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12819292311) (lf 8486511200076538052698) (lf 12819292311) (lf 12819292311)) (lf 1108007568218308758) (lf 3178773)) (node (node (lf 11879456905) (lf 9150620974244193681436) (lf 11879456905) (lf 11879456905)) (node (lf 125907840311491) (lf 7969669054559328321544) (lf 125907840311491) (lf 125907840311491)) (lf 123710025195679) (lf 3514795)) (node (node (lf 2214846487) (lf 8265096208204882935862) (lf 2214846487) (lf 2214846487)) (node (lf 1663051) (lf 7674638245168773726220) (lf 1663051) (lf 1663051)) (lf 1108016365720846502) (lf 1008900883591462956)) (node (node (lf 1035927981531652230) (lf 8412697192288196706376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62128917192781) (lf 8781587015776552484896) (lf 62128917192781) (lf 62128917192781)) (lf 974931) (lf 125353386180708))) (node (node (node (lf 80999653353768227677749252) (lf 136347495825432) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362575901) (lf 9150612004428334268512) (lf 4362575901) (lf 4362575901)) (lf 16711950553) (lf 3227943)) (node (node (lf 84022336846697872777953286) (lf 900814490990870572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172895966150788) (lf 7674593206973476683784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 12986944727638820388896) (lf 3424627)) (node (node (lf 8191210140627843104918) (lf 1116992771199991862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939109294114947084) (lf 891797393312530452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584129097) (lf 1035933476472012864)) (node (node (lf 90673421238059478307651596) (lf 9150620998433449492552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 941365585509941392) (lf 7969903263730184568880) (lf 941365585509941392) (lf 941365585509941392)) (lf 974903) (lf 981870486713761816))))))
set_option maxRecDepth 524288 in
private def p22971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0c2f647178086084c1ce80948e2b03941fe46f3822a1bca388ccab020d028602b80a0810701ac041470f8762333a0b3c22502cd1c261db8cac8e03057c67b46fb80b232ca080c15f020114fe1d78ce0806301ac018405f8096017a1b1c5f10a7d04a6036812886130144184430780a20c1a03fc06b00fd0c360388362860b0144182430b80a20c320e9c0510615013e02781d2820f01340834103809a040a07fc04d01fd02060358080885317cc21444278be6109a212c5f30849108e2f984228ddb09f460d45e58e121792337c7090cdd1b8e38486e28dbf1c5c38a46898e2e1a22330c7010cc11a8e3878cd28d431a8c350468f8d461a3a33cc6a30cf11b7636f86dc8da31b7c36846c78dbe1b1a35ac6df0d6919de36f86768dcf1bec37646b38df61aca36ac7230dcd1a5e34b86d48d7b1a5c35e40138e22004a30ec71f0c391c6e38e861c8e2b1c5430e47138e26187238cc71b0c3918e638c861c802718e400946f381de01343794cc980ae3322321c6010c8534162678c94990301dc6404c7f80ee31fa1b4c07906d102660398098812b01cc04a41d980ae07621b5c07906d5078602b81e083bb015c0ee41db80ae076a0efc05703bd07d603b81f4862f016418b410d80aa0432049c073012502460398090812f01cc04b406780a6019a611c075184504e603a813898a300fc6284d03872a0ffa345c6fb0d15340631a8c2e98bf120462f4cff8c6a30c267ec1710a0e06a267dc4e919f3105425246d381ca0ffa34ac6d30d2919ce387867299ef03b408780fe99eb01d40bb866699e70d2c2ae4cf1836a0732677c31308b5173e11b85ce9973014c01f8066807b00f40298cb898b300fc62c4cd7807e31ca659c0e7078602fa333c0e70caf0f1405f40839966020a050c04b0142012c32b87010cce335c07f4ced80de18ea675c6a50c8d33a61b883fe996b32d40cb46ad8e221ab2673c077045602fa1b6c07906d91a9e07181a88cab028432a86570e1e1c0432386a700be001c182436f80f20dba672c057045a02fa0b3c16700da3392374c6e90e2e1c943144ce581de096c31d4ce38156094a018c0310105337e1d6804b0576337a670c04b19bf0c9c1834cdd8d6e0f9a66dc2370b95197632e80a08203012c08a810099b3029c05c825099af095c0ec4cd58c7e0c2a0c8c1150321334e32a80a099a3012c01a833900bd333e27883e8820b012c08a81048ceb32ac33a46ab8d2e1aaa659ccb30141312e05083e918961952666c69d054132a60da8ca88df3015c37c41ed80de07b2665c27d047e0a820c8c04b0192057c0c880ff196b32ac33e420d80e603641068cb48d3b1c1c34e4cc9845a0762663c31308bd183e2f7840908da12b430746f9845a1be2202c40509f1331639286cb8e2e1b2a383c7090e0d196e32d80a08d831c5c3604cc388ee10ba660c1a3056932fe1e380be997b08f42e5406380a6018c05585ca994701540bc8ca28cff1c0433f46498e02192265dc04d020132e606a80628c77013431d4cb781ca145c0d746518e22194261cc62d0e43187461c8720996b010c04846858e221a12659c6550e1e193a31fc6ab014218fc32e4cb18cae0282657c7010d4d32b615d830c8cb319640504cab8e02199a32cc65918ce03fa31dc0a10cae18ec33381068cc71c3c3314ca98472015c12e81d88de7059407f46a58e1e1a92340c0a10cae18ec33381008cd319a437986808d07198c38786468c7b18f43414ca78e4a329638b86e89947097c0864ca180ae08e437cc1b503b101a602980688c83190437c40658082019264fc2e3099a10b20dec1bd0bd9190e24386148c1f1094363860f0c861c2a64ec4b7031213e2322c7030c8a1c8464dc5f70c59326632287211925325e0db804303993256206847b085d324e2ff862c99231034267842e991f13dc646c6c10e2e1b62645c5ef0c1d1bfe26186248bcb1bfc2f246c38e121b0a644c1250ce3190c3384c878d7e1b2639186c8990b068c2934c8389a2021c0d08156990306fc11b81f498ff08cc0fa4c7d899a16c4177839e98f718c430a4c7989ee101638387090db50fee1fd80ab080931de0db827a98eb09dc13d8077036e08d40fa4c7380a6037c031445d858e1172638c07907920b1c1b74c6f98de2cac1928b2298df0cec1948b2098db029c05584e88d271c3c3494c6b815602ec0d44c698d52319e379866898cb02c405b802e98c7187437187090e3131860dc85ec98bf180c30a4c5d89920e9262dc5e70bd6116227dc4d509f5316606e8c5780a6018a0d8c4c9075106b605280b3035906ae0d880a7035531562da862498a70f142014c5180a6037c0334c4f81c63136156825298971c3c35b445d80f20f241b4445788ba17a422b451b8a36144c3124c498a1214043124c4580f20b046224343878601641a182bf062d311e1e284e8869f014c1e18349062d019602980e1069e0192622c38307820da2621c61d053a1c5438b869a9883072c0e2802e987f17ec239860e987b13443124c3b895e0d842d0848f0c3a1b2461cc7230e2530de25785af186b07f4619c61d0d161bec38d4c318b6a30be2648624985b12bc1b08494985712ac24843f187e20fe405f4c298c56309e3818c258e461c82611c0f3027130862f785fb0c1d307e4cf827d123130762088413005d306e12185a903f9) (ReplayFast.packedGroup 6 0x1ac623d8d9c8d1b1a1c30b84c51ae21fc431886b10c4a1ecc6d284b90f321e9c24483f30b6a359c29387eb0ec21bc40d1868f1ade1e02343c7eb098a1a3431286871b591a362cd868d0fce1f246d48d630fae1e9c2f88dc08fcf1a342cd8d710fe201c4035806f0fce366437386b10f6617cc6e087190f4e36cc1c0876105ae16cc3eb46b1890a3672346c07100de1a32343c4c51ae21fc4038806f0c621f243438761011e1e9c2d38d908d1b1ac435746879ae21fc431987810c621f24035806f0b5236cc12181ff0d0e1a3434786c90d6a18742f885f30fae360c3d946ed858e0c5a358c6d51b6d0dfe3738db8860301c40378db885ef0bdc00d830086fb0df43cc837f0f661ac43e4846300d61bb46e187eb07c22db41c183fa8ddb0df43cc837f0f661ac43e4846300e22dac3d383db07f630521bec79906fe1ecc35887c909661bb4231837d1ae21fc4038806f16ce0b5416987d70f4e36a45ad8bf318461894102863317fe1e0412287ea96b71e641bf87b306fa1ac43e4846309661bb45b382d50fae36a46c382d30f4e35c43f8806b17ea0ea431283c10c661e0420180e502b62d6c0c5875897eb0e24037820717e92d9e3cc837f0f661ac43e4846300e201ac6068b670fd60f84607838907f51bb63cc8dbf0f320dfc3d986b10f921d84259837d1b521bb46e385468ddb35c43f8807100de14a431287e70c66168c2cc87810fd61bc434786ec9b8f1e641bf87b30d621f24231806b008e371c5b5838d0706361c5b64b6b80e201ac5b583951b0e30526e3c79906fe1ecc35887c908c601c403587a705f20f6c1608b6b182a371606d80949b8701141c682c105f11ac63cc837f0f660df46b887f10c621ac431246d38d8e1c6a358c79906fe1ecc1be807100da1ac46ad87bf1b4a35c43f886310be6370426d8d490a3a14841e086d29b83166c2da8d670ec21b9c6d987189b4b12e43d38da50b6236fe3f5857f0fad36966b887f11adb18c431246b18fd61b3c373807100de36da1bec4a906fa1f246b584c9097e132c36687a70f7e1d6436182d308121d24213437d895201b4038806b08c636946ad8d6d0f7e1d6426187a707b60b4c1be86b10d8610a43a4c0f70e913696254807100d61b3c3598da50f7e130c3d383db05a60df26d2c6cb0db2118c25484d51b0e13da1bfc06d00e201ac6ce87bf1b3e12a426684c70f4e1f241ed8d850d9e1acc6d2837e9b7b135425584f89b3b1304207842e9ae335c46ce4d658b3e35926ddc13304f5330e2068cc29ae301c40378d710e0a32946dcc7eb1b6f1f9c6ccc59d1b3136d620784329adf185c30d806b00de35ba6d9c27d05021e043ac813302aa36c615282769b5f01b40358d8d028d36b609981589b0701b4038806b1b5a360c6c287bf098210cc16882e905de1e643d383db06f936b625484ab096a1efc3d3840f1b370bbc2194d719ae21e642fb8d9b0f9211bc64545978b461c4c36a85969b47182c22f4d718bee35c46d14da980e201bc2cd85b10f4e1fac6c8c7e71ac636446cc4da39b361f242fb8c8b08ca1ecc6d0c2e9086310342184d9b9b42368c6d48d9b1b570ba421a4da98bee35c26d3c6350a3936962d387ea9b47131c6cdc7b31b3635fa6d0c5f70f32368464542c38bd6151c02382c305f1368623084690f66131c6cfc40d085d36762c287d69b3711b43a44d998b76165a6cbc28304ed36562628d8a9b2719dc38d4d918daa1aba6c7c6d909ed36360c487489b1704cc2504d898f32361e1f087ea9b0b13542494d8380da01c4203840f092a1efa6c0c6c3084935fe2fb8c8a9afb1b6436d86c10e0e10942ef8c8a9af714cc298802e9af31b543894d7787aa13da6bac46508460b440ad83a903020f5427f4d73881e127a6adc4ad1ab51a7634e829e834306840cd80be9ae311846454d6f848607fa6b5c06d00e212a425f84c71ad535b60368071099e13146b5c7bf1ab61eca6b4c1b703e9359e2d887e71aca1f5a6b1c07100d6358a6b2c07100de357a6b1c3df06fd35863838c8a9abf14ac2cc4d5d8c6a18926adc4090929356603980d7017d355e02280928caf05c4072865698d301343848c69020d355601b804d018a355438086630c9d35560a1807e9aa7086c14d865b0d2a0a2a6a8c4cb02b5353e01a8321060e33ae675805e97ef2fe45fe833717ed2fe6190832b17f1353625f84c90272005c0494c238b6a0e9a24dc49b1845149605580a90b95147e29286210a3d05ce0b9810c9a9705a412d80fe9a93105425f84db093d351e28a86249a8b05bc0d74d4381ce09426a0c5390bd934fe16582c90bd934f628d81aa9a7708bc1518d309a730f0c18b4d37881a10b269ac5e50d9a123a699c2af0c4934c607382528553038c15482529a5f142c0d74d2d82f60432695c01718ad34a605c81a69a4f08bc1294d25852202fa691c22f02fa199a690c4791a3f103464f4d1d85720c1233dc1930102194433d4d1b858a0bf2685c3d31a1534662578c429a2f32ac65d4d1586f20202689c0e118ad084e10986249a230afc17c4d0f98c20732686ccbb0cc6197a66ec6a319b9342e11e85cc9a130f4415f83169a0f00fc62b4cf78a9e338615c830699a71a8430e4ccf82de069a659c5a50dbd318e6318362995b16c461e4c1b81b60e5404a472381ca06a238fc61d0e3b1a8414f42c5858a)) (q (ReplayFast.packedGroup 6 0xc9c1998b909cab01640298ac706362b12718c4ab18712f3e1f08772965f16cc31247399c622cbc39c805703ce2fc2597c73900a638c45974af58e860f843a5473984de1ce457a81e30f1a0cf41ea805900a62f3c72a811906b61cea72ac0b3014a06bc05a805504a62e7a5e7c4f502421d0a57ac78d07aa02cc052805900aa014c0d78af515b62b4c191835b1c892bd63c680b3014a014c0d78bcf0e8613d47188af4979f02cc05281af00a6044c08b8abe8e731e3405980a500ae015402981af0e722f3c56a811715cd2f3e02b8055023204845ce4739814a02d412980b3035e015c39c87430e9613d41228bce9c9f09141504d4f8572353a721c05900ae014c191833d15f92cb605b80b300b2015459684e89c83016402a840d08b534c66988c029c7f38fc39b478d8f1a2fd4718c0b70166016402a84e90c062cb620a845a8f1b393c240878d16592f4e0278669020d1e5e61e87568f1b02dc05984e908f610fc21b8e550c263894137878d09863964312478d80b2015c010801505f238c47208bdd17b62f4c721854f0f1e1e5c714878c9c83016402a81151c823912718c05900a638c272cc0b7016a016402b8021003e16c42e585651a8138c65788b2116320c7c7224b2d8902393c02980b7014a39547188403165938c61378e59022a38c272cc05900aa2f045d2832d1c89395e02a805315c2395c57a4e558166029472a4e57821e2b3a72ac26f035d394e14287769ca302dc05a805900ae18042e585649c9f1d0c2308e4f04da1cda727c26f0e720a14649872b0dba13dc72782450e95393e30d8e4d04de1ce2726c2851926392e14e8e498d421cb2723c4c5026605523b3c76f031e1d9a722c7910e76063c3bb4e4386722f6a720c32d177938fe0e887469c7b189426784d105f138ee02c8057065a079c5f54e399c521d1271bcb8104b62dc2719ce3315ce07945744e35816a02941294e3383ce07a45e74e3180ae014c5ea81e715e938be101824c9c5b13143124dd780ae014c6eb4e2b9586079c5c54e2980b2015c713c52f0ac5389605b80a50805388e32586a9064e0c14003805e9c430ae418e83049c3f02ec05581ae9c3b06f40ec4e1b854a09d270cc0d7029a024270bc417059e17b270ac21f009d384e0b481069c2311f428e8bf507e1383e1e682cf06d51ebe37386ce8eab1ebc07b87549c1b015c0ed8025017d382e2d7837a9c131034703c60b0bd9381626585229c07105424f86ed08bd38060b78b5a8dd3167426a8e010bc2177c37485929c0313542ce87591bf137fe31181549bfb14bc2a34dfb8c1611526fcc4ab09aa123a6fbc5bb1a3614ac37086d50b2537d62da808f042937ce16e82ed005d37c62d6827d047e08026b7c2851add2ede3198c5e96a32edc5a8837316992ede1ba8377176d37be5b384f89bdb0fcc2934deb89a20e926f4c3790851379e241842c9bcb01cc03a84cf02b133be3038cee9987131c6614de38c3a19e40a44de19ac218e26efc6390e0e35fa6eec361091d376e2338dd9881210926ebcb8103ce2afa6eac3610b31374e039807502b137466bc85948e431c843154dcf8e3219042ec4dcd841e09426e5c4d50921372603c807519f1371e01180ad021936066c086388da71b4c2114dc1846606ec0ed4cd199a21a0e34180fe9b7f08b46d64db9808a02526dbc5a30b7e1b7c3928d8c9b6717b40df827a9b5f1b2c36c84f89b5b06d40ed4da981c60ab41264da58aa2074a6c8c4c306f936362fe862a9b17038c0b780be9b13038c6c3c171017d360e2c1857d13f935c62b885770ad627da6b7c27d053d2fd602a8bf49ad710546c54d678996330a68dc52b06c51e8e0238d1a8f1b359c3c682d50f45359e16b82d30f29358e1ba8373167d305660a827099d709f41218c42982b05bc60a4c9f99d60c1263dcb4702322cc260ac603035e303623f8c7a97ff078c59b4bf580b2115a5f9c0e501ae2d125b6c32703a52dae117829696cf1b7438d4b5b80ee08d405f47f1988a2d0a3f5c0ed01de2cca340c04d0d011f9e023802e8faf14d43e4c6090bd91efe1de854b060d1ece05e80ab03b6006403346ed87921bb23d3cb7b16fa10f45bb47998b2a1e06141876183d609d23acc6d10e561b3c37385bb0b261d262ee862884ab11dc23e82f88423084406c8094849f0954054824e8de30a3413a44d789ae170431446b589a2023c0ad468789f210d636e872a870318cc312437f898e10b21bec4150941051e6b887f106fe1d640a3827f04de1e02180c5bb0c55051e18086ef0de20c04377837d028e10d436886b50dce1a1c3e48d6b07021c642f987b286fb0c043778d710fe218c434387c8828f10d433b806b06fe1d64036814703021b44378837d0d0e1f246b585270fd60fcc2d387a68de310d433b806b06fe1d64036814702921bc46c687c88d0f19dc34346f186fe1d646b887f1090a1d243d94687886a0dfc6d78758886b0dfc3ac8d710fe212ec25e84b709621ecc3d387c90f7e12142078c9f06f90dfe1bf87c91ae21fc431886f118be0df21bfc6870f7e01b4038806f095636141bf86ce87030df4038806b086a36ac16882e30fae1e9c2d583808de31a1c3df86f10f92135423084ab00e201b46c286cb0db213dc6b887f109023622378cd7108fe1fc2346c235052d1a1e6b887f10d0e1a343e484b30f66) (q (ReplayFast.packedGroup 6 0x7b2040c143010103e60528015040e0242009c06f0366004a040c0c50101031e02c805300fe2c8c02a8adb01da0c6406380f91c4a2c8207ccb5700a6016402a8adb054a2c3c0b4805715fa0ab4585821904b603e406981410c76059c0358ae5029a2ae20a0c3d707b21f32063c05900a601fc591851700aa2b6c2838b2502d62c841d8851901da03e40d184cb00ae2bf405a80a508ee031c572806d0282313c58580d302ce18ec587825718290506029805900ae2bf405a8219189e2c2a063c05300b22c8409d805715fa0c6405a8049029a2ae4312806b006e031c5c88b151a2a313c3278b0b04321a8a07cc05700b2014c57e805515b602cc0528cfd034e06a459282ad054a145c0b58b0b161e2c8410c80d304b60ec431d8b850e6501fe0298059063202cc0528021002a118403f841f08c6108458a82f901f205040b284c903510506029805900aa2b6c0898461016600740a0874315ca115c26d813882cb2e440d641518a1a2fd207cc31900fe107c010801500b2014c2108b1505f22e4402a8adb022603b426880f902b6118431282b11cb202cc052805900a62c9428681ae81f30c64010801505f213445c8805700b2014c57e805515b6370c1ca808f163e2c8403883ad1cee2c2c10c80d30d02057c0b28aef1c322b9203fc05300b2015456d811308c202cc00e8ac700fe2ae407c8ae5027205446cf873e81f3014c02c805515b6044c563807f15721184052801501f2024c048814103f616d40d6c05900aa115c31282b10a1a06b20fdc05900a60e5c1cd8b21065e2c520a0c05300b2015456d811315de04f439a40f980a6016402a8adb02261184648873e80ff014c02c805515b603b403f8ae502ca34340a0407f806e014c02c805515b603b402b8afd016a02cc00e8139027603e432f86610cc6194c6a58cbb161e026c0af827300fe2bbc58181f703f636a45854ac788c2016402a8d9d08ae134c26d8739158b1eb423787b6828300dc0a080f88cf7008400a84c71825089e0a1867a80730c6405b80a50072100c11343b7899a0e362068432844f089c1c6838780b2014c09fcb79162a0cc45904039871a089c731805900a600e45638053063e2bb428b8b7880732b241c682271cc604fc02c805315962b1401c8b1481071454041403980b2014c18c83311642145401c8ab901073024312403980a601641988b210a2a058c18c80c50072189405b80b5014a01640298049003e0ffc1b885b5070e07d458f8b03076e087c04181fb04a22c2a604c0b7014a0e641ff4ac5844e0e34029831f15892f9e02c8057179f181c2b14acb8a1e2b2a5bcc325179d2b2e0298e5515952b4602a8053063e2b62564c38d044e016402b805315fa0c7c57d438d86720e323b4c60708bd1c2619f8c08871b0164113832d00ae079c5f342558b121d2a113ce631cda089c19680530632008400a80b7014a1da4565825507f9089e09f8e6d1cc639cc73a8b79065a05ac1dd80b7016a015c029804915962b041c68383072a145c2a78ac9155a2afc38480c5195e32c411385cb15a1351e0f18b3a96f3132418c80551a8e2de273ace731cda0c641968e749cef34cc71a4e7580a602dc0528403159539ce1928e6c871b01ac0388aad071a2b22736c0591cda2e5402c8053067e2b1a738c2a31c6939be02c80550bd6179c22f4e6d9cc60c64722850f1a8f301c6a34e6b8a2e3892734c1e317f52fe60f18bf89ccf02d40598635052d399619483351629398e72c813e9cbb0164029832d18dd302e19c8341181539662698bf49bb302dc05a80a51bb20ffa721cbef03c63002603c0b7014a301a6eccc5504a134c631a80b5064e0cac60b85091c6a300260bcd31182d304e26482f8980f0e4c1ff4b99826609da5cbc4ad1bb12e46010801505fa16c417c4b858c1609a25bfc25b180d2dde02c805717da390c5f54acf867e0d04609413f959e01640298ac7027e0cfc5ca413f80a601645678ac717320c647228503172e0cdc5c8805300b22b1c02a8b770a062e5c08c850b170a008400a8cc309b60be472c839516fe054c09f8b40959f0cb45674e59816e02cc052801d0272340c6a8413f827e1cd2606c60318192b3e0298acf0652014c5668e5d0a06396272ec0531c8a39663b48aca9ca71aa46578c671962002465d4e4586323892720c58f0fdd38e63a68c8b0aee17d43a385831c711f562bb85830fa9366e2f585e708b52f3e18f8b188acb181c72045618aca179c2b04bc9899a367a5abc0b3014a06ba5aacb55179205045ab4b55828604f45aa43e3867e0f8a3d3c11b022a1e9a57ac5430bd92b8e20684cd1b352ac62fb8628955f127427443e380b20c94029805715fa015456d83d707c602cc0528aaf15de06a40d782a5161e05a412d822502ce2b940a68ab9158e01ac076863a955f0164192805300aa2b6c57a810f158d1e462da808f07511e3e059801d187a04e23c6c4c10c491dbe3b78ab102822b8a3b7c143027a2aba3b3cbcf0edd1ce6137873908c21e3472c848108f609b43b38e5d0f2239143c78e610dae30947298c929cbb02cc05281af067e397472f810f0ed301640298e628ecf02cc05281af0ed21d9c19f8e5c9cc70c945634e61896613e272fc05900aa014c1928ada9cbb0164029832515dd396e1ef874a9cb31ce43c6848115ea1cea72ac0591caa) (ReplayFast.packedGroup 6 0x96c6338106871302dc052805307120cbc2018af08717044418c8165085618920b2c0530042005417e82f917220e2c0b2852f17cd0e2e309848b0713145428c8af082cb015c02981650a9e2bfc7358ae682cb1ec407b879682a3004c0a8847b002605443088141066e0b44230805900aa1cfc23f87430e7212cc269845f080e108c36086d909fd054618c8021002a1d340a882fd071238a40b243898e9a181c0b2415182820cdc00984610856330c3a18e390e161b7427e84ff09a612dc25587351ad61d020a0c01300720c64087815109d60504245874d07122b8c2c187448713054401c810f002611840a08e390e161b743a683370e7a12d427b84d31cde2f9c0b2c5770e8d05060a884eb0072043c0c083190026016402a8021002a1844309873909a611ec22f82f9172210543c786250282059c0b241518072043c009874308fe00e408787430632057c168801308c203b403f8021002a1d3466182fd0e7e32ec336869707160e2464583bb09b21c14256840902a10e2e2fa85f91c521d1a1c4c0130072043c3a6846100fe016402b8c8b0e06309431485b90ac2152c3a343838c52309c6454337864a01fa197c2b116ad0c0e05b802107160daa102cb6709fd06b624e8138818b057c062419385460a5a0a8c6c10845004e18c815100fe004c193832b0642064c607867b00ae2fbc05a8e59035a149c1028c4f1801081602b81e317dd06b603f81e31a61064e0a8801300fe39640c985010a120c84195831900ae06b40a880131cb2064c18c8c071891064e18c807f06560c846088c070cf635740c941ad97d237645fc419380fe0c9c19580b500ae2fc40f18c1682a30c6405b80a50806397403f4081863202dc059805900aa008400a845703260be46ce84e8802701fc72e80390026044c03f81510101064e02c805508ae2f242698739158a118c23487ce82a3016402a845709a6142c0c9408182260c74076831900b20154029845709a6064c2848cc309b606b4576815f1976199433686510d56054404041ad804200540fd8c0702ca1e3c17c41938e861ce4237874c82cb014c3b781530e69020618e8319016e02d402b805315f602043a385510b9a2c72040c0b7014a014c2a4830b07fe001c15d837101022c5c1c48ab682a3015402c805706061d1c303803b88b617ac2b14013807203b403f831900a605940a88af302be004c1d78303076a2cac3a38cbb1652159433283370e7e194458d82d300761cf404083891575004e0b28053007205443978af300ae2c0403f801304ae096c58981ad00a601fc18c8b2b0636064c58d87430cf6399c29341ad82be015c0298b0101da34ec5868219018b033c34040138e5e057c0298057160203b418c80b5014a01243808665035a196406880c5019e2cac55d8b0d03f62c6c15c803b00262c141028250835b015c0298b01043208945868e711625054618c805300fe06b4595831b16360cbc33d8150865f01fc0d68053165600e40768165075e2d5c02b80531602012415682a5161a2c4c10c80d304b605a43978658841b1b7434f416580a601fc0b2831f163505960298039021e2bcc02b8b01063202cc0528021002a0594595820d035206bc15882a51626096c71e831900ae01543118b91085e1d9c2f48268841b0c6433d80530072043c579815182a2367c5c8415182a218920fdc0b7014a340a0a0c021002a0e6c0a04167865a01fa063c5150a1e189203fc0c700fe0c6402c816703f608341978bfd067a05945fd432f841a07ec063832f00fd0cde0108015070631146ce82f8865f0c640b281e316ed05966038164841b0c6403f80c71cd60cfc71d41fb818e01fc02c8319181639ac0c841ed848609f415041ad9c8a142c5fa419186721c220b3c0b5189d059605b80a50a36100a063c07f018e015c02c81e717a1031e063819100fe016402b816502cd06460b28190832713ac1f141918326031c03f803900b2015c02a8beb177a03b471a829905462dfc0c84193818e01fc01c80590276050c0b28b69041a016402b81679cd22faa0b2c33f00fd050621582f8827b130c1d240c7818e057c02a805902c62f0403f803902360c647228c490a0204f4604815b0e69031e18c80b7014a100c03f8039028219f40b2811b00b2015c02a80c7175203b468b40c7818e046c18c80b7014a078c041873507fe02d405280590d6a0e541288bf68107143c041416580fe00e408d8d51027a1cd20a0c4eb00fe00e408d80c9032604f6059813b003a016401c807f018e2d5409c84bf02860c6409e8c0706722d9209ecc490c4a14545fa40c7827a04ec05980a5003a005404984c9072a0e240638d490271031e02c83191796020c19b8bcc80ff016402980390632015456d80ed00fe2c8c0638aef021e057c65d8cab0cfa05040b28b210a1e06b40628166835b143c275805300b2015456d815f021e064c0a1816781062ae20b2c4eb00a6016402a8adb02be03b40878cbb195619f433686970166029400e801501a2064c09d8143027a2ae45728093012204e46a685b5091a18942828b25076213620a0c05300b2015456d8039018e2bbc0af80ed021e32ec655867d0632389459080d107c6064c09d81431572014c02c80a5002a02440fb814101f22c0a0a0c05300b2015456d815f01da043c65d86650d0a015c57e821f0366)))) (q (q (ReplayFast.packedGroup 6 0x16744a14d319a6216842d1890e9a6325042d78a3096af07ac5ab42118c3e010c04a8211033e0ad268dc9230b5e285a315ce4b0c551e5e1b084af0f2e1c6438981eb0dce309413a82830bb9345e2ce85a3125d321e0be82768bc316c458145df89561c4c36487190dce135433d8df9024e17842ef8599187207ac6434495824e12522eec5bb0b2617743154d158d360a82686ca9f0b522502517c4b3095628ea485c90b145e16bc49f4d03831237ba485c5a70b52242a67eccfd0b5216944994cfd952616b449f4ce9821a117a666cd6118291e3e25b878e942b12d42558a14993725ac14289ac9933182429b85ec9923324453284b111ad324625584b71199081613e8204846b09ec13b823503e9321e141827898ff049c13d4405880a322a637c4b70eb931a64db84b7113d312e2f78dde987f181c2f64c27852609d234ec69d116a12d446b469d897a12dc51144ed850a308434e870309da326260bc4c1081e011c2194c1589aa1b34393867b1827326c608c1271b2d302e1428c42981308fc6214b918b7e2e446538d8c917324442558912916f22dc25584b1117122de51a84b7116d2c7658e8454980f2e4465385fc97f716b436f4bf189762fc25fcc4ad096629825fbc2d70da52fc625684b311892fbe0f5827a8bfb16fc2fe862897d710243694be984fa1c6a5e6c4ad097212cc5094bcb8c16385a5abc12704f12c560f58b148dcb2d5c372488d896622325e4ce4b162508160c78204978b1a846654bbd882a37ea369c5f30da52eee09381449773181c1898454974316e45894b778b3e2dda5c8c52d0b7e164a5c2c6e309f92dfe640856296f30a3413b4a25944a16b42d5890a944b24cc2d78a2496ef168c2d08908915b2ddc5bc88ad096a22e25bcc4b7097a28225bbc4b9096612ec4584b6f918612f45084b6983161c7a5b3c285053d2d961e0851c96af1b1c214472d86a601041ad471d8e3a1cb25aac5f70bfa2a425a9cb6f0bae2d82432c18b030e21922b3c6070acd2d361b783c107511e463c88898965302ec14b457d8afa15fc50142f1899a0bc4219477780261dda34ec2850d392c9e0708066964b049c0ab4b2187ea02fa58fc2830c592c762f5855c962f33346454b158b3e357a589c5ff050a18aa588c12b02ad2c1626887050e161b0436e8d748bcf17ac2f3845496070b946fe4aff9c2e0dba578c12704ed2bbe2fe85bd0c512bb6300855c95cb16ec2df89fc95b310246fc4ad1805e2b3e20c85ec959710246ad8ac9990e108a36bc6c90dad183e07b860e958f14bc300855e958b02e40d746458c8a322a1ebc3d714012aee1f984890a392ae617383a8956f36642dd86e70e5218aa34ec69d18412abe2de8d8c93f705b405f49f3831608123eac5a50c391e9e2ce8a968f2f36642ce8d788f230624412478f831605123b7c3470ac11d9e36a8d988eb32a7c2d28a948e8704843d34733819a388a397c59f1bed1c3e0b58c6889fb167c27e4709865a302a380c4ad1bb51ba62dd86e88d6b16743ac469f877a36922b5c56b1b051a161178d8a8cf712ac6c2467581a21c3a27dc4ab09f519462638de68a331314328416782ee059a0d6c17703590cbe28c832e8ccb13443c846558b3e346a329c285192505ce2628d6a818703c40b94031818600c22fcc5ef187d126e0bb849a871f0e3c10585f9012a006400d81f5017a0daa328c133094517e605480ab03ea00b41b545cf87be13da2e4c1a31c09171e0da81d883ff30cc0ff451588f210b20efc22d03bd143e32a8001001a327a286c1b503b91426351800d06090a961528c1486130ae41844505879a173a280c3d302fa13a20d9c1b31c2913f616b8d1a88ff11fc27e85a70b4a289227ec47f152616ac517447f8b3a16842cf8a268843131c21743e381ce038c28f43d98afe15cc2c48a9087af16f42dd89fa87371824297855c872f162c2ba89fe87130e24637438b84f6080c63a4389865a2b3a19bc58d0b1627e2195c5690afe15f44ff431d93f235c44f94303836e073212ac5ed058a089e29b802e83f706ec63f416787962aba0b2c6070ab9020e2e380bd0b91020633a812880ff086c06985d7189500e63a1805900aa11943a6845709a61ce2009c0b7014a015418c807f0026020c040832b064e2f142018083002601fc01c831900aa0204195832117720c9c5e281fb16a605945d181430236354439a4165863202041958055064e2f141908bb9180e146a040c05500a60c6456f8323063a2b7456c8c07010231245fa408380fe0cb4041414189a2056a041c05300260154041807f1c8a0c9456e4083802601fc01c83190282059419080330a1e140c28a851709d6015405b80a50c4a020c6038ba117762d34064811b02c633a411341658282004c03f80c70632301c568414180aa014c00981671cbe2b72009c1670282004c01c807f00a605940878255066e145c181433782820e1a185c0b7016a172a181c31f15d905960a0807f02ca095618c80531c4a2de20b2c01304aa11fc3a64151895a10242114141866e0c64009807f007202dc052805700a605040a8811102ca11ec181830b15ce2bc42a787ef0faa0bbc66183fc86170c6402b80531cd62bfc2a78e408607044418c816501da014c2a483890716301c1818af1164e0ed415d8cc300ae014c57f8b57054a0c2c58886a902d2) (q (ReplayFast.packedGroup 6 0x1f0c3e285bb07be09042ec86f70dea32946128d4d0ebe29ca37ec24304fa373a2eec1f905ea28240e580251a3617743d58911140e28f41208de707be16ec2ec86f70dea32946128d4d18be1e6451c45dd976e17cc68d836d0bba0f7c4828841108e263a2eec5bb0be6346c2ee88ed101a0914233818f0bb21bf427f45dd8b76072c0128d1b0482176437b86f5194a1b7c612827d1a9a317c3bd89a70c3e379c357436d924a218442389aa842307e4108836d1bbe17742d88cad05ca0e36319838c86db08441b687d30f9e072c6f38a8b0aea2a143afc6070bda1064736436d83f20bd401281cb06da1eb46f38a470aea290c3cc8c5e86db09bc2f98a1f05ea28240fc836d0ebe39144c8890704fa310c142826d12b11d7e2f981cb004a287c17a87970efa1d7c6f3860318be17b430f8575083238f4495477d8396009417a827d0efa15d46f38c5f13621e6630f86ae86db17cc51089b5125e09f411f871318861b241418af11c0908460fc82111bbe16c41728c7518ca151a108c2f513921e644e4836d0422135425586e906c239c43928e3b04d6256a108c4d51a6212ac519887f06c22b646038e710d9a2a7436c87250d861354255846702a213e416881811bfa09ac311897f02b6324c141821093930db45db81f886db07e41b682e5195a377c2d88637071b31d42a3812f025614c41c6495784fa119c733484784fa063c1c3cbc50c390db617a836d070e1e6650883610dd2296a1c3c36d09aa0e1c2f9836d095607e43748361132e243c13e8798870f10242f989c7128630ec519436d89aa07e417a873909aa0e1c1b686e906c22634481824504fa3934136895686db093c711899f183e2464507823f06c239645558aa907960db21c3c0250396379c2f9840906ba119c01284d5070e1ba41b08c5f0c3e1abc2ba88468d5f18042f684191c790e1e425882b1876204a1aec4d5095639c436c84f709f20f540c08c75024e372c36686c3039605441688c750a8e04bc0958623071a056c01e835d06ae184469f41f983f20e1c4f1838703f20bd4357858f13d91abe60989d90b12295a1c3c1f91cbe0bd452c8a0314ee2a24259838709aa323a0fcc1f90d5e163c2c589e48d5f07e472f89e70b1a29e2169c4170bd907e617a81f905a61abc60987670b121ed473947678b16276a169c2d30d5d1b5e2c58a468d5f163c2c589ee85a7163c17a8c131cc627220fcce5f03f20b4c2eec7cf1ce50b4e17a82d3070e163452d43878b620e1a169c7a11ce507e672f82f5141234c436b8a23126227c452482d30be62a2c1b083dd0b761e5c2ee8e0b0bb21abc0fc87668daf34c401282f51c5228444ee8c75024e04bc36b4e299a6238a473886d89c53135473a84631c5213dc1f08a329ceb27446af8a048e4f358437587271a9939ce2d88c75025e072c0128de70a8e0b7c6204c1389aa12cc2fb84651ac21b343938c131b950e1e23184d50966072c0128c75024e372c36686cb0d861b640a884f705a20ccc1ea8547070e379a647cc8f146139c63658da91b951b5e26a836107b6301c36b846f1ce229524f1c9e30b1229d2738c52f0c0e2f9c2f68e6d882e3102735c27d0b76090c6e7438d838a0e32734c6c90921397e1378e5e9ccf063c6f74c3b84fa30ea72fc1cb18ea04ac09780251cbe310400f838d84da0e32731c3610dd2276a72fc4171cbd0e36012802f071a02d414b82749cbf180c63285ec991f0b4c1ed8463191e054272ec6cd0d86054237ec6dd0df939662ef8a3c9cab16ec5894e4b83f6097413a468d84f61a3413b4e458482241a720c4b9144138f62978dfd058637cc18981b50ac5177637b86f5194a30946cc87810bb938ee2dd85ff0c5138d61e5836a9c3314bc71a4ddb86260d6a3cccd310e361b446e581271c32243c69887130daa1e646ed8a2c9c7306dc68c4e35862605926edcddb0626181c2b181fb04f51e666db85bf0a5a1e625e6c18f054128265e68a089c5310241b0846305a60f6c211837b0d661b12712c243054131e663c8c8a9c47388c2d785a1122d388e50685a3120538661b08ad8985710246154e1582aa056406b80949c0b10246164dfb803200b417c4a09941212d42558a06941328242578a349bef14bc3e44d1b9a3616842d189049b9710246e54a1f943e16842d18906943f287c2d7892c9bcf14cc2988d849bc334ec36f4dc39b8636e2234c46508d211b44194ddf89a216c400d808b05e62d326e1c46708d627c2632c12f025604cc03a85330a6231946e18d849bb714cc11a4dd3847e0a726dcc86b107a118c42c473b80261cea565c4ad159535e60fd8274871b36e46c2402580ea009411a42f5871a0bd417082ef099e374c2a281c50c4a35e46c2832f1b3d37662f78de08daf12ac27b86d709250e36267838c9b8713a473745df86c2177a6d2c05300b2029405b8da49b7302d40fa4da9824e31d26d2c40106ad35d66ba82771b1b05bc0aa4d8b80ea01dc13c4d85805e360e09782349af3374c0ad81551b7204bc052802e9aeb05540ac80d7035d2d365a683a69ae324b44d982430539346611581f494c3242c50f8a87125a29844d982431a31320613a8c810bd92ac62dd8ab09ad714cc2f64d5f86c21ba2485c90b0b42168c2ce890c9a9b14b42df87991b1934ee69d8a750b46249269dc59d0b52248a686cd0d0b46) (ReplayFast.packedGroup 6 0x38ec43f478b840a13ec3af4787882e14d461f475f8b0229e2372c2d70dca13f22e0c845096608142e0894111ea2054233818f09f6249c26a875f09f2243c36c84d112211b5e20a85ec8b8312cc10288e90be213ec2e089c514ee21d443e45c18966081447485f10b8209f41fe86d10dae372c09382770506302236bc4b3108e218a2e1c4170fad1706259820511d21e2c3c389ad105a1354233875f0b8609dc13a812703d6372c36b86cf0d960b5437386d90b8220a22e1c205135a20b43af846709aa1e1c3c584b3050631d40938dcb0dae1b4436582d50e561b6431785c189f213dc2dd85c30b8206140c68cdc91d316b42cf894090bf12cc26a8dcb198a324a422c205104b160452d48119af209d42b4857f127a24041898b7f0ac11c9e2f887268f5b01ec6f846d7935a1eb4416420d8dae1952102c26f04da083410281f912da20446828a409023083410281f9125226bc53d881114ba08fc13e85a30be612b46054813850a16ec5e4420d84de3414409820510222a1c49689b304fa16b42f88a4517f21b7c34d820d125a26cc13e82851ae1204e408859f0be20814682826f1026209448e88ef125e244c2dd84ad0e263094589826d11d12096682859f0be220942c089b5148e12b410848258b02298a409c8130b0224ba409c27d0b0226d2357c5b70c491a3e0148d828d0f09f4604420584de0812316c4d3187117f6343862c8bbf20a4653862e840b07e440885fd040a204c37a882510be285468286af0bbe17cc4788a4c8bbf177c347886e8d5f211450586af09aa063c2f98dee90bf1bd4682885f14d5204e3d5881304fa24244998d5f1269204e4dc8813132520964dc8993134a204e1b086e9137508162c085f103f217f437a8811104a081468284d511e6241443d88130bbd24162f8868f04fa24fc3af89188d1f063c26a84ab0bbe37bc233868e91e7212c25585f1031e1abc6f7827d12191abe23386ae902709f44094205902217f40fc86f50b020812412c5810bfa209468289c3132a267c362846710552096408880f8b0226aa3afc4670d8917f640881f9109217f440789bb14d624d426a84ab04fa34144388a4d031e17cc3af480f8bfa07e42688849102234143e5882510be23c42f9880f126621bc43ac4d512ad203e26a85bb0e9209f448b880e8e9313542f986df10ea1c943a448f1922a090c13e84d504da39344b0485f8f96247c42e8a3704fa063c2f9885e904b26e447889a5104a266c2dd84d508ce16344c18481049e09046018c050f730f4c2808cdb04e917f640884d103f221242c0820509aa12ac68285fd102623cc48b89188bfb07e44248d051022160410284d5095617c42fe89c310f6255c52b475f88ce37ba2fec1f909a2212468288110b02081425585f10bfa0ff43688905108e215a2fec1f909a2212468288110b020814255899f0f722444240882b08ce135425586d90e4a13e427b85fd03020f544df831306a60d6c168803d164a1d7a102cd050fa6081248bc18f08ce398436c89118d9624166e581271ae921d626a84ab0dbe1c4c39286c90daa18bc6e5859505062d5a430c27d1799217e36f869b1c4921560888bb0909333f42ce85a30b3e24d2420c12f00ea0954219483f896622e2414c52b0b2920460998603082a20366d982348fa712cc2558a3c8f9712cc2558a368f830b545f547b99376161c4c447ad88ce1d7a347ca2f0d1d07f634d868903f91eae4d2827d123d1e661f68b208efb356c3b0c7af0b251d7e72e8c2a86f70d841bd4727970a18e2362c36105ae054456586c5024e1b9c58a827a8deb2ddc51246d78d921b82347ca4b133a245c34788548d5f20fc4c6890314161a3e2f888468bbb116422d83cf09d107e60fc84fb826631d21fec5a317d10db66148c8a86bb11c44ee42f581760ff2108c23f0c3a310c34782830ec207f2102c36d0be628f20fcc35d0b6207e45818211040a0bd4543857115010bd617a8d170b1617dc5238a8310d211b4393435d842208141ae858b14c50d76108820506ba162c543435d8422081417a86d7040a17dc108858b144221a42368d610d9a36a47024211842216c40fc8b03040a0bd41ae84fb14ea15c453744fb9826295c2b88a5086bb13ec69d835c89f716c45818c130b160e362bc8a528423081417a8211071a162c53a438d9826162c52b421185ea0814485821106bb162c0e58025147a1f0423285f71bce322c3828703194a30946a6875f14e1084617a82051826162c2fb8a0f10ae0d842398ccc840b07e417a8211040a2a243e58a450be639cc5db892d136609f45308285041b09b44b84205842207e410282e5195a377c2d8838d0fee39ca102c211040a29dc26a82f514b228c45178a9f07be21f42338e711b1d081617a8a2f03f2083451d89231a36285c2f9885f14ea119c1ef8205176e26a2106c1cb004a242c0fc82f509aa1ce46f385dd06ba245c506885507be08345db899c841b063c665820d09f50d7613785f3004a072c6f38a2f06ba119c408884910520f7c62f86fd0c3e16f435788748bbb295c43d8467176e0d72108c1f905ea08442ee891d14ca1ee451a85a30be639cc5318a0904821bd45db89a28deb247413e8c43050a09b44b145dd842207e42ee82e5195a377c2d8838d0f8639ca2eec2111a36177450d87c5124e1f0c0e58de714f2))) (q (ReplayFast.packedGroup 6 0x271443e8a7704fa11ac20484ad14061c6c30e83f30c1623ca1c3c46104da0e1c41283fd10ea13ec13685f10b7613b40c086c707aa214425686fc8d8f09f430584fb03f209b42f884cb0da61d7c28f808709a61f0427087bb024e1b12276c24304fa17c4150869b0dbe12b43af43fd931611ac416438788c207e41f984ed04da17c4265860b104a16044e3887f14f2102425683fd0d8e23c413e838689db04cc13b88ef052613b2479c6c70d423894478c181023a0bc428f84270c3e13841688aff073d23be0fc8c870336147a3ddc409095a1eea362c277046a1b1413d4875940a11ac43f47db8fb609c23e7c6070abd1e5e52c887d08d6280a1c9c1f9099618d431281a30a4e0e4c69b472d88b634b422a46f586b61cb462b46cd82661292362c01f16b508361068c2c8d5f02a405382968d1f14ac2c942d58d160b522b6c56d15391a2e6b381f88c2f0c4c23e83588afb11f42e042d58b0a0b521b1c2d706c50bc623e8dec85ab07e426582d50dea1f3c1cc857d0c2e250453b84090d160e641ce82f08c2f07e416a87cf07320e742be87d903f20e6437a85f10c2e1abc1ea868f0d8a243c4cb8e6b1465185e0fc83990dea1a3c362890f132e185c4e846af8be211f434786c5121e265c13e86df0e262fac39286d505a235342e08a2c8d1f1fb43938a1a8afb0b543e781f90dea132c48d8a59142215f4345c6350d5d15f64d0827d073228fc2f8879714b50e6626d817285ab1f6c34581f905aa296454f839907e615f21ccc4fb14ee102425681f90c6a068c26585c90a4e134c21b843f08fa203450181270d1d0b5634581f90f5a07e427d826b1082132c31a862503460b541cc814085ab102425681f90c6a068c26585c90a4e134c21b843f08fa203409384910d9a1b44361872b02a20b54502885d9c762552420ca7910ba0fcc420485d8c6a068c265852708fa21023d6ca5b10ba0fcc3d6485d8c6a068c265852708fa1eb62bf89dc8d1723a42f881f909f620943458941138a29dc13e84ad0e262fac36482d105aa280c23e83f318ea102425684cb024e12446ad84d306be147c0a683a08d17209427d868a8da7147c29384e10c3e2bfc62e468b8d1616044a1468b91d217c40fc868b07aa0fcc3d6827d10a212b420486d305aa39ac502485194f221062bf89e68f5b271c2bf898a8d1723a42f881f90996210413e875f095a10241fe86d30e321b44168868b18ea049c6ad835f0f5a0e82420c581138d1eae13e85ff050a1eaa3edcc0d03f11f6631a84cb0d5d1f3e0fc84cb0b6e35b23e0c12b190d1eee73487128f5716ec121862a8e3b186c142871d16251e2e30085188e930a4c14a84ec8d1f0b5456484908c2f09f43e045198c62122430a44ed804a07e409982351906007c05f836509ba14621cec39d095a12bc508439d947e12e450d436385aa2742178ca59138a28c413e8bf684ab0fdc1f780be840b1ebc61641f986c609540fc820514fe09662c58a7c84ab0d8c0fc825905e2133c1028a950fb61f64347840d1b3e10cc23c804713ea09542bb8a8c85e307e4102836304b22a5452584fb182629a212cc4ed04b207e4267840d05f610cc17881cd036e09d470d82a702b60e7461e425989da09ac27d825906c607e443a86171826135442885f90e0630945588a4c8c2f07e41b1825909f621d442085a30f9e1c143818ca5184a35345338c750256185c26984e907a60f3c64980bd050609d40fd81f5037e159a30bc68f03f213ec1b182590f9e1c1442085a3194a1c0c6128d4d14ce181c63a812b021a1d2422b878b0c2e117a3c5cca11af11d26189858f13bd185e2f586070872158a276c25906c607e4012878b0c36185c25587ab09f6103450a89a50f76217417885f708e613b464589650e0a1c0c6528c251a9a1d2453347ab86c607e427d87ca8f171eac20684cf03f210cc023878b1c1206e40e647ab84b20d8c0fc84fb0f5621042d18c4b08ca11cc4284841922a304c48f47ab90821eac13e8c13122921d64b08c1312c921064cd8c1313491f3e4b285f910b909661b1820503f209642678d9f08f227e42c68a968dc3181c2f682278a6a089a32ac28315e212421b1c58506c50bee2068d9f086611e402382fb005a07321b1c25918ea081432a8a8911d2133c29587cf081a10cc168804706c61b8461286d51a9a2a14303884084ab181c12a46458bee19123a4c7d71932361232ac7490b0a19523c5c20504e1195626782050f1619546cf84790b0e280a32ac4d5099e07e4206843305a2011c32a81cd0dc206dc6308c2504ea17d458f485f88f2367a422c0471a1d1fb64d6827d124d1e7e1b08c148e93161412cc1f9040a09645278a7f0e9226f427d8a6d09aa12cc54a826b12ee31d40938dcb0da21cac71d8a968e93293c2f98a95126e168c259827d0dbe1c4c39286d51a9a2a443cf8a6d0e9216ec54b479f82661054303880c8e030a0c64945c186260d4a12cc20504b2160454541fd83fa0a7212cc5c104d6081412c85e58b022a7a12cc205108a12cc34788e90be214ac3c584d518ea049c0958dcb021a1b3436786d10dc61b9c39584fd0caa35946a682d510ea16044bf84b31b961b34361870109aa1b2c36c846709f2043c0c6818509ee1b4439584090bfe217c2f284d705060a1c12c8cdd04ea01443cf87ed03f60c4c5d44875903a) (q (ReplayFast.packedGroup 6 0xecc1de83bf07722d145a08b4916860c4c63884db18a5099e0af81611662099c59e4b2381ce2d141d783b116462d025abc115021a2cc2592c23900522c942f686d30c0e0782592c0290472154c12e81e0964711445a4484183d22ab235bc6bb0d6e32ac420484f80a6037c05f47e780de088465847bf84c62cda362c2c50fcd1a461318b3081a7034c18d86bb0bae0f9a2eac3b3169511d606985d707d1091e23a86ba80ff08742ea80d3075e014419281e903ca2ab459b8c5919522cd459e8161048e1efc15b800d057601fc66e8b4309e20dc471a8b48848f1a4436281e9155a316459a81e5166e32a459e81610baa034c10e824703ee0ebc0288caf196201bc0fd8b388d8b07a40f28aad166e31646548b3505362cf2348c54b064a0ebc3488475995e074a234c62716910216042815a86bb0d74362846908ea11bc4274b2188da11cc52046b9888610e42f643778892113c0de41198232047c0908b70825b1314096437386e62e6c1bb8b4486e70de41b98b428d5b0ae43df4323875e13d419183e88b23006c18b430d86e60f9c2c886b90d5a0c321f3c37307cd04d609a827693e709fc4f940118d020e8c0088304956b09ec0ba82748a27144c38a4ab396422ad40f28ab29643079c0f48b5c960713a46e480be958338ac58181e51581220613e827f11012c7e2068c3e962b0f7c27f49358b62133417789348a2b0ba428a4b13898e120c6d54421890610823b0c3610b421d842474b0f84da0432581c1e703d22e2a57fc5b518792bce2d48cea83230cb40c849f3896e27ca376ccaf060d129e20a84a6874b1bb469c83a495e316c42a34adf8c0618da449c999096e224a56cc8c30966235a45dc4b7096622ea566cacd159f07c413a4acd805e04dc13b4acb850212dc36f4ac990d60f7c4264ac583de09d2561c1a30a412aa61ac835b15520e546ab4abb89c23842429ca4308e6214a232c46508da219a555c46508da21a2554c0db01aa0d6a546c60904d12a1e11c8e1c950307c413d4a7b8392093a216c4cd05de10b2534c6d3005d255e1e9895690231054408419589e20652532c0431b89298626784328a2b103428a4a57962639246b74a518be612ec36f4a4b8036019a51dca3b0af216142c58a8e947728ec54b8575152128ee2b78a398b022a7251bc587152d28d62468138945f07a45fe428b95fa2c3c112825b0515289603e88149373339c13a492b937224ac561489b82be32d407f480591a220140c7889a944305ec6234a1f837608cc0ec4a178b8e00fc50ac0a918ad137606e81ae893f13745b2849e941b11b425d8dd887cf0eb41f34a09896e37ba486c90f0b162432252c0c308bd0b3e2f584a1094a0b3c71a4a0784fe2d9a4f3c41908b5278e02382c093b307bc0fc49d3875e38824e4c3b505760c124e1c16b020d26e608d811516e926ce02a8e5713662e2408a8b7c9367044408d8ba493530894145499d8c061e224cac4b50dbd173e25a85ce880b12cc23284048f9b12045fa47c780ae01540298ad5173a046c5b9430b86161f1c02b80590ac11f1e3e685750f8d1b1e2ac86c68f1f09fc3c7499389922aea399c3af0e652636087898c8263131409844ed811e13b2347c59f0d1d1b3626286cc9053167c41445c98c6a172245bcbf1116d0df625f837c872713141c94659809a19624c8c1611aa50e8e0268e5287430e8c31183a0931b057c4194971866600d402f496d822a1ccc1938c67020200440018c9e849717c45fd42498496092405f4961895e18e24acc2451885255e1188d88927f1354649493580e601e41d3493380ea01e425247978e121e5c58d492f8a620b842a3492d895a2faa495c11b021e2b5a494c5570bd9248e0d18d50923f102421349198c12158a48bc0a915892456017812f04ed0b4e30582d2922309dc0b7868c9213397456c437d89b60df2482c2e1082210ca479c607159d23c603a807704f523be4778a49096a2842477c4b30972288a160c079058121d60978158826304c40ac439382620e4a42ec4151c0d0bd605382f490a3011c2a342c1858200ba418c831170e2b3408a8b7a908332ec00486a2906703b465d4831904a2b7c08d8ba2904b043c0888af290230b341b447db9c0e1f063698e6c8f7709f46e947ad879e0c5a1b3c367073d1e5e18f8b22825b04b425047718b5e08023b1c6a1031e332a369c60b159d01160228c1a8d8f08ec0ed46c58d8a20c423989d28d8b11b4232883286db17dc1b643838bee0e0a1aecdc31b720d74524468b811e37aa287c0510a1d14762658d6c89db134461143fd872e27f42bc8a0487ef1dc42bc877487df09147264399810a055a1c9c41d09410e1e1478d2485ab132c6ae4087802a0084029805905fe0d62012c02504d616140fc84cb05aa118401286350346149c1f98393010e09bc3cb408783f2132c16a8461004a18d40d185210732149c3e084d307e60fbc1fb839304de1b143d68127108221d420484ad09221b44395857f10b9009634585850fb6212416a8461004a07e4265826d09f60e1c3b1894312362054305846b12020fcc1fe86d30a3e021c3e084e109da02fa1fec60b09f607e41368927128216ec2958763004a0ff427081a109db0a4c40843fd83f20fcc265851d0c3e31d4093814d0efa0d7c62e438788c213ec0fc826d0be2132c1c38a59153e) (ReplayFast.packedGroup 6 0x6ce015804f03662d2421e8b47062e0c640788b31042e03ac62c8345068e2cd459f815f09ea0fa465d8b4b0cda2dfc35e869716760eb41b941b381de0f54015804f062e0c6420c80f11662013410b80eb09a605ac1d88103155a31641a58347166a2d1c22c851f0d021adc33a84ef0c06051c2b887d08207001412b80cf00520772027c00504ae03c4598821701d6005c01480bd01560eac1e783c9078607845a48b43168a2cdc0b5807101de096c59e8681009e019c1528aad01ff045459a404f96620d1c494400581e22cc410b80eb000a0eac1e783c907862d245a18b4502d601c4077863a800b005c07f8005168a013c5938aac809f086c0028b45005603fc18b801d004601b40d980e70df62dd41df4005805603fc18b854901e22cc410b80ef07d62d2421e8b470baa2ab40f4810318f60cf459d866b18ce110431e864b166e017c002804e8bab3164417811716690fae077802b01fe0c5c2a4841901e22cc410b80eb02d60ec431d800b09b22cda07fc0ff155a0fac59b821b088300a403681b3045a274a1f5c92901ff03fc33686bd063231641a4834506962cd45a28b3f168e13d41b983eb167606cc5bf85d481ff03c45988441167a03fc04f815f03662cd459d8c59155a19a45ff410381e22cc4075843d18f6040a334c239170903fe2208b3d01e22cc4075801d004603fc1a38aad022a2cd4342821a888303c459880eb1c250d1e62c834b0de62cd20d9c0f11662013410b80eb00561104118822d045e08ac5a58b37167a2ce40b4806f0e2232c40778b450cd20d1c2a681b30c7a0d243358aad18f6352a334c3170a92384c32cc669036511060788b31042e03ac00e802300da02fc37d884f0182038c5a28aad166a04540af80ff0cb2319c000864b08812e160788b31005205ac5a4844909b2076a4e9c3b9169615640ed42198c76095c0ee40f181e2086459d822d166e335c494c1e71559086642080f1015234aa078c02301e208643f3c6ed166d03c605580f1167a086459b81e516760a8c12946ed80da07940f38b3b109e2ab22adcb3b0a7f078c5564507803a008c03680c101de02fc1e38b4481e303c46cb421984c6086226cc5550ab617b2114c02903b5086601481d8842f086410b802903b2086426c8b4b0452028226cc217043200a420c81db0717154c4944219966e087c59c82191676089459e8273071512665568841167611d60f3849887730ecc1de83b9168a2d045a180790df5001e0b48115000e11d43238663020911d60778441867e017a003c169009a03bc0008007000603fc3368cab1b7e1aac2a4853f168215645a583b3045232c21aacb410a962d0415c83af06320c1c65786bb0ba219d2110cb3f16820ae41d7805100f20c64077806d079608845a58475166a0d5402980df109e3394673822f166e2ce459e855102c21bb43f3435580f208845a58475166a2d0459f83d5155a0d5422085490aa212666df8b3688830ebc077844088eb0f540368c5901c60d5428382ad035d08861e58b41167e0f540368231109e0d54110845d989e2cd2110c06d079608c44278aad075e03bc1108549088311046a74221875e014407785051a162ce459e806f02c20884658864912e2110608a844116610fae34b86ab167e0eb44e98b40875b0c6427a80ef075a2d241d8816307ca0dc426c845c875b0c6427a80ef0bae11d41f583b306e22d2c707845d0932113c2f6437381de0f545a18373075a0f925bfc3d100da08c4478884e89b3123426c4b7b847a01b40c94b75846232fa525c0c90242017a1d1c3a3060920be5ba82c7057e2cfc5258b4507420dcc198882e94972dd40708a4a96eb0f3c62c8b350f5a10f42288b4716622dd459b8559169623c45bd83e916fa2d121f4c3b307d12dee0368217043a2dea5bec0e119710fa60af804d01de13d42e8833b0d6e0fa25bdc84f16752dd60f28c5116751fc631e81b28de7045c5a340ef819a034407746c7840607d20bdc31b1a39057618c835119ee2cfa036c06d02b905c60f28b3680db01b4067c1e7166d032e06780cb01df2cd462c8aac8143097459e406d80da2cc405c82630b8d01b605c817b04ae03bc556806d0142045402e8b4b166a05b40b881b51b5a1fac5a486c70a922d044e183bb068719b435581d282f702e42e3406d955a029c05c81e91676171c131825d166201b46268b3482bb2ab4077c0a71a0d02860508115166205e459e817b08d1028659a816f167a05c4234406d955a032459e815d017202cc056806d16960d0c0da85c71b7e03bc13282570a92154c5a085ed065a02845a4817716661fac3798cd10cda319c59f86ab0c961b1402f841d000e14fc1838b45076a1fc21a1caad043707a459d406d955a032459e806d166605dc23440ef817215646d640a18192057405380b9065a0eec287821b04422cec59c820304a101b65ba8aad01422d041de81b500d902860da80ef16ea2ab403683b307722d145a1815d017202cc55685c704ae334459f804706860b042aa86d280db03bc036815d017202825bac229043a2cf45ba8b3a96ef095c0ec4b75852a1be25b8c2630df1189e3138b4a869f0d24525834e96cf335c59d4b6583ca2cea33fcd3f062d003e0b4804d04b6002c658863b0cfe003c027400b8012002c5e94b5d8a920c641898b4100a233521dfcb4b0152))))) (q (q (q (ReplayFast.packedGroup 6 0x8c40328b370aae00d45b8805f1662313c07f403580a22ab4002803500cf2cfc0da86c480cb24a4028cd0700ca152404f8b4100a22d2c4788053000a037c0708b3b168a0ebc1928067166e155c01f81b5005e0e2c36282b7059a2cfc1838b43195e034a033c0ab015223c4376406591e2019459b8067015202ac3764067813e2d040328b370a9e2d9404f8b4100a22d2c4788c59166a014c036800b046202745a280bf168603bc1d7832507a60aec5a4830709e232bc35d83e51ac601060208c5680cb01445a5823b1b5901464788053000a01442a4854d0a962cdc5a08dc1167201945a280ef0766174401f81b51b5a00bc05482b7057e0b1c0338b3f16860c64186406780ce1ecc2c8406581c20d3a028c051166e07945b340518136051c04f8b41077a01fc5a28065167e0c7c15c83070d56014462c8b351b822ce4111850d04ce19740658dbf1675026e04f85b911e2014c0028561007e06d4017853502c901fe04f8b4100fe2cec62880c5168e027c5a0807f16760c942e880ef18b22cd41a88b3f01360d546578b490d76088405040c5813e2d0419285d101de0ef462c8b35048e0c8a050c3e71685027e4788053000a335c59d81e5166e00fc0da802f05920b2c26c85ed0c16077204ec3cd0462213a04dc3af06363382040c06d079e086c11680231c19016e08a86908047008c0ef402b9a5a2d22011c0e3166a039c5a2800784ae098c12e8b31000e2cf2007c8f101962cec0778b4500da016c00786fb01922cd406080231a5e32dc22b402381962cec06482ad1669003e55680cb068d002e0738b7480072ab4001800b167601645a083b5168602d405283ab04a2083c73b8c49070a1002001c8f100da000c11886668017015c5ff4003966a2ab459d800b022a027404f83ab03c62cdc0078b3d0536008c12b802b09d6140c44d8197168e1734001867d0ab219245a0832d149500ae12b8b35155a002c04f83ab00da13a4015848d0fd62ccc040810480472ab400585c6801f2cd455681e3166e002c011800f0057059c5a183b5168215641bb81da801f1fac0078b32804703f41d5806d0a06095468585590aae2d041da8b431022116a007c09f0a0212340408100801708ec5ff400580da008c00e802b000a2d041528b3300160eac1de83bb076a0ebc5a58b4916862d1424e836902ce09541f9823b04622cdc59d8b7d0a7d002e1528b3301e22cc410b80eb003a008c036800b1692026c0078b4b06960f4c05f80a1168a2fcc67a80e1166a2cec5568115018902860078b4b01422cdc0058b49003a008c0818b3518b2255c2ad41038136003c5a5834b00162d240c980a1166e00145a080f11662013410b80eb002e057c4b6868119622ab408b8caf02b9003e0058b490136064c1528b33000a2d040788b31002e00740818b3b19ea2d140078b3512da31cc556400f8136002c5a48103167603c459880a1166e064c10b80051682154400782a91679040e05081708137028459b8005168203c45988217013607845a58551001e2cf41178b64813702f40508b3700162d240028b4101e22cc4075809b01de032c5a28b3b020608c4115810716962ce433585510fe107860508b3701e22cc410b80eb047a08dc59e8b3902d2096c67640a184322cd462c8aad03c215240788b31009a02841168b3b0196085c1198b3900de08e459e8169196232bc0028b41065a074a10cc0a103c208cc59c806f042e08b459d80cb01e22cc40268239167a05a46588cab01d6005c0808aad16ba01a20f0c0a104662ce40378217045a2cec06580f1166208e459e816901d600a410c40a180162d241528b3301e603c4598821701d600a40c980a116960e2c1a581e104ae18ec0b48b25167902861908005168203c459880eb00520d245568327045215240e986a918ce076412b8e1301410d260028b4119ae01fc59d432180162d240c980f116620074011806d168a195c1e28b35017e057c0708aad022a002c5a482a5166600145a080f11662085c07586810a1e01c41908b43167e12746224193803a008c03680c101de02fc1e28b44801700a40058b37032608e45bb800b166e064c11c80f1166205ac1528b33042e03ac1a4863b00de09cc59c434980520d220c9c00b166e00a40c9837301962cec1168349869215240ed4373967a03ac0788b31032605ac10b863b0696189a0c9c00b166e095c078800509a60a9459980f300521da40ee400b81e22cc4005825b03262cf2005c1e5167600145a08373169615441d680f1166205ac10b80eb0692002c31d419383ca2cec0028b4106e62d2c2a883ad00da095c0c943ad81e22cc4075822b045e2ce459e825b0cb2270a1b9c37306970a94599802b00e20d2c5a1437383ca2cec118850701e22cc40b5821701d618ec12b825b16f62cf20aecb4702ba01a21a5c3cd026e0dba1a4c005168203c459880eb003a008c03680c101de02fc5a283c507822d243878b42854b049c078841901e906ce2f580f4809f03cc26c400581e22cc400281b3166e096c59e804f155a095c03682a50692064c59d4349809e14fa152c22f1a8d06ce0278aad000a095c0148cc90435013e0278313002e01a2081c0f116620074011806d0549013e015804f062e06cc5a2834902050d1e59d822d019d0a9669180e7167a339412d8b36836706cc081c1031559) (ReplayFast.packedGroup 6 0x1ae60e8432809b00fc62b80e10182028c50b8257007a335c0da8081195231642a480630632014c18982cd0a5e154c1138cf1009a03ac0af81070cda1aac0358b9306122e52035c1f7007e315c0708a1704ae00f466b80fd1aaa08a45af404d809a2f6c5ac8bdf17b22f745eb806b043a05a404e42cd85a629a2131ca7f152e2a543748a6c81bf107420d802e80c7098c50b826d007a00fc62b805319ae285c05180a9015636b4654806301be0bc41b585e119e216d410a40df859a1f5a031c063142e00fc62b80a91b5a0384051803d010206d402983a101be170c01780f31bee0c361868a3306231614513430d8b161604514404f8622013c01742378b0216145194063807e315c054806300a600fc62b80a3015236b450b82370c1203840408cf30b8108de2f5823681bf2d4406f8b4f06f22f0a183c5b500b50206478803f18ae02a46d68263142e014c1a2835101010bc60fd8acd06dd0b26142827f0e3d02063048d9b0101076e01f81da8453095c0fb839b0452174c5a98d55178d08a612b81f704d600f41368ca904520b1e4dd8585138d076e50a81da84c7098c50b42bb826e107407a425184a2316a15cc41508b10ade5b784bb097222d2156cc190ba63002154c2d903b90a963c784b71b250a6e14d8a290b5e24da14dc5ad0b56243a133c8e9126e168c54a426588f6012a08bc1171579097608480f484a31eb46cd4247881a0dfa11ec4b716d108de07a82268467062c5034231912612ec2598896845b2a2c2338a5a84530a6c5b18d551765089611288710b3e21ea112c5a50b3a21ba111c8691056062c4034221897e127a012c53b0049051e31a814682f70ebc0bd421f840e325a10dc4791b4108663188992842f13046b9420f8b3e177a102c5ab0e4d08062d486fc83c312e4372403988c200e20efc11310490776261836683b3132417841d389d620fa0e7c4ad1b9506f626485b107e60b941cf41b1896a2c520cbc60308f618520c9caff03f104860c5812082e3126c22d4167831e119c7304165899632120b0c60706262c72036c5f300d905761898607081a11520a3c4cb158504b613f89588243194c7248a06821b043454e85bf153d04362dd85bd15350416303845a8207139c0964101850201f425e8c33040103fe2f885f313a90146257805081e314bc61f40ef943e09d413d823902ea0a5a073c361040a164a071c4731afd037e5a88bb481af02a469440d381ae025a067c5bb1051032e0218158818b286c2d78926814312ac26a8daf0921000e00183d9013e160c2bb8a8e813f0f6454b853b07b215b204ec6ad077a18fa04dc029002e0732034c03f00d102060ea86d30d8901e61898e2680db12ec0364071862601be23e845680db03dc6c0406788ca214a032c0790796361a02dc3f3036101461b086b50925012e206842c806b04bc011402b850a1eea011c0171c29002e637830a80132b6425d84b71491001e2da868a800b18840ad4003863a15ac1958a0480030014000800b015602a405180e7168a000c3f34005800200145b28b368007000c5a08051155a0ec41d98b4916961564040400380462cc40058051075e0ef41dd8b4517e62d2c0018b48800b06d400580a900a22ab40ed821b001602a403680e707722d145a583af0ab22d02000c00100ca32a459b400180a22ab406780051676000437c40058002014455681e3000a06d459b4005801602a40288aad03c6076459b4001967a002c052800500ca2cdc003806f00e22ce45a181bb0002278c59f4001800e0024000825700462cc40b4800b0182014455680351676039c0718b45166a0ccc08a868300bd001e12b8051155a00ac003821a8057002c0608051155a012c5a28bf301ce2cd44c88b3a800f002c0288aad01c6001a011c00b01820144556804b000a01b404d80e701c62d1459a80670d4a02840118b570242016c5a38b3704be111459e8b4102c208941938508804700ac59b80230142019c005809b01c62cd40608051155a012c12f8b3d02c20894351806f1672027c14c809c8143002c591809a813f026c101824e813b00ac59b802304ae019c349800b0136038c59a828d167a05844d4402b84c6008e04d800b00a22ab40158b370046181c04e402b8016026c0718b3500562d042288b4902c6039c5a283b1088a2d1c27a8051155a0cf41f180670182012c04f80c50626252c3c980a0818b25bc0a380a1839e1a8a04fc0510a921262015c0670d4a002c04d80e3166a039c5a280c100a22ab40028327075e1a7c4e481d316962d0c2a485051672087c28781630055027603386a50016026c0738b450152014455680230a9238742268b4116462db2033c00b013601445568065166e008c3038067168e10ec0de8cc900ca1efa033c00b00a22ab404d8065166e008c303864701c62cd40738b45018202940518005024225c4033409b967605c4002806d04c60432005c00b006b0144420400b80162cea007c22b1c5d001e0038b348017002c2a4803480170144556800b00ae033a005c8f100a22ab4002806d0016079c59b8ce5045a1be40da826504c632a41d5800f0d8a2cfc04d8b411a9e016c22e409b967a2d2c1e7846880ff06f40ed400b91e201b411880bf001600d602884751559002e03688f100162d140288aad079a2d0c1e88b4119be1aac326833f01de)) (q (ReplayFast.packedGroup 6 0x2006c4d31cde0c82005c00b049a11e405b80a500b2014c1ac835b05c61002005c1db049a0c2c05980a5001639bc0d48253001a007400f803300920bc43a6404980ae01540298189021e2b540e88be70ead00ce3a881890e6d007e737801f17ce0fda00fc05700a62b9c02a8ad30026096c57582a31c65007600681db0016016402a8bf504a61184126830b063200cc00e80cd003e13c408d84f30e9a1cd439f873700be060c61086470e0a1a9433186c1106605ec5e0401f83b6002c129800d003a029412680b30352015c0f38bd500b2015c02a8b9d17a205ac07681111976319c399401d814a093405981a900ae00740f38bd50632016402b8055173a2f440b580ed02220eec02785790e9900760198bf508c239bc02c8055049a0c2c18c80570192046c3a687350e6e017c25b81830bf6191c63c86a50cc620cc00e830517520d341dd8d1d174d00765f38e3e801b004c05a80a500ae014c5608dcd1a65002e009826b049a02dc05984e9082a134c0ed830b014a015c02a81a9001a118421f85ed003a1d743a687b70eea002c0c480f70bfe38dc2fe401d89a60c64024801d0e6a1cc43a98751096617ec6108645070631e4202870505060a2414383b301a21b0432d865d0d2a1aac145401d896e00740c485790b0a375c18d852f035d007600984d3003a1cdc2ff86451afe31e4141870b07aa09dc13a86dd035a03e400f82b50c3e04f43a585cf0e79007e05a801f0d8d076e12681db063a004c0c0830b016e02cc19284d309d204cc5bc876b06461dd2192c30b02e6094c3b5877518261db218ec1db0302093418585ff064a0c743db84b308ce0cac0b987c309aa10242fe8c1101410cae2ff830b016e02cc26984e90bfa0c9e1418b98863b09340ed831d002602dc05984e9026636c218ec24d0616076c0c0832508e617e438586dd1b7a05cc737831c864b17fc3a6873f080a134c26a81730e810c8e2fb8404860b015c02a8baf09e22eaa0edc24d0616094c006846103b60c141848e6f02e626cc190c4d5063b016402b8579179e1ef2184c9b309aa05cc3e14305849a094c00680b7016613a421b801302661b3413d8b9902ae0e3c15ec2a70c490a2e145817b82f60c1415e84228517004c14c805900ae0154029874305162b6a0edc74d0e7e076c39b421d88be181c10e41db98421c143658155024e073c7238740801b09345fa8b2d0c0e17d4269830b0632016402b805306121d3439f87370e8e38fc25980390c8a0e0c14385c50512076c5f68b01001a31e2184c24d06160c8c23984670f6d094e1358012849b004c135824c8427084c491424d849a1dcc2c58774849b0c7423e832109a6004c31a805900aa094c192824d1b36136c18487f90f861edc2ff8409064e07641ce87a90c521c94365848f06c21fda193c05900ae16e42de85670fdd0c2623687b50ae20c243d843258642142c029805906b5094e190805900a6094c191c05500a620c2190c47d17e9094e285835a849b131c28a8565147508a633b814a835f1d543a24087898236d2010c855171d004e00980b5014a005400f8021049a06bc0e6808706420c8c1298b1304510c8602980a5016a0084126805715820c8402a8e331256043c0f287c686470c8c0108053014a02d4126801f002a07340d780b300b232dc288832f06ae15143124323810e0bfe00982538f42162c3cd40878042029405a824d181a06ba010c0b5014a015c02982530042021c0e487df15820bfc2c287f885ff02d40528253035e004c3cd80b300b2015c029851d0912069c554875b036b38cc0a18ab2835f0c840da80b3014a015c029830b035e063c7194087804207240da824500ae014c05a80a504a60c84059805512560bfc719858b035e069c28e87e28043004c30f86230b6616d404387950fbe00842c587e2810f06d417f82450645008601085e90c2210bc04343238ade16143f48e510ff10bfe02980b5014a094c02b8321002602cc02a892b1c6606bc2c0856f0b0a1e6c3f4878b0ff1008601080150a32185424382fe86431cec190832304e21d3402b80550c1609a4141832509a62cb42308644864b1cec190832304e2015c02a860b04d20a0c3a6830b17ea39bc230885d0c8a13543a043238e72134c3e64321981a0c763a5858b0e990c161d7830486371d1c07b87b08613016402a8d9b17cd076e02c805700aa076c5d642ff85fe3692178cbe7043b08743a3422980b2014c010801506b60d641f9851b0a8a0bfa10ec5710e950036066800c83b715445df41b58eee016402a8785043a0c2c0ed84810f1208a426984d50ef6105422f8607036908a63c2821d03b611843bb84810451076e02c805517ea366c59681db133908763c2877708fa0872114c7890bee322c3818c2515621e0a10ec05900aa366c0ed8c0d0f11076e5f381b58ae21dfa0cfc19f073105a66b58ad082bf17442eb8c04820f01d44fd40818c6a1482031c0630b0a0cdc2c789f680c7018c51b8a0480c7160419b404d94da135453f4011809a01a2006c011001a0e8a027c343197501360da81db036a02040268ca900c600fc0298d8b04ea09dc50f804f18ae029c055815f143e0e6c67886090aba14d456683d506a6041c23e84e882bf154c1664107943e182407e855d0bd6368a070c23f048a250a060c5f10be6293a04ec483048d) (q (ReplayFast.packedGroup 6 0x3764690847e82bb11e40ae40fd844a0f2c1e083c9079a11b41dd85fb01ee183451d82f1058e30846be86350e0a1c2c1e386c10ce2062464e84250246134c20380fd0c0e331a163c0f71842183c38286c1085237642cd847f0a7a0c6a112c5f70c1a0b1c1e083c9044a11b41e6c58510e1089625d8dd91916089438580f7030e19c409281e9162d0f2e1e084bb0793161452643c78b0a29f21dec58515250ea62c583bc873f15e443b408d882a136c5dc4089898616d41d4839f011a02241b280cd035d0f062c288d8877f0efc25984bb11a10efe52184b711790ebe25588b086ff0dfc1d743bd8af223721d9c06707650eee033858512e90ee61898607094a129a1dac3b5118212dc52343b5896612ec46a43b38af225e21d8cac500ad0ebe50784bd11810eb623c8430875709d455a8296874704bc017439384ee09d409589d900ad0cde2048ddc863b0c7419b8a1c86f304dc11a4103820610541c98ce886ab0de44af84b7111100ee3038313007501e63038078861722ec1858a4085e30bc41aa43a18392018a1ccc1c500a50e5e2678905085e104c02c42f185e218341c7c063071714bc58f4191832222cc25788ca832312f42588a18827f064409f42f186ee0724178858f0ecd0bc617883878c1a019c13842f18b160bc21c2c0f700010bc6033858f12a60ddc0e285fb11fe0e0c297838505e207e431a8a0119161c1436086cb070e273c11a8133024e38144f243878b622bc437f82d102a227921c2c06712a617ec4548281141a20ea1c1c3831402168c47f404582ca011449143838b3a16a447e437f897612e44594379897622321bbc60d00c50dce0d181f886d7089c2af41d383a622e4256891c85bf0b7c57842b98af20ae21abc02f035a0b4a15cc2b906ad0d460558090868b16cc6ae42b98b3a16a449c41bd837a291c25a8a0e837b12cc72040e39556291c239885680cf019c66180e3037a23c42a080ec837b0d441aa806701c617bc305847d0b1615e452988770bee11b46458707039207140e5893b068a04241358a99057226fc2d181bd14e209f44b08a2a837b0b941f981bd18e20d4a1b4c47d1a9208841b5406781c60d441aa821b06a2038c03381c90b1615e4541893b04d635fc43b89bf0ec61c321b3c57912750d8e2c5857914a612cc54143579532168c49d43558b1e18341cb857913f90d46071852f11e203b21a7c3c703ae172a1a6c47d1bb50d1647880b7035a151a008c3450022389a1a5c805030e062c433434980b214c407642518a6209421a3c4b91bb10d0e1408144867b16ac4ca433789722902081c4150205019e2bc8066852b0a4c14a80568667387c1b5432f8bee12ac26a8c7886570fe462b40e38b0a038a04bc055012e015a071c60d14761834031858b01c611f4189832b14d60cbc6618a4c865f21c42368d7f0e0a1b040a882d106a60d641fc8d068657136c5de41018b5e0402191c4bf0a4e148426f805484b303f409140e384b2162c071860d00c60c84526832304d626ea191c32310e10c960ea89188647063c2fb840509a613540b98a6a8643133c42f431d896a12cc50540e384b2162c46c84b704d626ec438827f03160c7452684730c1a18dc62580e30b361c2c3c686dd1b7a29aa18ec18b04fe03dc23985f701c62c5c38581e919110c6e37f8a6a861722ec25d88ce861309fc52843058502294217fc41704390bc6236883a82fb033413a401382662e64009817d0d190b8e23b8246859b12fc6ae42b989b60ae2160c08f09a2055a150c4d51c610a2e31b8c3c851318d4660403389a200ca0bac04f02ea27da12dcbef0b31095644384b71295094e2198413082209360e381a7838200ba0bac04f0b3a27d205dc0ab0176069a06cc1751b19026e04d8138812f0694293406b81b2025a005c00b00d5041e005810681bf002c06f424980160b320b4c00b02d101960058064844f002c113421d80161b820edc00b0d8906be0058acc835b002c6bd41a980162c0a0d0c00b15a1060e00589b882f7002c124414f8016245209ec00b058103e600587c081db002c3ed40cd80160e1a064c00b04a902fe0058798816f002c6f940b580163802059c00b16b502960058d588127002c0d0405f8016195a02cc00b1881015e00580be80ab002c1f8402f801600ba029c00b183900e613f81870541007650289d1003a00e44f8404f8b3e169450040499102224414088ea80730f7c6074033811e13b40ac835f0929007e0218098803b27741b189f88027071c00940158186380a009c00b1b7636540f880de8017004c137800a801b16c4680400b85fe002c126830b01660294006874d002a1f0c26084c50f6e06a43ae818901ee375a00ac00d0e9a002c126830b002602dc059848d09aa13a400a801d029e36c200ec24d001a1d3418584d5016e02cc24684e90612005605980a5035226ca006c00b09520934185800d002a11cc07186450e160a0c36e84f9030200744d9849704ed00760c080b7016613a44d94015861602dc05980150e8213a45fa847918261cfa00ac5f709520c2c26084c30e7e1cf401c8e5b18f10036126830b00b2015426984d5001a1d0420a821c801b0934185800b01c61c2c36e87050d8211cc26984a900b201545fa8479001a130c20a84c508be181c2bc8015014a024c3d887a50eae062407b84ff1bd2) (ReplayFast.packedGroup 6 0x23c413781cb038a150c06883fd012a16342bd8a9c82370dfc00e8143099618d416a8b2f023615040b285c9086e10fc2f64143803a0dfc04288f104de122c1fd81cb038a020c08a83fc82372994491401d803a0a8c1bf81c50392346413a40fb8be2040202ec07d0ee1007600e88f104de09ac1bf81cb038a07242d88ae3032a0034041848b06ba143401b83fd065a017451783a506a20c5a02ec03707fa0cfc7218195072234e402e4037961a0794580401d86fe07140e5801d006e06740d28cc311e209bc04180fb023614446ae85450a820ff435c813e82370ff41c48d11022b0cc41a0833506762c6207dc517068e0ffc2a283c300bb0ff43cb87091cc900de00e8635056a0dfc0e4826f04d632840e5809911e2071404183fd012a03ec0da8ac0803b09bc01b848b06ba017400e81cb07f60ff417c833080bb23c402e81cb01d70714041c52f01a10176137803709160d7400ec3fb003900de1378037056231ac38a805d01060ff4075854505c2189418b842b071103ae218834d027d020e02e826f00050176137838e806f1034478826f06fe072c0e480990716020c2a182e10bda016407583fd006e0ad43108d9f0d72111c02e403784de0dfc0e481cb01320e2c135850d081a020c2a183fd11e20b8402c80eb0bda15141fd841f05320a9c15e878d08560e24229844f022a2b045598e33006e050c08f82871011020e1bf81c903960264135838b0a1a1034478826f053210cc3118621125e0ad402c828301d610c4230808707f6107c041813f088a10f408acac1156638cc01b8143022a0d4c197408381060d8c1b6836681f715ec46f401d85ee0072068c8f305fe00ba02ec26b0a1a107c1378299023610fc1fd803715822acc719805d0286201c2c58808806f2b045598e33028600dc07d865f0cc2198c33e898d15c2034456e411b9b3a0e2422b82f5188d045608a811102362e740f18b9e822b04545c181e317010456495811503c62dca197c80110120cbc3ff437f84de018a00ec33100390d36221867e867320ec2c5883c803b0ddc1fd801c86630d34198833916550d9e501890113a222ac502824100fa16ec5b0435386a621a41ee884286c72b941eb435387b60f84425434d981e0cfc58d4021869a078c010434d971a04445d643478a361c8a195c8370af220f218dc20704f50be617c83fb057e0e22063c0c7019216da18cc2031c71070e25d84ad1199036e51e84b11181024625a84af097a2312005c93505de13342d88905169a010c00581c3012202ac06d836f18f90c4625884af11610bc646884b114bd0b3e11387c881bb037425984bb11a505462628133059d00ce0198150813b02743e584ad14b903660a780d9005d0b7e26682ef038a072c00542c78972241a15cc2ef010d0ab60ca8058850f200423787fc84b7061c0ec40d9825e036434642519942287c13a413d8cca04f400340a581ae0292102c3af115d076644e818f11a9057e0af88650f2226ba0b1c52f04a103460688162810b379404241658c6a05920d7cde5072d065629882de818317bc0604183819a060a07cc5eb01f1039e2d080e6831b12bc3b0416382c606520c2c4b9040905ee6c581ae82bf2264401818f119d04c616c805a8207181c189840d08f21cb2029c0530ca1037652284b7117d02763e58a4080a70bac0298420812b02740e48387013a025430c82f100ce183408180dd05020ea42c583b306fe0e7c2fd81f90c6a0114656838d057211b464587050e061b2c6528c251a9a31d409381331c0a29c2081c31b013903f61ac8d1306a503762c5836681ab057c156409d813a162c1788387012a03540d184cb0c6a23c423e81d9028e05946ae84e309c20fe42db817b019a0a2206ac61b07820f34033860d147617dc23e83130c0e0b1c1e480f708da322c38286c1084a10a420382d10e5a15f430b80170655027604e858b077500ce1688032813b183451d858505e202542c583cd078e11cc2fc870500ce0c4c3038ca501aa1c0c61283bd06321f7406e83c1013a29ac0818b9909a61c0206ec7dd00ce0c4c30383cd0bf21c2c36e8705194a11cc30c8319193a134c04e8a6b082a17b41dc845f0a520d7c061825a813b17ec645870b0dba1c0c612870709ae36f449f832f030a0634143879f19b9023623e808c812b162c17880fd06420252042ca6103960e62022c483099e09c404e86350346248c0228625010a1c5a06ac7f51aca1f8204ac0fd11e2183404a83c914760eec1e685fb08da03541e384b30bf20c446ec859b109216140478b05080e10245358131038e087206ac0fd079a11b43068a3b05e211f4189831107e60d3437a80d501ba3542188c3bb0bf611fc1a38310812b03f404a8225839207e204ac0670c1a09c407e82f1012a0e341d9839f08da17ec11283cb06c637621e5c3b3073e17ec23680670c1a08946ec84b9057216c46808270812b132c6ae81a3039607242f085451aa2025406d857c857315e451540fd81fa0ae410d82f086ff15e454c42b981fa089417885f70572201c46083a908da17841bf8dd8857317dc07e822505720f2c506838c879703f418dc2f100ce08ea15cc0fd05e2019c1cf823b80f2386411d85c6844b0bc411281c9057108962f081c9121503f61e683c101fa089417882c7898e217a112c3bb0bf60bc41e384b708e6)))) (q (q (ReplayFast.packedGroup 6 0x96c0d2400194760724000405d8b4e0cba000c0bf11be000425d8a55096229cc25b8a85067e047404389ff05de027a000c93d0002270405f88df04fe08fc0a78a2d02ca1a6c344805c82cb00044e0823f017e060c46f414f927a2a7451c8a910002270411f80bf11be09fc3f981470be60b7c52a41478b522bcc3c08c34817f28ec05f8224822704bc18d8874817f28ec0e48001138228ec54e81cb0fe624f42d480bf03d607140898283050a053c4bd853105a502fe05f8a2d14761fcc13d812f055902fe54e85a90002270405f81eb04ea09ec141813314e612bc34385f31ace295205fca9d0b5200044e0811314762a743f98283064e09dc539812f017e17cc52a835100b102fe00089c104fa091461b408b8b6a02fc045813c822306240e84001800201ae0e48a3a80032a740008a85022228b449e814711be01f443c824103120e241c78cd900d61a9c550411182ca04440a3800a8223051c46f8001150a12dc49e828104d625ec3f98a550be617fc54e85a90e322b2c3208725022228b40b28a9b1c760c0426a828314e609dc09b82ac82cb2a742c08a90822309042d483df021a1762069c71b01ee0624114400190f2003451c8a911626295449e814711be18d40888a2d00fa16bc25d85f3050203dc00081271bc500060068a3915222c4c52a814711be03dc49e8635022228b403e85af097611f414087f304ee0354147805502ca147c069800082cb0a0c5898a550be609ac4bd85ff0c59051e3f981f90283003423e8165028e0f140a043ab864200320c1c03910f10506006814107f2060a00ac4c3002a364219ec02701a1047e08f80951409047e19e88a9001a2624606811f13dd0cf6682800d131230344f783ab1152047e19e811f13ee17c4027823c875730344f789db096600344c483af04fa0eaa1d7cc0d13de20ec0068989031e12cc19e811f13ee17c4027871e875723fc136883b181a27bc68289db08ce26240c7833d12a6004c2ff89e5075313542fe433d84da254c142800d13110746233833c823f1e7413686030752187c309811f0a5e37f40e288f303b5047e4a989fd03a220ec00689890392143403488ff049e08fc5c58be5023e2bda1d4c26d12a617fc0068989050a180c41d8615032e303423089db13de063c25985fd09aa279420a83a9039223fc1b18a56875314bc2f643a78d5e349a1bdc4af06f50e9611f892483d30e940f481e515f90e9658581e717c50e7e006827087330e640f481e717c10e6658381e515f10d2e22d8457082a31b212dc805069606244d841d983b2062412d4011802237f212dc25b13690e5e47882ce872b328c13b439181960c0a1bdc52b0b3a30b407386cf0d6617441bd438f954a034c55141df88fa051a08ec4831a3d020626d84bf01010466227844918c1045e4188119022e077c08e8ad2822f046408b8abe83fb206c1428822822708fc0fe4037817a338a010cac10042044c08f8ad703ca2b52010c021006d0dae13a822f075504462d88c2e821f04445608e3303d207940878ad4800b1884002815902da1372131c36704c50d76564887e867b0cf46de418d89a6063219ecc8d172d012e23b804a862314b46e842c789aa0aa627b843515dd097626a89de842b2aec04b42058be20cf2050c409014106d6332800705a20d7c484413586ba0b1c48940918122081418881b480ef106412e407380ee01cc10a40cd8a4a0daa045c4d101162ae2044c8f1001a16d404488f1001a0fb41fa80cd026a0ec2044c2a901110e361c684ab096223521c6ca63096e232a1c5c2d7084d08160488204862312ac18842a584fe0a921b4c41506d1004e478801286970a641a54389848204020c1c0cd03050ae615c80939c22138404943878b5e28621bfc523086e149a0c1c18305110db60f9817c82cb11f40b243539a320a8c13a42d9858a094a0eec86306c221320bdc17b05b2077211ec27f0479038607089c701c20d4a1b3ca2914da0d8454a41fd84fa07f2175c27b156a026a129cc611a81069e6f2825305d60b6c0d3435d896a12cc4814045808a00320d7c479035d0d4e12088f485730154293400b8572002a1a8c4c712090d3652482d7144503260648c5c83bb16d4478827502f604d40f780bf03b90d1e3ac859f0f4d0d0670b83a6867f237c25e8a2c866b17c46314143828628ca106c2d704190cc6527846714fd04464958b8315d204445cf40db81b612ec25688ca865f0f7c4f9432b8fa6298c2568a46855f16ac30e422d845a0cac0c788d6850f0a1c47a8287055d0cae416822d113d02e605c81f5156901be187806e82f3030c346817904ed0bfe6b483aa85f312f403e81fe85ef271413f88e085eb21f42dd887e85e721fc579882c83c7078c40442b5817a2ca2159c5a70b4a272a157c27f11090a462d285ab1465070e0e18a3f0962230a143c28104fa227a116c189030e26da0f1c86b031620b20dac4b7142506961a58826832b250c14088e282c708b443f414385ae296a0a0c12b01a9046e31082b302ad03561488276810716a42d68a96801b01a4006401d9a7e116a006c26f023600740068062803b046c00e84d111e209bc135837f195a0ac4157814305de0bcc245835d028205541ca80c3038a20c4041832b0712342404a80d510fd050e2d884d1010a122c0aa80c302c6151a08dc11b06fe) (q (ReplayFast.packedGroup 6 0x10e4078822c80ff01fc4788295062a028e2bd82e880ff182c0338445087209a40518317017a01fa033c06700d20452033c26d1a720394051806703ae2a3422680a68147111435c85551519019e05183c30806019c05183c301ca187c31188f100ae138c290810704ed019e05183c300ce23c402b40679a72028c00683c301ca02b40858a8d03aa155426c80d10892010c033817f019634f2033c26d16fa041c0334117838e0342072c0a3078623c414a40cb8196054c2688512818f034429781cc814734e413680a30832029e6fb80628147028c69c80a7059e10e42268116814f071c05183490032029c054826d0c1607d40728439101a04e4063848a81cb03945be806683eb097c0fa8274822f03945be826d00cf045c033800a848f0bbc2428246842f085c0c481871345085e410818b10b507b61d289aa836b299c3c58a5c835f090412288ec82ef16a40c58acb02ed01de09780768307093c55241778d3607b20a3c7af0379002e43f831d028e09c443f81470aea0004297800b109a18240e488151c1221642f984b905e60a0c72580dd04e9051e135800d05ea21f400581b510fe20742ff81c9102a09040a386f70e4a17641808e3b07aa0d7414184d3162609d42e4885903d620240bb82b70be60a040ff414790fe00340e488150482207417a800b109a06d40a387290c8217641ae8b1310b217cc25c86df05020c6c4044147994a17fc43e800b036a21fc1808e3b0506134c13a81eb1b32060c1af8b99042e20241828858801721fc005800d0bc204762ba8000801720b400581c904fa2052005c82d0392205443f824510fa1eac40e800b035e047442c88630be612b40a3400b905a072440a887f10120c940058858864b09142f984bb028d06d643f859d10f900ce01981b50db235da0d7c87f035e0c762c08872835f21fc0d7858d03a10c6e3a78140855f17c4157430f8be21f52185c24518150b6626281331b76071c08981f101be0b645e586cc85d3019c136800085b7040c031425382060034129418390fa060c6cc887e84a7133c64a810904e1040e478847903823674081840d00a6094c189815d18da1bd2129c3ad05b60ba420682530c0628ea081c479075a0ba40848d9d198607bc51d81031442057216cca81005d04260e482fd075a182c2068c6108f20b64677810903b723c40ed41e3812a078a17ec1c9045b09b40314139802e011c60b8a610271078e11681e285db2b3c0fc422985da0c4c297822901a10b7e1a381c91a19097612e856f0aea21c212ec86d0b0221da0b8c0c302e2115a0a6c25d13d6119c4eb40bb84de29ea01cc27f19a600e2052c0a5029a02ea16ec5f11965074641c828f1016074416e8817001a038c40f42dd84da0ce2159c1c9055b16040e9428f84f20a2e0e481d284f3160408f425d88e211ac07e425b839606b20b6c4af066d02960b680a481c717fc071417d91e205f2088c0f7022108c625c838a808b09ac02241a7899e069a114c5370649088e256891e812f18d404b40af815e0db200ec4170039080e590833083e723c41c941ef992a18840cb41dd91e20e8c11a41d383a607744a68377050a27e40f789e903e6048464988a30e56341436e89d502ce20d20f9c1dd023e253412281ef13d207cc451827f102627d20f9c4d302e609720f7c1dd06ee27e44a68285023e07bc4518cc313aa03fc25d812d0b36046415941ef86ee27e468289d503ba0ddc4fc8631129a047c0f788f90f5627d20f7c94d050a17fc14c8c31002627d44e589df1caa0d843928ab70d9607ac63f8d5a83bb09b403389f883b315d408f41d3801a260a0e8c5bb023d00ce36086cb006506f62d08dd483670b746fe418183020d0a0d2c00d0742093a052c14d0149060e0ee887c82ef2134512880882cb07cc613416380520de20a7c2ad05f9022e0f7808a82070c4c303810308f2279a09ac1ef051e09e208ec749173100ce2048032801f003c1b54119899235b207eca4701fa244c2c081c914810436101836a81fb03f404a8a4881fb03f4137899881fb291c07e895f0f56291207ec26d00ce2922071c27d047e0a1431540b7812a0002020c4810c06038c0208017083217b42a180fc8083038c60686030902317c30f80b7021a366c1a580410a8d043605b803f18ae029c58740b781c612046068603021a0d64172835b078a1004051834b016e112c630410d81c612041ac82dd08ae09b46e3805881c709b4071830f18be18cc301848111e205e422c841900b1038e0e58c5f0c3e1204301830f08922bd42a3811908a2188460680e30bba24cc15d802e81c702b40bb81b3005d027604a810c80cb12341b7405f81c6058a004c00900be07dc0fc405f813a002409984a90012047409a808f02b1001e032805f000d04d60b2826f029d04760a781350952060c3198b2f023a0c720c1c09511dd053e0a781830012025447785b50515060e0a78165812a246c2598930829f053c0fc8008829f0274004826d002504762c081bc81bb157c2b183d119b502760e9832b0392160404e400980120c2c2c083b48013037445685b1095204741c08008823b162c1da40dd846204741aa82850bfe186c1da82450c5616ec06e411d823a019c004411d876a04742c0830a823b22dc08e86050a5e1b5a08ec3b50aea0efa05fc6010c29027e0ec8222810f) (ReplayFast.packedGroup 6 0x16a44ae80090be6211c40c40c5812203144b4857512cd031606280cb01b6072449040db823e032e2ba80cb124a038c2df8a7481970724062c11900db01b4048858112d10246136802680ef15fc00a406d84ae0a642c38115002a009c300851900c70c4c2408062804f0254013405d80ee089a013c105039229e4493805d004e29dc0fc85bb00da024413589ad0fda090c31585db15e6330c1ce409180da009c0fc8a7914ee16ec02e80c50f8a25ac2ff8091147e0e742f9872102821fb2048ca7914ee25ac01381f9124e1eac02289ac80db009c141806d03f20dcc013828904ea08ac31a84cb1a86149c23e81a480db0a0c53c8a770b76249c02e80c5143626b43f68c9b048609d40f580bf147e0e742f9859703fe0dd4100405d94f21d7c536805d05ca03fa02ec0270ebe29b46ef81c900ba14c429981dc80bb1d7c5788a6c809f06645884027821609bc085810100da009c321862110bd009e065802701220494085810100da1e2c06d81210012048c4078009050a017448e818b009e2492091c8e7128a258c11f824b03163452090c12112c9047e53887ab14dd024606d88c70b02232a013c10b020202443c5826f024a009c46589691356047c53140278202040c091810b012209bc080878b004e0dc40fb80cb0252085c00485a5009e028c4d18031104104a6085810101221e2c00481230b4a09bc09285f101962254185888a8123042c137806d824601b40918091024615a409185a5024a17c4013810b0202032c4648967048a0a141f78c0b047a134c10c82f0824b09b408541238216040406d8122804f042c08080db004e048e463826d12ca0464090c54904de06d44d2811f8466048434c84d3184a12045d08160823329ac2ba8a66804f009c08ac581012315bc538406d8ade269a013c10b02021e2c048826f0196009c457898f1432284c0c5804e804f0404085878b019601b415786a1022a2314531802710b50456085806d0b02042c465823304da25a2036c26f101d00c62f8861d0cf218e4337818908ce03dc0a28a0900da0494091814b02d6102c018864f0ce604a2085c09501b604163af8a6c8203005406d858701e7163453540ed835e07b206dc1c9012a036c0768927119a29e410d8241147e17cc2ba80010bc2040450d40ed8082036e06d80ed01fe0642076c0db001a000c00a858d049e249450c88cb12d226ac1d280ed00fa0a14343801f1545036e04a80f301b6324402581c281b703cc07f838d048e036a07fc58d002903ce006801501e603e62c689aa81e7000c079839f002a16341328a3c81e716c40068003012a17cc07980f9050a25a444588e702ee04644b140f98be603e444189251a7604b207cc5f31a761a1a079c92714f2326c57940ed870e2492075c59f1a99032e07680cb01d6025453640ed812a1d7c075c0eb1196032c0758581118d03ae13780cb04fe039640789a48197072404a80cb050209fc493826f11d9032e44188cd04fa09bc44a40bf8436000a05ec5730b120002058c467006501260a381ce802b02c46068003002900ce26a8032802b00340248779002a02f413c81d30a5e2144075404f9c9e1a8418740498092013c450827f017e047c122881313d9013e08f8049017e039402780cb050a1a1c15988f68197032c00440e5816217cc0f780fc809302fc142804f016207440c7804901ca03b468280090e3e072407f40ed81ca02fc0e8818f050a012414f8699184a1a6c08f8e55114e12dc16e828a81cb02fc14c81d1031e0a14024829f0d323094027811f1caa07e40d5811f031e0a6445388fd096e0b24121818280930a6414781f9009102fe08f82b3017d032e68280b0817f047c47282431296013c0e888610d3602c405f827d01621b7c2f981ef1291013e1c181c902e9005600a81d3009e07644a789eb002a074c00689850196039414285f1047a094c45240e5850a17c42ff81d9016223ec13e85ad05421ac44f040cb801207644a7800d130a0a1400a81d30be227ac2ff805d11f6013c11e88a5002607444f0818f029a0ea202ec5f10b5a1a1a00ac0b1002a188464a81d9129e02c43198985050a047c00489d70be62bcc0e488fa802b0034058819703b2261408f81d103b2275c2f98009129e0a1405886030bfe27ac05e818f029a17f426984d513c238b400a88a500ba273205fc0091a0a095205ec11f055a02f4006800301de188c30f80b1165e261c4a888fd01c616e45638362817b003400180ef0c46187c058858103a62cbc2ba80bd130a253c3d588fa817b187c05f86010a5e1ae471340b1812a00344c5811f016209f415989008163000c4aa811f001a262c1228813140502b61628340814f00e400140a3814626042c6899e814702544d08041133616044cf406382f204146cd8457082a1ee45764039845237f2001c003023e16040e981c9038a072c478826d018e0ff2013c5a50be2091401c4003804e000c03480a3045a14bc48c813f069e0e6a001c60b0006150c2f6800311e203e2001c06304da000a033c40d1a1d018e13680630a86009c48c81d70aba019c05885ca80cf150c076402780ce009a03fc0950015019e30582fd00ce076c05c823502c603cc09785ed0a86026a033c8f1057e019c0dc8e0880cf00a400c814f1bf5009e033802d004e006c165824880cf019c03f80ab062e))) (q (ReplayFast.packedGroup 6 0x9a069c365004d032e2728026818b139c01340bd826e009a052c133004d025e2628026812b1054013408d91e20502025c0f700fd00b60168cc3011900b604a80010096047c01685e101fd02562c0804b811212ec072402d811a012c09285b1012a0b941f9802c812b02f400a404b80960236052804d0b7604640048d21001a000c04a81290e3a023404b40a581ca12dc04d408d896e023204ac00d03c5022e204820c80a714ac0f581bc809b013402980e30116040405280db0101014e06980ff00a6000410d809480a7034c065805301be0294121827d053a1a6c350808b0202025410282af018a12bc013857f002a120c6ce40cb81160404052805301be034c121827d05062e6413a802703d6032c00085f1186d032e02980df050a032c05f80948117022c04a40db812a014c06f821b000208fc07d4095812a04740a7809580a6037c06d815101c60c2434d812d01a602547274151809a054427d802682a3013408e805301be0134052827d01b612b42f98210829f072408b414d8aea02da0a5c71f012b061c03f404d83920132009c0950025020e04a8082800302540004147812a0b7a0a2c0950699050e04a8286827f02540a14139812a0a42096c09505ed04a604a8c68824b02540e14123812a099a090c0950329038604a80e0823f025415b411d812a343208cc0950d39045e04a8346822b02543fd410b812a271a082c0951421040604a8a3081f302544cb40f3812a28ca076c0951445039604a88e281c7025447040df812a271206dc09514b1034e04a8a9e819702544be40c5812a2a2205dc095128d02c604a891a815f02544a140a5812a2502050c0950ec9026e04a8a8a812f02544b94091812a25fa046c095111d022604a8a5a80df1b2461286551925019e04a85810001013604a804c80b702540128cad0001014e1358095001a2a7c08e8095047601362f28000808b02544a185bb128100b602d84bf09b60df423e851f1b4e029200fc08d004d006e0e08113005d004e4bf897d1abe256a005c6350996084a000c00b00260002005c00100a629fc04480668003002c00d89bd0fca00340008141064229fc10180bb016200b2000c00b004e006c4de88db003e000403740138026007a00dc04d008a236c265801b152e044c069404d808a013446d401b808a236c0268937008a236c00d80c50105006e00d8027095e12b45148a4f01173484040408384fa099c1084045868e002c00d813b008a01bc00f40459986002c0c3827f149e0c2434d8044800300340818a4f08121f9467f847d14522a5454b800d038215d42dd80010626045c294818d0bcd0206006800304e101be0138a7f02220b6c527401f8016007c00d8053137a29fc00680bb0982348417d401f926e2a5c120808311b60a0401382eb096207ac181801f186a011c1db80c0803f24dc54b82410106236c1408a29003e01f417c8aa3049e0a8c66c809b04ed019e00587e50382071c06f8a9700a629fc00988db0312006c4de800d14521f940818a4f040603dc0d886db014219bc12c82ba80a7006c4de87e500ce103c31a84bf001a014c241822100de0c8c0ce809680df02a40574067803626f4006800b0026236c52780f7097603041a3801b137a019c49b82810c3a19e41be847d024e06040404067803626f431a8cff059a019c1be84db06d2030c037406784121bc200dc01311b6024400d83470026236c033869b0612032a033c01311b609fc022ce4f152d006e00d828512ee0a0c53f801311b60d1c13b8003024e002c02282a5018211e46ce40458006004c46d80f7149e305c033401b80260a6453f88db068e08f406084c104e2217c001401380361f9402282d9002501162628133072236ea00dc00d00360c840228a7f017621ca022c1a308fa020200dc04514fe022c51484b50756002c101801a8143087451d408b898a023c0ad82b115fd01160068045152e15d40468000808b011400684d303bd01160228cff149e009c54a8a2906ce05b435a8a96809b013405081f904a6022c060800905be1c7a045c08b14fd0136439827d126e094c0e38a7f009a186c05087e5031e080c2fe85ff16aa25dc02e81c104910286141828512ee09dc0938b99004e29fc0018873031e0c8452782030141034e3f281c7038200bc2ba87870001032e6618a4e818b359c06040bb926e032c05d88db04ce293c07b8189050213ac10184b301820444062861d004e134c33c8bbb1b21032e14d8a29149e12cc06089370196236c03e828101a5032e02689370182293c25984eb04060a6c06280bb11b503161408d02817713ac0fc404d89d6134c0b9804c805b13ac004826300372a5c51483df098a04cc0a8817319f2134c71a82a9005a006c19e8000816313ac0c980b1004e04cc16082ab1731022627584c30b6a189431b800d01120b9c15e817a816313ac0048a4f022202c446d4091830e21ca045c18f10e501b6268808f009e33fc13a82ed0115019e305821b0206019a031c4c3004f009c00a806301f20034013c02704de018c06d80e480c70314013806d0f16024414c806280db005403680f30392036c00a80bb0b1a249205dc02703de032c1428299012203146068009039203b405d852f0c0209f4071802b0b721a6c2af8ca1154e378206dc041004d032e0488027181a258c4b481c911ce) (q (ReplayFast.packedGroup 6 0x30943618679004e03ac05b80130006001c072827f0be200b4044804b004a026c01582d1027e0c1c03d820718fe0522015c0890006088c00f40278392045c003802d000217c408580e504fe0244142814a804700640038635068a28ec30388f1001a11f4189826b02e2035409a82148033006400dc00b010100660098019016e15d40168089015e04842f980b7009a047404e8db70f020c4200cc0190a5e23cc0788095003607ec03c8080803300b400980010182048c00c81430b02009a00cc023003200aa011c41900460252015c6071a1d006600683130c0e09ac00c8017008608d405c835302e2030c51a809508be032c015803304ea386c0be8a8700c21dbc074403383f61582015ccbd1901009e05782110215009611e8c110549008e63a8025017228d2009c1ef0046004c1cf4025805231dc0db8ab51469008e23c840d0862086c08181ef1476181c422401b956a28d413d4013817e182c084840d000621141d6400b8016004400388f10026072c01781f90066188c30f801b04ee008c1498261035a01542f6809306fd006e009800b039623c4003801103f200cc311861f025e0d5c23e81650571004e00381f9011a09c2008c013004e006c25685f3000e07e416a8147006e1c4c36a8c25009a00d40058011021602ec2ff83010506353405b852f0c0e09d40fd80dc8023002c0098027003612b401a804d028e00dc2f9861d004a00ac2dd8201029a0f5429786070a8e0b444968461023200446ed402b8d4200ac0484037800e07e416a800b004a09f40e5810b038a15d40ee8787016d00d601a8b7911e2002c012803704fa000c0858039029900de0a38027003617cc00984ad006a09dc14180250016001c4788b79006e03846214037821616a43898c25155e029c05b4035806e0b4c01a4037825e23c412d800a806b04bc47880590015009e26788f10016072c04280bf04360b840e2800d01b1002e013800a8067066c0958dfe804f00cc00380268067004c0008007004a16b42f887d9006603e413e8211095a359c0824033800e1f640268361095e000400380250b6e00cc16882d705c6006a019c52b0b5a0cd4397827d021500be30f800700b50096003802f121a02bc0128575000202dc2f08080805f001c0578035005e002c265803312220552019c007006602dc00580a1024e02940978d670f0e02c402c80010116013201ac0070b4e00cc05b8609000601340228035024e0294028836109a60574058877d0a56392c0994035800e08d413d81bf03760372019c0070aea02ba017c08d0015006e044814d0102002c16a80a30996001c058801311e200bc08284af003606cc01a8058805f001c2f08027804a000200dc0c10105004e052800718e9002e0fc8007809a072400085810026001c005801b04e604ac0138b6b1bea0a5c11c82b5197a0724000859f050604bc05288f101e60d845c880b7038e089c3e7402783920004009801b000e09cc052812b024e23c41498cc30c1600bc01380f301160222017c4cb001616d40478df5015a032401b8064804f0724000852b0b3e006c1418013025e029409385bb004e0d840738b91080e02dc0e38396804f0724186401b802604bc00d8057000e002c138401b80260294093800711e207240008275009a045c0f5852b004e00bc00d86ef0da230b411b4027881204da00dc595037a04a2009c00704f6081c2658158800f004c052801b0b6a023c0c98637023601cc003401b8026025c052801b026a067c013401b8026025c05286370c4a09dc0e480010272004c04b80a50506006c1058157122205bc01980b31c3e33ea019c04d06be2e4405b86091c2e0cca00dc0a504f5004e0e48001009a006c09c811f0092004c08a809b01e613541b08c07016e00cc048827b03e2071c02e80d0806703cc1b084d50392000429585f10bfe00cc2f18df904ee1b44141872b127d012600d80130392000402685bb009203b41b0868f0dd6094c37184fd01f9012602685bb0392000426a827b03d6365c1074013824e04bc009804f0392000404d801b001a03b40d38048809f004c04d81270c6e2bfc12981c9000203b4024c14501fa10241bd804c806703cc1b08d350812094c0444013806604bc093801b09aa013400980490e4a1b2c615804f016901260e480010a5613543298e3b127e042c079828304ea00340f581a700920222019c4d5025e049c0e48001006601b436786cb0dce1b64029805700fe0134028810b02ce0222029c0530de101b60198127009e0132019c253025e049c03a81c9000203140c98637051a01b40198077011100ce25580df0065031626a810518561b3c36886e70e5601340798129019e1e043174057834e000a027c3610cf6381412980fc804f02540628026800f1344047804f014a0b0409a819f000e015c06980b2818b031406581a8816b094c08240b3814a025c06d401b91e216d4268808f15fe071c43a81c1003604f4056811307da0fd40f980b500ae02cc1178df4816b04ac55a80b50581044e0068ade805f023c26885b50226071c0e0802f0262020209bc5810111014e029804c826701e4000412d818623cc1ca41298b7603ca092c15f00ee027a08fc4ab095e03b200ac32d0029046619d801482030ca400a40fb863e0052071c3e10029037e2318014804f128401340db8946) (ReplayFast.packedGroup 5 0x1b0022000c003800504ba000400140058016001400b80110036004c004810e800b002c001801111e209d40138029000a003400c810f007e0052002c2750052002c013801100060074112821f003e003c00280208037002c01340138016008a004c01b0016000c01280130012009c00e401b8036002c286401d803a008401e8c591aa100a6005831900510056007801480470094683401b801a00640fc800d004600b400c801b001623c412881c70056041c09780cc8027009400940098012333a016c009122d0006020800080570024488400580120012014c00906d5009e0048178804b002435740238012387a00fcc5f000100762448000803718040004019801206aa00bc009074d005600081b70c06010400e80070a720682009c0091a890046004800b01dd003e2408000801b3034000400b84da0002004c26f0001000e006800f0002002c0348003001a341400480ef11e207a40098001181a180c00a80fb02022c040088afa802700040058069001a000c0778c0d0c0600240f48d0511e207940f380fb02022c3458480118c261e8c2a282c5008e064c2a182c302d1002e0008c0d00d2000c00680ef0016003e00c824e801706ac71980ff013d002600088f10c0634fc004824d00b20004606800d00060bfc0fc80a901ae003c0008c0d03f201a4001800d001500260008c0d002600243018069000600340bc80ef083203d405e812f0356004405583cf056a0c540078459021e38cc1cc8461010e027c0fe80e3058d00460008603005234fc478801703420c5c29780c700220066006800302190046000800d181a000c0bc841901ea04bc0d58069001703bc0928e32800f0004240803a8003004c000826b000d0006003800d001602dc008823b0001002e2ba800a80231604005c0070112002c00d80e5024201fc07b80110136017c08881c70392000451d8095022a087402680bd03c209dc07982a700c63152008c08900360394003800b00fe03dc09080250122003430d8023039201ac01580f3000208c400f86bf00de134c23e831300e2179c096400b811217cc0168009028e026c3898019004a024400584d5081201ba005c019001607dc01680090112026c0a3801101ca0dc40e48027000100b600580238992008c003401f9476007c006402b8812007a005c0f3009a022400581850001002e003800d0056002c072402b839203cc057807d027602240e58099070a01fa003c007003100460178010804f00c403f402584d6001e00381c900cd001e0e48117009a00042f88007005a0394085827f0e321c4c31c861d0dce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22971 : (runProg 6 (evenMask 217) (s22971,get4 s22971 0) p22971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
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
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h90 h93 h94 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s22971 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4744 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1102 u18 18),(R (R Z5702 u117 117) u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z2080 u120 120),Z7723,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z3046 121)⟩,⟨⟨Z269,Z4925,Z269,Z269⟩,⟨(R u62 Z1520 62),(R Z5843 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u107 Z2276 107),Z3503⟩,⟨⟨(R Z515 u43 43),Z5256,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1764,Z6814,Z1764,Z1764⟩,Z2482,Z3854⟩,⟨⟨Z758,Z5588,Z758,Z758⟩,⟨Z1949,(R Z7069 u74 74),Z1949,Z1949⟩,(R u52 (R u20 Z2679 20) 52),Z4451⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4830 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1143 7),(R Z5735 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2151,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z317 7),Z4995,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6041,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R Z2344 u125 125),Z3619⟩,⟨⟨Z564,Z5287,Z564,Z564⟩,⟨Z1822,Z6864,Z1822,Z1822⟩,Z2503,Z3880⟩,⟨⟨Z799,Z5615,Z799,Z799⟩,⟨Z1972,Z7194,Z1972,Z1972⟩,(R u62 Z2780 62),Z4506⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4851 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1195 20),Z5768,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u107 Z2222 107),Z3335⟩,⟨⟨Z334,(R Z5018 u120 120),Z334,Z334⟩,⟨(R u65 Z1692 65),(R Z6735 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2380 126),Z3708⟩,⟨⟨Z657,(R Z5308 u117 117),Z657,Z657⟩,⟨(R u52 Z1838 52),(R Z6894 u74 74),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u82 Z2593 82),(R Z4018 u76 76)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5645,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u71 Z2007 71),Z7275,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z2839 63),(R Z4638 u120 120)⟩⟩,⟨⟨⟨Z180,(R (R Z4880 u76 76) u120 120),Z180,Z180⟩,⟨(R u92 Z1374 92),(R Z5819 u117 117),(R u92 Z1374 92),(R u92 Z1374 92)⟩,Z2242,Z3415⟩,⟨⟨(R u71 Z367 71),(R Z5052 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1746,Z6761,Z1746,Z1746⟩,(R u107 Z2432 107),Z3775⟩,⟨⟨(R u7 Z713 7),Z5467,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,Z6991,Z1879,Z1879⟩,(R Z2662 u116 116),Z4235⟩,⟨⟨Z969,Z5682,Z969,Z969⟩,⟨Z2047,Z7579,Z2047,Z2047⟩,(R u57 Z2945 57),(R Z4683 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4749 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z1109 82),Z5710,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u57 Z2089 57),Z7798,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z289,Z4956,Z289,Z289⟩,⟨(R u63 Z1572 63),(R Z5848 u117 117),(R u63 Z1572 63),(R u63 Z1572 63)⟩,Z2285,Z3528⟩,⟨⟨(R u107 Z535 107),Z5262,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1789 u43 43),Z6831,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2488,Z3861⟩,⟨⟨Z771,(R Z5595 u120 120),Z771,Z771⟩,⟨Z1954,(R Z7079 u74 74),Z1954,Z1954⟩,(R u52 Z2683 52),Z4462⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4834 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1149 7),Z5741,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2162,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z321 71),(R Z4999 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1640,Z6509,Z1640,Z1640⟩,Z2348,Z3647⟩,⟨⟨(R Z625 u29 29),Z5292,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u52 Z1826 52),Z6870,(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2507,Z3884⟩,⟨⟨(R Z806 u76 76),(R Z5628 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1976,Z7220,Z1976,Z1976⟩,(R u62 Z2787 62),Z4546⟩⟩,⟨⟨⟨Z88,(R (R Z4855 u76 76) u117 117),Z88,Z88⟩,⟨Z1210,Z5772,Z1210,Z1210⟩,(R u107 Z2226 107),Z3353⟩,⟨⟨(R u7 Z339 7),Z5031,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1700 65),(R Z6742 u74 74),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2388 126),Z3733⟩,⟨⟨Z677,Z5444,Z677,Z677⟩,⟨Z1851,(R Z6898 u74 74),Z1851,Z1851⟩,Z2613,(R Z4031 u76 76)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5653,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u71 Z2016 71),Z7300,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4655⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4886 u76 76) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1393 u89 89),(R Z5824 u117 117),(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2256,Z3427⟩,⟨⟨Z386,Z5215,Z386,Z386⟩,⟨Z1752,Z6782,Z1752,Z1752⟩,(R Z2451 u127 127),Z3803⟩,⟨⟨(R u7 Z722 7),(R Z5485 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1919,Z7017,Z1919,Z1919⟩,(R u52 Z2667 52),Z4322⟩,⟨⟨(R u52 (R u20 Z989 20) 52),Z5687,(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z2055,Z7608,Z2055,Z2055⟩,(R u121 Z2956 121),(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4780 u76 76) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1118,Z5715,Z1118,Z1118⟩,⟨(R u121 Z2117 121),Z7812,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u92 Z3107 92)⟩,⟨⟨Z294,Z4979,Z294,Z294⟩,⟨(R u93 Z1582 93),Z5855,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2318 u61 61),Z3547⟩,⟨⟨Z548,Z5269,Z548,Z548⟩,⟨Z1794,Z6851,Z1794,Z1794⟩,Z2493,Z3868⟩,⟨⟨Z779,Z5601,Z779,Z779⟩,⟨Z1961,(R Z7145 u74 74),Z1961,Z1961⟩,Z2735,Z4486⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4839 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1165 71),(R Z5748 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2186 u74 74) u122 122),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z326 71),Z5005,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 Z1651 92),Z6716,(R u92 Z1651 92),(R u92 Z1651 92)⟩,(R u62 Z2358 62),Z3674⟩,⟨⟨Z632,Z5296,Z632,Z632⟩,⟨(R u52 Z1830 52),(R Z6884 u74 74),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z2541 121),Z3899⟩,⟨⟨(R Z810 u76 76),Z5633,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1986 7),Z7244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2815 126),Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5779 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u107 Z2233 107),Z3373⟩,⟨⟨(R u7 Z343 7),Z5037,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1712,(R Z6747 u74 74),Z1712,Z1712⟩,(R u126 Z2394 126),Z3739⟩,⟨⟨Z687,(R Z5450 u117 117),Z687,Z687⟩,⟨Z1859,Z6912,Z1859,Z1859⟩,Z2632,Z4062⟩,⟨⟨(R u20 Z926 20),Z5661,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2022 71),Z7416,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u52 Z2884 52),Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4891 u76 76) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z5829 u120 120),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,Z2260,Z3437⟩,⟨⟨(R u65 Z424 65),Z5241,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1756,Z6788,Z1756,Z1756⟩,Z2463,Z3809⟩,⟨⟨(R u71 Z740 71),(R Z5490 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1924,(R Z7038 u74 74),Z1924,Z1924⟩,(R u52 Z2671 52),Z4350⟩,⟨⟨(R u93 Z1054 93),Z5691,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2061,Z7627,Z2061,Z2061⟩,(R u62 (R u57 Z2970 57) 62),Z4703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4805 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z5729 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7845,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u62 Z3192 62)⟩,⟨⟨Z298,Z4985,Z298,Z298⟩,⟨Z1606,(R (R Z5863 u117 117) u120 120),Z1606,Z1606⟩,Z2332,Z3614⟩,⟨⟨Z555,(R Z5274 u120 120),Z555,Z555⟩,⟨Z1818,Z6858,Z1818,Z1818⟩,Z2499,Z3876⟩,⟨⟨Z787,Z5610,Z787,Z787⟩,⟨Z1966,(R Z7155 u74 74),Z1966,Z1966⟩,(R Z2744 u61 61),Z4495⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4845 u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1172 71),Z5763,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2217 107),Z3319⟩,⟨⟨(R u71 Z330 71),Z5014,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1663 1),Z6724,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2365 62),Z3690⟩,⟨⟨Z647,(R Z5303 u117 117),Z647,Z647⟩,⟨(R u52 Z1834 52),(R Z6889 u74 74),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R Z2556 u117 117),(R Z3998 u76 76)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5639 u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u7 Z1993 7),Z7268,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2825,Z4622⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4866 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1352,(R Z5784 u117 117),Z1352,Z1352⟩,(R u107 Z2238 107),Z3386⟩,⟨⟨(R u71 Z363 71),(R Z5044 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1739,Z6756,Z1739,Z1739⟩,(R Z2423 u43 43),Z3759⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5457,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1868 u116 116),Z6941,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2658,Z4103⟩,⟨⟨(R Z964 u84 84),(R Z5668 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2036,Z7456,Z2036,Z2036⟩,(R Z2902 u64 64),(R Z4678 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4896 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5835 u120 120),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u107 Z2270 107),Z3458⟩,⟨⟨Z462,Z5252,Z462,Z462⟩,⟨Z1760,Z6809,Z1760,Z1760⟩,(R Z2477 u64 64),Z3829⟩,⟨⟨(R u71 Z748 71),(R Z5500 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,(R Z7048 u74 74),Z1937,Z1937⟩,(R u52 (R u20 Z2675 20) 52),Z4424⟩,⟨⟨Z1078,Z5696,Z1078,Z1078⟩,⟨Z2074,Z7708,Z2074,Z2074⟩,(R u57 Z3020 57),(R Z4722 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4745 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1103 82),(R Z5703 u117 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2081 u120 120),Z7727,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z270,Z4929,Z270,Z270⟩,⟨Z1553,(R Z5844 u120 120),Z1553,Z1553⟩,Z2279,Z3505⟩,⟨⟨(R Z517 u43 43),Z5258,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1771,Z6822,Z1771,Z1771⟩,Z2485,Z3858⟩,⟨⟨Z762,Z5592,Z762,Z762⟩,⟨Z1951,(R Z7071 u74 74),Z1951,Z1951⟩,(R u52 Z2680 52),(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4831 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),Z5736,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2157,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z318 71),Z4996,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u92 Z1637 92),Z6057,(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R Z2345 u125 125),Z3620⟩,⟨⟨(R Z569 u28 28),(R Z5288 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1823,Z6865,Z1823,Z1823⟩,Z2504,Z3881⟩,⟨⟨Z800,Z5625,Z800,Z800⟩,⟨Z1973,Z7198,Z1973,Z1973⟩,(R u62 Z2781 62),Z4530⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4852 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1197,Z5769,Z1197,Z1197⟩,(R u107 Z2223 107),Z3337⟩,⟨⟨(R u7 Z335 7),Z5019,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1694 65),(R Z6737 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2382 126),Z3710⟩,⟨⟨Z663,(R Z5310 u120 120),Z663,Z663⟩,⟨Z1845,(R Z6895 u74 74),Z1845,Z1845⟩,(R u82 Z2596 82),(R Z4022 u76 76)⟩,⟨⟨(R u82 Z897 82),(R (R Z5647 u117 117) u120 120),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u71 Z2010 71),Z7278,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z2840 63),Z4642⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4881 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u92 Z1375 92),(R Z5820 u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,Z2253,Z3422⟩,⟨⟨(R u71 Z368 71),(R Z5054 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1749,Z6764,Z1749,Z1749⟩,(R u107 Z2434 107),Z3778⟩,⟨⟨(R u7 Z714 7),Z5481,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1894,Z7004,Z1894,Z1894⟩,(R Z2663 u116 116),Z4246⟩,⟨⟨(R u20 Z976 20),(R Z5683 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2048,Z7581,Z2048,Z2048⟩,(R u57 Z2947 57),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4772 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1112,Z5711,Z1112,Z1112⟩,⟨(R u57 Z2093 57),Z7799,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z291,Z4958,Z291,Z291⟩,⟨(R Z1574 u29 29),(R Z5850 u120 120),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2294 u76 76),Z3531⟩,⟨⟨(R u107 Z538 107),(R Z5264 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1790 u43 43),Z6832,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2489,Z3863⟩,⟨⟨Z774,Z5596,Z774,Z774⟩,⟨Z1956,(R Z7096 u74 74),Z1956,Z1956⟩,(R u52 (R u20 Z2684 20) 52),Z4463⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4835 u76 76) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1158 71),(R Z5744 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2173,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z322 71),Z5000,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1642,Z6521,Z1642,Z1642⟩,(R u62 Z2351 62),Z3651⟩,⟨⟨(R u93 Z628 93),Z5293,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1827,Z6874,Z1827,Z1827⟩,(R u57 Z2512 57),Z3885⟩,⟨⟨(R Z807 u76 76),(R Z5629 u120 120),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1977,Z7222,Z1977,Z1977⟩,(R u62 Z2789 62),Z4558⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4856 u76 76) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1222,(R Z5775 u117 117),Z1222,Z1222⟩,(R u107 Z2228 107),Z3355⟩,⟨⟨(R u7 Z340 7),(R Z5033 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1701 65),(R Z6743 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2390 126),Z3735⟩,⟨⟨Z678,Z5447,Z678,Z678⟩,⟨Z1853,(R Z6900 u74 74),Z1853,Z1853⟩,(R u52 Z2619 52),(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5657,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u71 Z2018 71),Z7370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4887 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5825 u120 120),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,Z2257,Z3428⟩,⟨⟨Z387,Z5235,Z387,Z387⟩,⟨Z1753,Z6784,Z1753,Z1753⟩,Z2454,Z3805⟩,⟨⟨(R u7 Z723 7),Z5486,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1920 u117 117),Z7023,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u52 Z2668 52),Z4330⟩,⟨⟨Z1023,Z5688,Z1023,Z1023⟩,⟨Z2056,Z7613,Z2056,Z2056⟩,(R u121 Z2961 121),(R Z4699 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4781 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1121 82),Z5725,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2119 121),Z7823,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u92 Z3116 92)⟩,⟨⟨Z295,Z4981,Z295,Z295⟩,⟨(R u93 Z1590 93),(R (R Z5857 u117 117) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2319 u61 61),Z3606⟩,⟨⟨Z550,Z5270,Z550,Z550⟩,⟨(R u107 Z1799 107),Z6852,(R u107 Z1799 107),(R u107 Z1799 107)⟩,Z2495,Z3873⟩,⟨⟨Z780,Z5602,Z780,Z780⟩,⟨Z1962,(R Z7147 u74 74),Z1962,Z1962⟩,(R Z2740 u61 61),Z4487⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4842 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1167 71),(R Z5750 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2187 u74 74) u122 122),(R u126 Z3303 126)⟩,⟨⟨(R u71 Z327 71),(R Z5009 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1652,Z6718,Z1652,Z1652⟩,(R u62 Z2360 62),Z3675⟩,⟨⟨(R u93 Z635 93),(R Z5299 u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1831,(R Z6885 u74 74),Z1831,Z1831⟩,(R u121 Z2542 121),Z3915⟩,⟨⟨(R u1 Z823 1),(R Z5634 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),Z7260,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2816 126),Z4571⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5780 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u107 Z2235 107),Z3375⟩,⟨⟨(R u7 Z344 7),(R Z5038 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1723,Z6749,Z1723,Z1723⟩,Z2401,Z3756⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z5451 u120 120),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1865 u116 116),Z6913,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2652,Z4082⟩,⟨⟨Z943,Z5665,Z943,Z943⟩,⟨(R u71 Z2023 71),Z7418,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u52 Z2885 52),Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4892 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1487 93),Z5830,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2261,Z3441⟩,⟨⟨(R u65 Z431 65),(R Z5244 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,Z6789,Z1757,Z1757⟩,Z2469,Z3823⟩,⟨⟨(R u71 Z742 71),Z5492,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,(R Z7040 u74 74),Z1925,Z1925⟩,(R u52 Z2672 52),(R Z4358 u120 120)⟩,⟨⟨(R u93 Z1060 93),Z5693,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2067,Z7674,Z2067,Z2067⟩,(R u62 (R u57 Z2971 57) 62),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4806 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),Z5730,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2126 121),(R u62 Z3193 62)⟩,⟨⟨(R u7 Z304 7),Z4986,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1614,(R Z5864 u117 117),Z1614,Z1614⟩,Z2334,Z3615⟩,⟨⟨Z557,Z5275,Z557,Z557⟩,⟨Z1819,Z6859,Z1819,Z1819⟩,Z2500,Z3877⟩,⟨⟨Z788,Z5611,Z788,Z788⟩,⟨Z1968,(R Z7158 u74 74),Z1968,Z1968⟩,Z2772,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4846 u76 76) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1174 71),(R Z5764 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2219 107),Z3322⟩,⟨⟨(R u71 Z331 71),Z5015,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1672 1),Z6727,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2367 62),Z3691⟩,⟨⟨Z652,(R Z5304 u120 120),Z652,Z652⟩,⟨(R u52 Z1835 52),(R Z6890 u74 74),(R u52 Z1835 52),(R u52 Z1835 52)⟩,Z2560,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5640 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z7269,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2827 63),Z4626⟩⟩,⟨⟨⟨Z141,(R Z4876 u76 76),Z141,Z141⟩,⟨Z1358,(R Z5786 u120 120),Z1358,Z1358⟩,(R u107 Z2239 107),Z3388⟩,⟨⟨(R u71 Z364 71),Z5045,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1740,Z6757,Z1740,Z1740⟩,(R u107 Z2428 107),Z3760⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z5462,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1869 u116 116),Z6942,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2659,(R Z4110 u120 120)⟩,⟨⟨(R Z966 u84 84),(R Z5669 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2041,Z7463,Z2041,Z2041⟩,(R u57 Z2933 57),(R Z4680 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4898 u76 76) u117 117) u120 120),Z247,Z247⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5839 u117 117),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u107 Z2271 107),Z3470⟩,⟨⟨(R Z465 u26 26),Z5253,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1761,Z6810,Z1761,Z1761⟩,(R Z2478 u64 64),Z3830⟩,⟨⟨(R u71 Z749 71),Z5501,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1945,(R Z7049 u74 74),Z1945,Z1945⟩,(R u52 (R u20 Z2676 20) 52),Z4438⟩,⟨⟨Z1079,(R Z5698 u117 117),Z1079,Z1079⟩,⟨(R Z2077 u120 120),Z7713,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u57 Z3022 57),(R Z4724 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4746 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R Z5705 u120 120),Z1105,Z1105⟩,⟨(R Z2082 u120 120),Z7729,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u121 Z3048 121)⟩,⟨⟨Z287,Z4935,Z287,Z287⟩,⟨(R u63 Z1560 63),Z5845,(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2280,Z3519⟩,⟨⟨(R Z518 u43 43),Z5260,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1787 u43 43),Z6825,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2486,Z3859⟩,⟨⟨Z765,Z5593,Z765,Z765⟩,⟨Z1952,(R Z7075 u74 74),Z1952,Z1952⟩,(R u52 (R u20 Z2681 20) 52),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4832 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1146 7),(R Z5739 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2159,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z319 71),Z4997,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1638 92),Z6305,(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R Z2346 u125 125),Z3642⟩,⟨⟨(R Z572 u28 28),(R Z5289 u120 120),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u52 Z1824 52),Z6866,(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2505,Z3882⟩,⟨⟨Z804,Z5626,Z804,Z804⟩,⟨Z1974,Z7199,Z1974,Z1974⟩,(R u62 Z2783 62),Z4534⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4853 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1200 20),(R Z5770 u117 117),(R u20 Z1200 20),(R u20 Z1200 20)⟩,(R u107 Z2224 107),Z3341⟩,⟨⟨(R u7 Z336 7),Z5029,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1695 65),(R Z6740 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2384 126),Z3712⟩,⟨⟨Z675,Z5435,Z675,Z675⟩,⟨Z1848,(R Z6896 u74 74),Z1848,Z1848⟩,(R u82 Z2605 82),(R Z4026 u76 76)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5648 u117 117),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u71 Z2012 71),Z7283,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z2842 63),Z4644⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4883 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u92 Z1376 92),Z5821,(R u92 Z1376 92),(R u92 Z1376 92)⟩,Z2254,Z3424⟩,⟨⟨(R u71 Z369 71),Z5210,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1750,Z6772,Z1750,Z1750⟩,(R u107 Z2438 107),Z3782⟩,⟨⟨(R u7 Z716 7),Z5482,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1899,Z7009,Z1899,Z1899⟩,(R Z2664 u116 116),Z4248⟩,⟨⟨(R u52 (R u20 Z977 20) 52),(R Z5684 u120 120),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z2052,Z7584,Z2052,Z2052⟩,(R (R u57 Z2948 57) u61 61),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4776 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1114 82),(R Z5713 u117 117),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7804,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3071⟩,⟨⟨Z292,Z4959,Z292,Z292⟩,⟨(R u93 Z1580 93),(R Z5853 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2295,Z3533⟩,⟨⟨(R Z540 u76 76),(R Z5265 u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1791 u43 43),Z6835,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2490,Z3864⟩,⟨⟨Z776,Z5598,Z776,Z776⟩,⟨Z1957,(R Z7103 u74 74),Z1957,Z1957⟩,(R u52 (R u20 Z2685 20) 52),Z4470⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4836 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1161 71),Z5745,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2183 u122 122),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z324 71),Z5002,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 Z1649 92),(R Z6713 u74 74),(R u92 Z1649 92),(R u92 Z1649 92)⟩,(R u62 Z2354 62),Z3663⟩,⟨⟨Z629,(R Z5294 u117 117),Z629,Z629⟩,⟨(R u52 Z1828 52),Z6875,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z2518 57),Z3886⟩,⟨⟨Z808,Z5630,Z808,Z808⟩,⟨(R u7 Z1981 7),Z7223,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2790 62),Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5776 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u107 Z2230 107),Z3359⟩,⟨⟨(R u7 Z341 7),Z5034,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1703 65),(R Z6744 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2391 126),Z3737⟩,⟨⟨Z680,Z5448,Z680,Z680⟩,⟨Z1855,Z6909,Z1855,Z1855⟩,(R u52 Z2620 52),(R Z4042 u76 76)⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5658,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u71 Z2019 71),Z7379,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2876 u120 120) u127 127),(R Z4662 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4889 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5826,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,Z2258,Z3430⟩,⟨⟨(R u1 Z389 1),Z5239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1754,Z6785,Z1754,Z1754⟩,Z2458,Z3806⟩,⟨⟨(R u71 Z733 71),Z5488,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1921 u117 117),Z7027,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u52 Z2669 52),Z4338⟩,⟨⟨(R Z1044 u29 29),(R Z5689 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2057,Z7614,Z2057,Z2057⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4782 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u94 94),Z5726,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7833,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z296,Z4983,Z296,Z296⟩,⟨(R u93 Z1591 93),(R Z5858 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2320 u61 61),Z3611⟩,⟨⟨Z551,Z5271,Z551,Z551⟩,⟨(R u107 Z1808 107),Z6856,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2497,Z3874⟩,⟨⟨Z782,(R Z5605 u120 120),Z782,Z782⟩,⟨Z1963,(R Z7153 u74 74),Z1963,Z1963⟩,(R Z2741 u61 61),Z4490⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4843 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z5761,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2188 u74 74) u122 122),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z328 71),Z5010,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1656 u94 94),Z6720,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u62 Z2362 62),Z3677⟩,⟨⟨(R u93 Z641 93),(R Z5300 u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u52 Z1832 52),(R Z6886 u74 74),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u121 Z2547 121),(R Z3974 u76 76)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5635 u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1990 7),Z7266,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2818 126),(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4864 u76 76) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5781,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u107 Z2236 107),Z3382⟩,⟨⟨(R u71 Z361 71),(R Z5039 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1726,Z6751,Z1726,Z1726⟩,(R u63 Z2404 63),Z3757⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z5452,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1866,Z6925,Z1866,Z1866⟩,Z2655,Z4098⟩,⟨⟨Z958,Z5666,Z958,Z958⟩,⟨Z2030,Z7420,Z2030,Z2030⟩,Z2888,Z4674⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4894 u76 76) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5832 u117 117) u120 120),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,Z2262,Z3445⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z5245,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨Z1758,Z6790,Z1758,Z1758⟩,Z2472,Z3826⟩,⟨⟨(R u71 Z745 71),(R Z5496 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,(R Z7042 u74 74),Z1928,Z1928⟩,(R u52 (R u20 Z2673 20) 52),Z4362⟩,⟨⟨(R Z1072 u117 117),(R Z5694 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2069,Z7678,Z2069,Z2069⟩,Z3018,(R (R Z4711 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4811 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),Z5732,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2128 121),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u7 Z306 7),(R Z4988 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5866 u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2336,Z3616⟩,⟨⟨Z559,Z5285,Z559,Z559⟩,⟨Z1820,Z6862,Z1820,Z1820⟩,Z2501,Z3878⟩,⟨⟨Z794,(R Z5613 u117 117),Z794,Z794⟩,⟨Z1969,Z7189,Z1969,Z1969⟩,(R u62 Z2774 62),(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4847 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1175 71),(R Z5765 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2220 107),Z3326⟩,⟨⟨(R u71 Z332 71),Z5016,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1674 1),(R Z6731 u74 74),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 Z2368 62),Z3696⟩,⟨⟨Z653,Z5305,Z653,Z653⟩,⟨Z1836,(R Z6892 u74 74),Z1836,Z1836⟩,(R u52 Z2572 52),(R Z4006 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5641,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),Z7273,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2830 63),Z4630⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4877 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u92 Z1372 92),Z5817,(R u92 Z1372 92),(R u92 Z1372 92)⟩,(R u107 Z2240 107),Z3390⟩,⟨⟨(R u71 Z365 71),(R Z5048 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1741,Z6759,Z1741,Z1741⟩,Z2429,Z3762⟩,⟨⟨Z705,Z5465,Z705,Z705⟩,⟨(R Z1870 u116 116),Z6960,(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z2660 u116 116),Z4114⟩,⟨⟨(R Z967 u84 84),Z5670,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2042,Z7469,Z2042,Z2042⟩,(R u57 Z2939 57),(R Z4681 u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z4899 u76 76) u117 117),Z267,Z267⟩,⟨(R u62 Z1515 62),(R Z5840 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u107 Z2273 107),Z3471⟩,⟨⟨Z493,(R Z5254 u117 117),Z493,Z493⟩,⟨Z1762,Z6811,Z1762,Z1762⟩,(R Z2479 u64 64),Z3831⟩,⟨⟨(R u71 Z751 71),(R Z5504 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1946,(R Z7050 u74 74),Z1946,Z1946⟩,(R u52 Z2677 52),Z4442⟩,⟨⟨(R Z1098 u18 18),(R Z5699 u120 120),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2078,Z7714,Z2078,Z2078⟩,(R u63 (R u57 Z3029 57) 63),(R Z4739 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4748 u76 76) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1108 82),Z5709,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2083,Z7777,Z2083,Z2083⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z288,Z4954,Z288,Z288⟩,⟨(R u63 Z1571 63),(R (R Z5847 u117 117) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2282,Z3527⟩,⟨⟨(R Z519 u43 43),Z5261,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1788,Z6830,Z1788,Z1788⟩,Z2487,Z3860⟩,⟨⟨Z770,(R Z5594 u117 117),Z770,Z770⟩,⟨Z1953,(R Z7078 u74 74),Z1953,Z1953⟩,(R u52 (R u20 Z2682 20) 52),Z4461⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4833 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1148 7),(R Z5740 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2161,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z320 71),(R Z4998 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1639 92),Z6497,(R u92 Z1639 92),(R u92 Z1639 92)⟩,(R Z2347 u125 125),Z3645⟩,⟨⟨Z599,Z5290,Z599,Z599⟩,⟨Z1825,Z6869,Z1825,Z1825⟩,Z2506,Z3883⟩,⟨⟨(R Z805 u76 76),Z5627,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1975,Z7219,Z1975,Z1975⟩,(R u62 Z2786 62),Z4535⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4854 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1206,(R Z5771 u120 120),Z1206,Z1206⟩,(R u107 Z2225 107),Z3351⟩,⟨⟨(R u7 Z338 7),Z5030,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1698 65),(R Z6741 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2386 126),Z3713⟩,⟨⟨Z676,Z5441,Z676,Z676⟩,⟨Z1849,(R Z6897 u74 74),Z1849,Z1849⟩,(R (R Z2607 u116 116) u122 122),(R Z4030 u76 76)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5650 u120 120),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u71 Z2013 71),Z7286,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4654⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4884 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1384,Z5823,Z1384,Z1384⟩,Z2255,Z3425⟩,⟨⟨(R u71 Z370 71),Z5214,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1751,Z6780,Z1751,Z1751⟩,(R u107 Z2440 107),Z3801⟩,⟨⟨(R u7 Z719 7),Z5483,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1902,Z7012,Z1902,Z1902⟩,Z2665,Z4318⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z5685,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z2053,Z7605,Z2053,Z2053⟩,(R u121 Z2955 121),(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4778 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1115 82),(R Z5714 u120 120),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2115 121),Z7808,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z293,Z4964,Z293,Z293⟩,⟨(R u93 Z1581 93),(R Z5854 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2316 u61 61),Z3534⟩,⟨⟨Z547,Z5266,Z547,Z547⟩,⟨(R u107 Z1793 107),Z6849,(R u107 Z1793 107),(R u107 Z1793 107)⟩,Z2491,Z3866⟩,⟨⟨Z777,Z5600,Z777,Z777⟩,⟨Z1960,(R Z7124 u74 74),Z1960,Z1960⟩,(R u52 (R u20 Z2686 20) 52),Z4474⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4838 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1163 71),(R (R Z5747 u117 117) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2185 u74 74) u122 122),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z325 71),Z5004,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1650 92),Z6715,(R u92 Z1650 92),(R u92 Z1650 92)⟩,(R u62 Z2356 62),Z3671⟩,⟨⟨(R u93 Z631 93),(R Z5295 u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1829,Z6878,Z1829,Z1829⟩,(R u121 Z2535 121),(R Z3895 u76 76)⟩,⟨⟨(R Z809 u76 76),Z5632,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1984 7),Z7224,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2792 62),Z4566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4861 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5777,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u107 Z2232 107),Z3372⟩,⟨⟨(R u7 Z342 7),Z5036,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1704 65),(R Z6745 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2393 126),Z3738⟩,⟨⟨Z682,Z5449,Z682,Z682⟩,⟨Z1857,Z6911,Z1857,Z1857⟩,(R u52 Z2623 52),(R Z4044 u76 76)⟩,⟨⟨(R u20 Z922 20),(R Z5660 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2021 71),Z7412,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z2877 u117 117) u127 127),Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4890 u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5828 u117 117),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,Z2259,Z3434⟩,⟨⟨(R u1 Z398 1),Z5240,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1755,Z6786,Z1755,Z1755⟩,Z2461,Z3808⟩,⟨⟨(R u71 Z739 71),Z5489,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1923 u117 117),Z7030,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u52 (R u20 Z2670 20) 52),Z4342⟩,⟨⟨(R u93 Z1051 93),(R Z5690 u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2058,Z7623,Z2058,Z2058⟩,(R u62 (R u57 Z2966 57) 62),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4801 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R Z5728 u117 117),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7843,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u62 Z3191 62)⟩,⟨⟨Z297,Z4984,Z297,Z297⟩,⟨(R Z1604 u127 127),(R Z5860 u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2325,Z3613⟩,⟨⟨Z553,(R Z5273 u117 117),Z553,Z553⟩,⟨Z1814,Z6857,Z1814,Z1814⟩,Z2498,Z3875⟩,⟨⟨Z783,Z5606,Z783,Z783⟩,⟨Z1965,(R Z7154 u74 74),Z1965,Z1965⟩,(R Z2743 u61 61),Z4494⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4844 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),Z5762,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2216 107),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z329 71),Z5013,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1659,Z6723,Z1659,Z1659⟩,(R u62 Z2364 62),Z3689⟩,⟨⟨(R u93 Z644 93),Z5301,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1833,(R Z6888 u74 74),Z1833,Z1833⟩,(R u121 Z2548 121),(R Z3990 u76 76)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5636,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1992 7),Z7267,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2821 u117 117) u120 120),Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4865 u76 76) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R (R Z5783 u117 117) u120 120),Z1341,Z1341⟩,(R u107 Z2237 107),Z3385⟩,⟨⟨(R u71 Z362 71),Z5040,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1729,Z6753,Z1729,Z1729⟩,(R u63 Z2415 63),Z3758⟩,⟨⟨(R Z702 u94 94),Z5454,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1867 u116 116),Z6939,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2657,Z4102⟩,⟨⟨Z961,Z5667,Z961,Z961⟩,⟨Z2035,Z7439,Z2035,Z2035⟩,(R u52 Z2897 52),Z4675⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4895 u76 76) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5833 u117 117),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u107 Z2269 107),Z3456⟩,⟨⟨Z453,Z5251,Z453,Z453⟩,⟨Z1759,Z6807,Z1759,Z1759⟩,(R Z2475 u64 64),Z3827⟩,⟨⟨(R u71 Z746 71),Z5497,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,(R Z7046 u74 74),Z1931,Z1931⟩,(R u52 Z2674 52),Z4422⟩,⟨⟨Z1076,(R Z5695 u120 120),Z1076,Z1076⟩,⟨Z2071,Z7705,Z2071,Z2071⟩,(R u63 (R u57 Z3019 57) 63),(R Z4714 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4826 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),(R Z5734 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2136,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z315 7),Z4989,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5869 u117 117) u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2342 u125 125),Z3618⟩,⟨⟨Z561,Z5286,Z561,Z561⟩,⟨(R u52 Z1821 52),Z6863,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2502,Z3879⟩,⟨⟨Z798,(R Z5614 u120 120),Z798,Z798⟩,⟨Z1971,Z7191,Z1971,Z1971⟩,(R u62 Z2777 62),Z4505⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4849 u76 76),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u20 Z1193 20),Z5766,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u107 Z2221 107),Z3328⟩,⟨⟨(R u71 Z333 71),(R Z5017 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1689 65),(R Z6733 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2377 126),Z3707⟩,⟨⟨Z654,(R (R Z5307 u117 117) u120 120),Z654,Z654⟩,⟨(R u52 Z1837 52),(R Z6893 u74 74),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R Z2585 u18 18),(R Z4010 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5644 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1997 7),Z7274,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2836 63),Z4631⟩⟩,⟨⟨⟨Z163,(R (R Z4879 u76 76) u117 117),Z163,Z163⟩,⟨(R u92 Z1373 92),Z5818,(R u92 Z1373 92),(R u92 Z1373 92)⟩,(R u107 Z2241 107),Z3412⟩,⟨⟨(R u71 Z366 71),Z5049,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1744,Z6760,Z1744,Z1744⟩,Z2431,Z3763⟩,⟨⟨(R u7 Z710 7),Z5466,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1871,Z6987,Z1871,Z1871⟩,(R Z2661 u116 116),Z4226⟩,⟨⟨(R Z968 u84 84),Z5681,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2044,Z7482,Z2044,Z2044⟩,(R u57 Z2940 57),(R Z4682 u120 120)⟩⟩,⟨⟨⟨Z268,(R (R Z4901 u76 76) u120 120),Z268,Z268⟩,⟨(R u62 Z1516 62),Z5841,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u107 Z2274 107),Z3501⟩,⟨⟨Z514,(R Z5255 u120 120),Z514,Z514⟩,⟨Z1763,Z6813,Z1763,Z1763⟩,(R Z2480 u64 64),Z3837⟩,⟨⟨Z754,(R Z5506 u120 120),Z754,Z754⟩,⟨Z1948,(R Z7061 u74 74),Z1948,Z1948⟩,(R u52 Z2678 52),Z4450⟩,⟨⟨Z1100,Z5700,Z1100,Z1100⟩,⟨(R Z2079 u120 120),Z7719,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4743 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22971 ok22971)
