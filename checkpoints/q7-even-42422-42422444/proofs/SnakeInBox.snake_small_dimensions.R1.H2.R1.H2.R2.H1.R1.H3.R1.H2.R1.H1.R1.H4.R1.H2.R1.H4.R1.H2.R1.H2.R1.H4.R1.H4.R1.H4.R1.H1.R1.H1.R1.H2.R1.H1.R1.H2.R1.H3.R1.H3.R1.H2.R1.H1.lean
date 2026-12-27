import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s29648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857684640038923) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 1117021358502264872) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 7305658325498614562824) (lf 118760746287240) (lf 118760746287240)) (node (lf 1076488969238724782) (lf 882809992917844030) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 109960827576452) (lf 109955994943512) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 8486403093894271664182) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 8191102043237306908684) (lf 14698569923) (lf 14698569923)) (lf 210014640521278)) (node (node (lf 11879456905) (lf 1026906483658653724) (lf 11879456905) (lf 11879456905)) (node (lf 12819194011) (lf 9150539933640156676168) (lf 12819194011) (lf 12819194011)) (node (lf 990912328639266970) (lf 6125012669280108625942) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359031)) (node (node (lf 18143888187405) (lf 864785690750451752) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 15704342614) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 891800692518862880) (lf 131407143297191) (lf 131407143297191)) (lf 3244399))) (node (node (node (lf 1204359) (lf 1035937874518523976) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 8486367059599694495788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058123378647646346) (lf 891813890416492552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 811091) (lf 1071965575314260038) (lf 811091) (lf 811091))) (node (node (lf 112709673787525) (lf 1053942375476805656) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 8412697182392592056374) (lf 16040452263) (lf 16040452263)) (node (lf 990910679573217476) (lf 999900281742016524) (lf 990910679573217476) (lf 990910679573217476)) (lf 3178765)) (node (node (lf 10182728842672787832836) (lf 7379517370382741323804) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819292335) (lf 9150639012831959007304) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 792716004769005590) (lf 1826911) (lf 1826911)) (lf 3260743)) (node (node (lf 121506572181645) (lf 1026920777309929512) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412634141899923931268) (lf 128658296356966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500509225) (lf 8191147093527231856678) (lf 66527500509225) (lf 66527500509225)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 1053958868151468043) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 8043735273822407524396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990904631520952460) (lf 8191246156226359771144) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974951) (lf 891817186803892286) (lf 974951) (lf 974951))) (node (node (lf 385055) (lf 981896874993221656) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 8043699256020504772672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603545) (lf 7969669061156398088212) (lf 48934106603545) (lf 48934106603545)) (lf 3326231)) (node (node (lf 100615985488019) (lf 7822320292945868685340) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288670369) (lf 125358016593996) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772459235) (lf 8191264178321450680342) (lf 15772459235) (lf 15772459235)) (lf 3473749)) (node (node (lf 6375858207) (lf 1035937872303685672) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 5903624711100845686792) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1071986469458493610) (lf 7969885243834116915238) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 85770966892568))) (node (node (node (lf 1237127) (lf 15704580202) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 136350985551916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714443) (lf 7231799293808627335180) (lf 16040714443) (lf 16040714443)) (node (lf 141303956054201) (lf 8191327255104513048646) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7600842271574581133446) (lf 1026940568519524376) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 9150566950839874437184) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909905995) (lf 972878684514615316) (lf 52232909905995) (lf 52232909905995)) (lf 3162407)) (node (node (lf 10330573015638421438472) (lf 981870486714236956) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235326147) (lf 8634058127770183745620) (lf 15235326147) (lf 15235326147)) (node (lf 15369789637) (lf 6494001599448057430048) (lf 15369789637) (lf 15369789637)) (lf 3514795)) (node (node (lf 87045020344130017658339344) (lf 126450683002920) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57730333745221) (lf 675614716265152520) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941677) (lf 855785096081817648) (lf 1941677) (lf 1941677)) (lf 94560953106443)))) (node (node (node (node (lf 548869) (lf 1026915279751708683) (lf 548869) (lf 548869)) (node (lf 1876131) (lf 8043600165833586163756) (lf 1876131) (lf 1876131)) (node (lf 99739700883462732043010058) (lf 747672311913824264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140753462198448) (lf 972881985465417790) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 352267) (lf 864785690750451736) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 8486421108292781178934) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400632900) (lf 7453250294686092181516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195139)) (node (node (lf 1543675923) (lf 6715389547731715719196) (lf 1543675923) (lf 1543675923)) (node (lf 1392794) (lf 1053952271081717832) (lf 1392794) (lf 1392794)) (node (lf 6241869901) (lf 7010483406417541988374) (lf 6241869901) (lf 6241869901)) (lf 3375425)) (node (node (lf 85837127663781805736280076) (lf 981879282806915112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747322053) (lf 1053968763756265558) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071983720075411622) (lf 7969903254934091546656) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3482023))) (node (node (node (lf 1335435) (lf 981896874993221643) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 900814489246040108) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 101164197412872) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 111063023288394) (lf 2023651) (lf 2023651))) (node (node (lf 95118293049477) (lf 981890277923356696) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622121) (lf 126456051843126) (lf 35737416622121) (lf 35737416622121)) (node (lf 990910679573102740) (lf 891789697402585100) (lf 990910679573102740) (lf 990910679573102740)) (lf 3326221)) (node (node (lf 14295408787) (lf 8412535038512355262492) (lf 14295408787) (lf 14295408787)) (node (lf 35738356260913) (lf 8486457149184428113996) (lf 35738356260913) (lf 35738356260913)) (node (lf 14967062734) (lf 101165136936982) (lf 14967062734) (lf 14967062734)) (lf 3342667)) (node (node (lf 990878240020267148) (lf 918839882200645672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 9150621013826612281444) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535475786) (lf 909828290939273254) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 126452897726550) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 8634031084182186917932) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062970472097415308) (lf 972852292208951304) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986667575) (lf 891820483728162884) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 1053954470104891416) (lf 1302673) (lf 1302673)) (node (lf 1507476) (lf 8633995066380284166208) (lf 1507476) (lf 1507476)) (node (lf 66526426865737) (lf 6493974571253223391252) (lf 66526426865737) (lf 66526426865737)) (lf 3162395)) (node (node (lf 100066162565254) (lf 8486403079600620503068) (lf 100066162565254) (lf 100066162565254)) (node (lf 869299194036617376) (lf 8486529206778466173004) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15504007363) (lf 999881587628425238) (lf 15504007363) (lf 15504007363)) (lf 3424599)) (node (node (lf 14966595743) (lf 13690830888) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964805) (lf 7010429355525432049672) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 8191327237512327004198) (lf 7315742821) (lf 7315742821)) (lf 119852807421963))) (node (node (node (lf 22541666164741) (lf 16643981323) (lf 22541666164741) (lf 22541666164741)) (node (lf 97318390292621) (lf 8634112148975479734316) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978770998051014) (lf 6272586616372495335436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140754200232120) (lf 1071965570348154950) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 3288473613) (lf 15435874328) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322663) (lf 136352327729216) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955624935450) (lf 7453367392674450538516) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3522857)) (node (node (lf 10671595675) (lf 8412697168098940895260) (lf 10671595675) (lf 10671595675)) (node (lf 14161633475) (lf 128657088397396) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 7969786161343779700768) (lf 61029942616135) (lf 61029942616135)) (lf 3457381)) (node (node (lf 864779649745649808) (lf 1026940568519524392) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852041) (lf 6125039683181291503624) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 7231979457584931782704) (lf 1957999) (lf 1957999)) (lf 112155286634507)))) (node (node (node (node (lf 286739) (lf 1026920777309929483) (lf 286739) (lf 286739)) (node (lf 1876101) (lf 9150404810258172526636) (lf 1876101) (lf 1876101)) (node (lf 120410282221763) (lf 828759097586614280) (lf 120410282221763) (lf 120410282221763)) (node (lf 17181802672) (lf 891820490707484740) (lf 17181802672) (lf 17181802672))) (node (node (lf 1400971) (lf 981879282806915096) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 8412670160794827784246) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237843) (lf 7010555458514021908492) (lf 121510599237843) (lf 121510599237843)) (lf 3514795)) (node (node (lf 10403094675) (lf 774704903586414620) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 126457259802696) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 828753600967917590) (lf 6241755165) (lf 6241755165)) (lf 3506497)) (node (node (lf 88521223397517) (lf 1053936877918584872) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111478853765) (lf 128657491050586) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 8191327234213792120864) (lf 57731273498697) (lf 57731273498697)) (lf 3375481))) (node (node (node (lf 1597603) (lf 1026932871938015243) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 8633977040986658373676) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162573) (lf 855758702970912776) (lf 59928820162573) (lf 59928820162573)) (node (lf 991349) (lf 130854232637520) (lf 991349) (lf 991349))) (node (node (lf 6346382602072256233604) (lf 1053947873035026456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 9150639002936354357302) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470535) (lf 8191327223218675843084) (lf 52232641470535) (lf 52232641470535)) (lf 3260687)) (node (node (lf 14295408773) (lf 7822284264148849655836) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702560) (lf 1026932871938097228) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14966964382) (lf 7453367393773962166294) (lf 14966964382) (lf 14966964382)) (lf 3178833)) (node (node (lf 2214846487) (lf 1035933474257109032) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 999917872384557144) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355938164155175485482) (lf 101166210678822) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 1026940568519524363) (lf 13221666949) (lf 13221666949)) (node (lf 15771984035) (lf 119858310889516) (lf 15771984035) (lf 15771984035)) (node (lf 7449747535) (lf 8781623031379431981064) (lf 7449747535) (lf 7449747535)) (node (lf 136356019617974) (lf 972885277557784644) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1433739) (lf 1026937269984591896) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 116561118134336) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 720657311219318804) (lf 136903762026697) (lf 136903762026697)) (lf 3375389)) (node (node (lf 48929945346069) (lf 8633995046589074866204) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027619828400288) (lf 9150639015030982262860) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8634112179769926238370) (lf 7969714100451206758426) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440987)) (node (node (lf 12819095703) (lf 1117004865827602472) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 8191020976244990836744) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 7305703380186586021930) (lf 7315693613) (lf 7315693613)) (lf 128652189450264))) (node (node (node (lf 79791760533807327459983364) (lf 774704900767711256) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125901) (lf 105565330604086) (lf 130303739125901) (lf 130303739125901)) (node (lf 1513254010118275088) (lf 7969687071156861091852) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1711431637323710524) (lf 118754235842640) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5435957257) (lf 774704900767809564) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974287310998) (lf 112163608428616) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 121510733439131) (lf 7969885233938512265236) (lf 121510733439131) (lf 121510733439131)) (lf 3391789)) (node (node (lf 10671579283) (lf 125354795368476) (lf 10671579283) (lf 10671579283)) (node (lf 55530505183301) (lf 9150611997831264501844) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 891813892027105312) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408231)) (node (node (lf 105563922088080) (lf 15301640232) (lf 105563922088080) (lf 105563922088080)) (node (lf 110514274869385) (lf 7305631303900850290696) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503516619794991923246) (lf 855780693203468336) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 327687)))) (node (node (node (node (lf 1138821) (lf 12885426187) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 864785692227010604) (lf 56628003282983) (lf 56628003282983)) (node (lf 129207314768067) (lf 8191147077034557440008) (lf 129207314768067) (lf 129207314768067)) (node (lf 958515) (lf 107764488405060) (lf 958515) (lf 958515))) (node (node (lf 80999653353768227677749252) (lf 900819985864507416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 12214517814) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 882806691430170636) (lf 121510599237829) (lf 121510599237829)) (lf 3227913)) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 4228309039) (lf 8634103157169387765832) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 8191102048734865047574) (lf 14832804045) (lf 14832804045)) (lf 3227973)) (node (node (lf 121506572230797) (lf 954863182198259752) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311429) (lf 8634112174264247173210) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273269289) (lf 828755801064947750) (lf 57731273269289) (lf 57731273269289)) (lf 3473785))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667527872550) (lf 112161729380396) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 121509793849541) (lf 7969876220142187741192) (lf 121509793849541) (lf 121509793849541)) (node (lf 991351) (lf 130854232637544) (lf 991351) (lf 991351))) (node (node (lf 139275) (lf 1035937872303685656) (lf 139275) (lf 139275)) (node (lf 12953460911) (lf 8412616123096857378880) (lf 12953460911) (lf 12953460911)) (node (lf 103367511405016791359471638) (lf 6124994653782087483412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162391)) (node (node (lf 84022336846697872777953286) (lf 8412580074508629049372) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691389089) (lf 119860458373196) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181492323) (lf 891795194960723990) (lf 7181492323) (lf 7181492323)) (lf 3342673)) (node (node (lf 4228112411) (lf 954873077803057192) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 7453115184498247565320) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411765419) (lf 855775194034716710) (lf 131407411765419) (lf 131407411765419)) (lf 3473791))) (node (node (node (lf 188423) (lf 15301959780) (lf 188423) (lf 188423)) (node (lf 33538124898317) (lf 9150566939844758159404) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731143) (lf 7231790286609372577804) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 909835983359918150) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 125351037157400) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 119859653066816) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354006204616) (lf 747678908983590932) (lf 136354006204616) (lf 136354006204616)) (lf 3211553)) (node (node (lf 18143619751945) (lf 8412670146501176623132) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 1117009263874195540) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418583777378) (lf 855768598575562778) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3244383)) (node (node (lf 35736342749213) (lf 1035944469373550632) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729259986953) (lf 6493929528659879837704) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726093) (lf 7453376411968333201450) (lf 15906726093) (lf 15906726093)) (lf 10469212171))) (node (node (node (lf 79174032212100) (lf 954848888546885656) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 7527172402059630149686) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107619411) (lf 7969714092754625363980) (lf 6107619411) (lf 6107619411)) (lf 17181802716)) (node (node (lf 9731940489) (lf 954848888546983964) (lf 9731940489) (lf 9731940489)) (node (lf 16711622839) (lf 116561655005256) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 81370840432660) (lf 120410684874907) (lf 120410684874907)) (lf 3178801)) (node (node (lf 1286173) (lf 8486529180390187106332) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 14630469718) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 101165808025632) (lf 131407143526567) (lf 131407143526567)) (lf 3391851)) (node (node (lf 1368227) (lf 1035953265466703912) (lf 1368227) (lf 1368227)) (node (lf 972888033719779464) (lf 720650714149552136) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 8191327243009885143088) (lf 16040911055) (lf 16040911055)) (lf 125351036780555))))) (node (node (node (node (node (lf 90117) (lf 981879282806915083) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 7084369473998944649260) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 747672310303211528) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 891817192172601406) (lf 16040960177) (lf 16040960177))) (node (node (lf 1138699) (lf 327704) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8043699250522946633782) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 747674510937079820) (lf 14698569875) (lf 14698569875)) (lf 2105593)) (node (node (lf 11879587985) (lf 1035913683047612444) (lf 11879587985) (lf 11879587985)) (node (lf 1556650) (lf 981894675970048072) (lf 1556650) (lf 1556650)) (node (lf 999919527894007962) (lf 6125039690877872898070) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408183)) (node (node (lf 33537319477261) (lf 900814488306286632) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747289283) (lf 16643981398) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 7969885240535582031904) (lf 135805189808295) (lf 135805189808295)) (lf 3285391))) (node (node (node (lf 1335431) (lf 1117002667811340360) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 8633941012189639344172) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478159274122) (lf 101164197216264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811059) (lf 111063023091786) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 900825483422728216) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 8486484158687564480566) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573217428) (lf 101164465848332) (lf 990910679573217428) (lf 990910679573217428)) (lf 3195149)) (node (node (lf 83418980732527781374738436) (lf 7822239228152575868956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292319) (lf 8043735291414593568844) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 855785094336987158) (lf 6376087639) (lf 6376087639)) (lf 3162443)) (node (node (lf 720662262378037388) (lf 1053942375476805672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670170696942895236) (lf 136354877866086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 855785095410728998) (lf 1925227) (lf 1925227)) (lf 3375485))) (node (node (node (lf 10000343173) (lf 1106006) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 116559775957036) (lf 11745468587) (lf 11745468587)) (node (lf 1062962225558880396) (lf 891787499989942280) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974935) (lf 104460584615998) (lf 974935) (lf 974935))) (node (node (lf 81605370723245044590002182) (lf 13690830872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691405347) (lf 112163071557696) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882121) (lf 675621314945531924) (lf 66526426882121) (lf 66526426882121)) (lf 3424537)) (node (node (lf 819742003734659206) (lf 900805693153017884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197695665) (lf 126457528238156) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 82470352060438) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 10805829787) (lf 1117002666804314152) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 6124985639985762959368) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1062978719843958954) (lf 8191246172719034187814) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 9060024344))) (node (node (node (lf 1368199) (lf 15704342539) (lf 1368199) (lf 1368199)) (node (lf 11068532865973856059404) (lf 8486529189186280128556) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14966972615) (lf 7453160222693544607756) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477912) (lf 972886378143219782) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1187857) (lf 1035947767908483096) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 125357211287616) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 101165002719252) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 1269787) (lf 10469687324) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 9150566961834990714964) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 828753601639006240) (lf 15906676933) (lf 15906676933)) (lf 3375461)) (node (node (lf 10625473221738958618640) (lf 128649974693928) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933166948361) (lf 7969669054559328321544) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676941) (lf 972878686393663536) (lf 15906676941) (lf 15906676941)) (lf 100064618266664)))) (node (node (node (node (lf 548871) (lf 954863182198259723) (lf 548871) (lf 548871)) (node (lf 1417349) (lf 100067101294636) (lf 1417349) (lf 1417349)) (node (lf 99740291179273090748661770) (lf 8781397851398063046664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973843120) (lf 999903583229689918) (lf 15973843120) (lf 15973843120))) (node (node (lf 614411) (lf 900814488306286616) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 8633995060882726027318) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632852) (lf 8191120057635816423436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3318163)) (node (node (lf 1812127763) (lf 7379472334386467536924) (lf 1812127763) (lf 1812127763)) (node (lf 4362575917) (lf 119860189937736) (lf 4362575917) (lf 4362575917)) (node (lf 6241869853) (lf 7969714098252183502870) (lf 6241869853) (lf 6241869853)) (lf 3408193)) (node (node (lf 85837127663780156267462668) (lf 11543085096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840344261) (lf 1117019159478976598) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108012517094375590) (lf 8191264183819008819232) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391859))) (node (node (node (lf 1597579) (lf 13691314252) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 1071957875511640072) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 118759604551760) (lf 2023635) (lf 2023635))) (node (node (lf 112710479093893) (lf 12885426200) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 128655075131446) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 8191246158425383026700) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 10537312389) (lf 8633895967397272535068) (lf 10537312389) (lf 10537312389)) (node (lf 35738356260897) (lf 9150539935839179931724) (lf 35738356260897) (lf 35738356260897)) (node (lf 122610177917086) (lf 1071957876451164182) (lf 122610177917086) (lf 122610177917086)) (lf 3391821)) (node (node (lf 990879889489035404) (lf 981890277923356712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630687899719) (lf 9150639028225121796196) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164705535475754) (lf 101166210482214) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3473789))) (node (node (node (lf 1155205) (lf 14630838362) (lf 1155205) (lf 1155205)) (node (lf 15772000427) (lf 981879282807259180) (lf 15772000427) (lf 15772000427)) (node (lf 5436465227) (lf 74773770665992) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 7969885260326791331908) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 1117004865827602456) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 9150503900445091135552) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 828750302298767380) (lf 48933972287513) (lf 48933972287513)) (lf 3195163)) (node (node (lf 819742003734659206) (lf 112160655638556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1153027620231119024) (lf 8634103159368411021388) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 1071939182069088278) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 10671579287) (lf 1026932871938015272) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 7305577260705321746440) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742797) (lf 972868785957175334) (lf 7315742797) (lf 7315742797)) (lf 1105944))) (node (node (node (lf 22541666230281) (lf 16644137080) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577771) (lf 9150638997438796218412) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396576851988690042896) (lf 828747003226963980) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 893021) (lf 8191327257303536304202) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 15704342552) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 8486529200181396406336) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765561280206010400794) (lf 882786896194338836) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162411)) (node (node (lf 10537361555) (lf 8486484144393913319452) (lf 10537361555) (lf 10537361555)) (node (lf 15235375299) (lf 136353669906516) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 792721502327144480) (lf 61029942616103) (lf 61029942616103)) (lf 3506533)) (node (node (lf 88521290514576) (lf 1035947767908483112) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729796874249) (lf 6493974564656153624584) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960551) (lf 7305766433879904206896) (lf 7449960551) (lf 7449960551)) (lf 116553870016523)))) (node (node (node (node (lf 548883) (lf 1035927978913873974) (lf 548883) (lf 548883)) (node (lf 125355869618308) (lf 7379562415175108132908) (lf 125355869618308) (lf 125355869618308)) (node (lf 129206375243971) (lf 7305703361494888349704) (lf 129206375243971) (lf 129206375243971)) (node (lf 974965) (lf 909834889216999492) (lf 974965) (lf 974965))) (node (node (lf 1663115) (lf 11543085080) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 8634031089679745056822) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 7453277316283856453644) (lf 119311307530437) (lf 119311307530437)) (lf 3383707)) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 128656283091016) (lf 4362592311) (lf 4362592311)) (node (lf 14832853205) (lf 7010510428015306260502) (lf 14832853205) (lf 14832853205)) (lf 3522881)) (node (node (lf 121506840682651) (lf 1116987273641295912) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571875973) (lf 136354072559706) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498665) (lf 972865487422292000) (lf 57731273498665) (lf 57731273498665)) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 1053954470104891403) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 9150485875051465343020) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458639373) (lf 7305793433487435923464) (lf 51132458639373) (lf 51132458639373)) (node (lf 958565) (lf 999917876880851032) (lf 958565) (lf 958565))) (node (node (lf 7526974222789667537028) (lf 918844280247222296) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681310224) (lf 7822320312737077985344) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 52232641372183) (lf 972854492306014220) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 954848892909928580) (lf 864776896133988380) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441187619047604256) (lf 1035940071327055948) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 882787995705966614) (lf 1859683) (lf 1859683)) (lf 3211601)) (node (node (lf 4228128799) (lf 1053947873035026472) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 6124949611188743929864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900137643) (lf 1071957877524906022) (lf 130307900137643) (lf 130307900137643)) (lf 3383707))) (node (node (node (lf 1613957) (lf 15301640199) (lf 1613957) (lf 1613957)) (node (lf 8633859947400709554314) (lf 8412697176895033917484) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5302214727) (lf 999873891047030792) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 107759119499332) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1053958868151468056) (lf 1695883) (lf 1695883)) (node (lf 11437260579116744491030) (lf 981890277923536960) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354006204616) (lf 6494001592850987663380) (lf 136354006204616) (lf 136354006204616)) (lf 3391773)) (node (node (lf 18143619768329) (lf 9150503880653881835548) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 14227783764) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 828753601236353050) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 14966579351) (lf 981901273039798312) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 666607518621007880) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 101166478917674) (lf 7315497005) (lf 7315497005)) (lf 85764591550475))) (node (node (node (lf 79791760605864921497911300) (lf 864776894657298456) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879686285) (lf 8412580088802280210486) (lf 11879686285) (lf 11879686285)) (node (lf 1728595) (lf 828750301761896460) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 999917871512141912) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 864776894657396764) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675685179542) (lf 8412634141893413404744) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733373595) (lf 891794097059708948) (lf 121510733373595) (lf 121510733373595)) (lf 3440941)) (node (node (lf 14698143899) (lf 126454307012636) (lf 14698143899) (lf 14698143899)) (node (lf 55531042054213) (lf 8634112170965712289876) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 101165807829024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424615)) (node (node (lf 105563922071696) (lf 15435874344) (lf 105563922071696) (lf 105563922071696)) (node (lf 119310502125705) (lf 720650712538939400) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943847) (lf 7453376415266868084784) (lf 16040943847) (lf 16040943847)) (lf 1105960)))) (node (node (node (node (lf 1204357) (lf 954873081225707592) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 8043645201829859950636) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043708269824413548682) (lf 792708308187611144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 108863999836230) (lf 974947) (lf 974947))) (node (node (lf 81000833945388945089052676) (lf 981884780365135896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1026920777310191670) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237781) (lf 909828289194442764) (lf 121510599237781) (lf 121510599237781)) (lf 3260681)) (node (node (lf 945840594210685075) (lf 8633850931400998748188) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953575607) (lf 9150611991234194735176) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 747680008495218710) (lf 14832803997) (lf 14832803997)) (lf 3162439)) (node (node (lf 88521223348365) (lf 100061329932328) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182341) (lf 126459138850916) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 828759099599880230) (lf 66527500738633) (lf 66527500738633)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 4630585349) (lf 4630585349)) (node (lf 1333122667058085896) (lf 8412634126500250615852) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 112713566560397) (lf 882780300735184904) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 882809987549134910) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 1053952271081603096) (lf 253963) (lf 253963)) (node (lf 12953460909) (lf 8486403099391829803072) (lf 12953460909) (lf 12953460909)) (node (lf 1777753) (lf 6493929535256949604372) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 84023517438318590189256710) (lf 8486367050803601473564) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197744825) (lf 8412697194487219961932) (lf 141300197744825) (lf 141300197744825)) (node (lf 6913024067) (lf 8191246163922941165590) (lf 6913024067) (lf 6913024067)) (lf 3375445)) (node (node (lf 6375596059) (lf 109956934729768) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 630578719991365640) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 7969849215037097885734) (lf 129207851638955) (lf 129207851638955)) (lf 3506559))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 125355869110316) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449862223) (lf 7453151215494289850380) (lf 7449862223) (lf 7449862223)) (node (lf 1693419988130267224) (lf 972886377069412422) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433759) (lf 126450683002904) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503480342) (lf 8412697187890150195264) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16644776136) (lf 7010555462912068419604) (lf 16644776136) (lf 16644776136)) (lf 3244321)) (node (node (lf 48930482233365) (lf 8486457122796149047324) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 119860995244116) (lf 13356277955) (lf 13356277955)) (node (lf 13134604255219359170628) (lf 891797393983979546) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3277151)) (node (node (lf 35736342749209) (lf 1117009263874179112) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852101) (lf 828744803935240200) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 891806190077001770) (lf 15906726061) (lf 15906726061)) (lf 10470121500))) (node (node (node (lf 900799099506311300) (lf 85767678558232) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 7822320307239519846454) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 6494001588452941152268) (lf 14698586323) (lf 14698586323)) (lf 7449862207)) (node (node (lf 10805715085) (lf 85767678656540) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 8412670170690432434248) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 8191327227616722354196) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244337)) (node (node (lf 18143888236565) (lf 8634103132980131954716) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943860034904068) (lf 1035947767908483158) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 127008828350631) (lf 1071957877122252832) (lf 127008828350631) (lf 127008828350631)) (lf 3441003)) (node (node (lf 1400995) (lf 1053967664244621352) (lf 1400995) (lf 1400995)) (node (lf 110514207752328) (lf 6272640657369000624136) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 972874283515314224) (lf 16040911023) (lf 16040911023)) (lf 819749699509993516))))) (node (node (node (node (node (lf 155653) (lf 11543830572) (lf 155653) (lf 155653)) (node (lf 1417379) (lf 7379517379178834346028) (lf 1417379) (lf 1417379)) (node (lf 58829979623499) (lf 7969741112153366380552) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248936113) (lf 909831590682116158) (lf 17248936113) (lf 17248936113))) (node (node (lf 106507) (lf 125351036780568) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 828755799320117260) (lf 981901281160872082) (lf 981901281160872082)) (lf 17249018049)) (node (node (lf 792721505079361672) (lf 1053928081825529884) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1556634) (lf 13422477384) (lf 1556634) (lf 1556634)) (node (lf 1810525) (lf 6493974572352735019030) (lf 1810525) (lf 1810525)) (lf 3424567)) (node (node (lf 51129505521677) (lf 918828887084204072) (lf 51129505521677) (lf 51129505521677)) (node (lf 125907840311491) (lf 1035953265466703958) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846534) (lf 8191246169420499304480) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3309935))) (node (node (node (lf 1597575) (lf 954875276826345483) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 9150449846254446313516) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 972878683709308936) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 972888582535184458) (lf 679987) (lf 679987))) (node (node (lf 112710479126669) (lf 954868679756480536) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 8634058111277509328950) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 7453340366678639755276) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244301)) (node (node (lf 10537312403) (lf 8043600157037493141532) (lf 10537312403) (lf 10537312403)) (node (lf 864796144030826654) (lf 116561923440716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376054863) (lf 972878684648833046) (lf 6376054863) (lf 6376054863)) (lf 3195211)) (node (node (lf 990879889489084564) (lf 1116992771199516712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8412670172895966150788) (lf 136355146301546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030076801099) (lf 882806693175001126) (lf 61030076801099) (lf 61030076801099)) (lf 3391869))) (node (node (node (lf 1122437) (lf 704523) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 8412670155297269645356) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970472097464460) (lf 8781541966586139164680) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974903) (lf 8191327250706466537534) (lf 974903) (lf 974903))) (node (node (lf 1187979) (lf 1026932871938015256) (lf 1187979) (lf 1187979)) (node (lf 3691405331) (lf 8412634137495366893632) (lf 3691405331) (lf 3691405331)) (node (lf 48934106505241) (lf 7010456383720266088468) (lf 48934106505241) (lf 48934106505241)) (lf 3490073)) (node (node (lf 86871553228934) (lf 109961632350236) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197695649) (lf 128656551526476) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789603) (lf 8191327228716233981974) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 10805829783) (lf 954875276826345512) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 6493920521460625080328) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 891803992664358950) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 109960223064088))) (node (node (node (lf 1630343) (lf 16643981319) (lf 1630343) (lf 1630343)) (node (lf 11068532865974057410572) (lf 8634103141776224976940) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16040714439) (lf 675616915288408076) (lf 16040714439) (lf 16040714439)) (node (lf 140754200477880) (lf 999907975907491910) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1140957193) (lf 1053962166686400536) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 126456722931776) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 7969849205141493235732) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3309863)) (node (node (lf 10404098780955983101962) (lf 1116978477548617756) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 14161600707) (lf 125358553464916) (lf 14161600707) (lf 14161600707)) (node (lf 129757741859012) (lf 8191102054232423186464) (lf 129757741859012) (lf 129757741859012)) (lf 3391845)) (node (node (lf 106113677910173) (lf 136347495612456) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 8191029983444245594120) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676909) (lf 999900284157935664) (lf 15906676909) (lf 15906676909)) (lf 100059182333963)))) (node (node (node (node (lf 155659) (lf 12214919222) (lf 155659) (lf 155659)) (node (lf 1876141) (lf 8412535047308448284716) (lf 1876141) (lf 1876141)) (node (lf 120410416455883) (lf 828755799051681800) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753462198448) (lf 104465953521726) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1155211) (lf 918828887084204056) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726246480931749908) (lf 765688909446594572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326211)) (node (node (lf 3422740499) (lf 7527046286976412385308) (lf 3422740499) (lf 3422740499)) (node (lf 4362575901) (lf 9150566955237920948296) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 720658410730946582) (lf 6241820749) (lf 6241820749)) (lf 3440961)) (node (node (lf 85837127663781805736230924) (lf 1026915279751708712) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112713432342661) (lf 125358956118106) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720617126) (lf 972865486348484640) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424627))) (node (node (node (lf 1335443) (lf 13690830859) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 8412616112101741101100) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 7969849198544423469064) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 122058139484240) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 1026926274868150296) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416572945) (lf 136351656640566) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232775720983) (lf 891789699013197836) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 117108525670533) (lf 7379562406379015110684) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 981896874993303628) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967062686) (lf 7969849206241004863510) (lf 14967062686) (lf 14967062686)) (lf 3457357)) (node (node (lf 1302559) (lf 12885426216) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 101166210785318) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535279146) (lf 972878685722574886) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 14630469643) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 11543429164) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 8191327221019652587528) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 8191246189211708604484) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 981901273039798296) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 954868679890862144) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 7010483405318030360596) (lf 66526426865689) (lf 66526426865689)) (lf 3277083)) (node (node (lf 18143619768341) (lf 8412634117704157593628) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620231119008) (lf 9150611993433217990732) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772442819) (lf 6125039693076896153626) (lf 15772442819) (lf 15772442819)) (lf 3359067)) (node (node (lf 12819095707) (lf 1035940071326973992) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 666607517010395144) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 999890383721447462) (lf 7315742765) (lf 7315742765)) (lf 196619))) (node (node (node (lf 40134926082057) (lf 1053967664244621323) (lf 40134926082057) (lf 40134926082057)) (node (lf 11611234445) (lf 7379562420672666271798) (lf 11611234445) (lf 11611234445)) (node (lf 12396576851988690042896) (lf 7010456379322219577356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 892989) (lf 972888577166475338) (lf 892989) (lf 892989))) (node (node (lf 2214731785) (lf 16643981336) (lf 2214731785) (lf 2214731785)) (node (lf 855785096552431766) (lf 8634103152771341254720) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12765570287405265141786) (lf 882786897804951572) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195179)) (node (node (lf 120407060603027) (lf 8634058096983858167836) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 8486529211176512684116) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 855785095008075808) (lf 57731273252903) (lf 57731273252903)) (lf 3539301)) (node (node (lf 105563922088092) (lf 1053962166686400552) (lf 105563922088092) (lf 105563922088092)) (node (lf 57730333745161) (lf 828750301493461000) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927759) (lf 855780691592855600) (lf 7449927759) (lf 7449927759)) (lf 9060401192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053942377691824182) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 129207314784459) (lf 7453277314084833198088) (lf 129207314784459) (lf 129207314784459)) (node (lf 958563) (lf 107764488208452) (lf 958563) (lf 958563))) (node (node (lf 1155085) (lf 1026915279751708696) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 9150539923744552026166) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 792710507210866700) (lf 119311307530389) (lf 119311307530389)) (lf 3178761)) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 4362592303) (lf 136352864600136) (lf 4362592303) (lf 4362592303)) (node (lf 14832853197) (lf 7305658333195195957270) (lf 14832853197) (lf 14832853197)) (lf 3547567)) (node (node (lf 86322065875085) (lf 900819985864507432) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377247941) (lf 8486529214475047567450) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755017) (lf 8781623044573571514400) (lf 66527500755017) (lf 66527500755017)) (lf 3424633))) (node (node (node (lf 1089541) (lf 1117004867103031372) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 7822338316140471222316) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939107644646129676) (lf 7453367386077380771848) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958549) (lf 118759604682840) (lf 958549) (lf 958549))) (node (node (lf 7527046280383705464964) (lf 109956934729752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132547092496) (lf 900825484362317888) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 103367511432038939215151174) (lf 8781650055176219508748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326223)) (node (node (lf 1237015) (lf 8043645193033766928412) (lf 1237015) (lf 1237015)) (node (lf 1441187618913386528) (lf 1053954470104973388) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6913040483) (lf 7969876227838769135638) (lf 6913040483) (lf 6913040483)) (lf 3244369)) (node (node (lf 6375612447) (lf 1116998268757737512) (lf 6375612447) (lf 6375612447)) (node (lf 113812943986883) (lf 6493884492663606050824) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407411962059) (lf 7231979452087373643814) (lf 131407411962059) (lf 131407411962059)) (lf 3408255))) (node (node (node (lf 1105927) (lf 15301927012) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8486484153190006341676) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1071931485487693832) (lf 6375989323) (lf 6375989323)) (node (lf 13872496543863466164312) (lf 8191327254005001420868) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302663) (lf 1117009263874179096) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 12885606464) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564360392) (lf 828753600833699860) (lf 14564360392) (lf 14564360392)) (lf 3490077)) (node (node (lf 48930482233367) (lf 954848888681562140) (lf 48930482233367) (lf 48930482233367)) (node (lf 4765294659) (lf 1026937269984608340) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 909828290133966874) (lf 59930430971973) (lf 59930430971973)) (lf 3490139)) (node (node (lf 14966841503) (lf 14227767336) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745223) (lf 5903633718300100444168) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941739) (lf 999900283755282474) (lf 1941739) (lf 1941739)) (lf 954848888546885643))) (node (node (node (lf 79791760605869320014209030) (lf 900805692213133336) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130304007577741) (lf 8633941017687197483062) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 7010483400919983849484) (lf 5839167571) (lf 5839167571)) (node (lf 2105565) (lf 1071975465952804952) (lf 2105565) (lf 2105565))) (node (node (lf 5436088337) (lf 900805692213231644) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220062870) (lf 8486421118188385828936) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066907) (lf 909808493958610964) (lf 122610245066907) (lf 122610245066907)) (lf 3457325)) (node (node (lf 14698111123) (lf 128653330300956) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 9150621005030519259220) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214755541699262988326) (lf 972878685319921696) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457383)) (node (node (lf 1335331) (lf 15704342568) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 7969714090555602108424) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943823) (lf 891809488611885104) (lf 16040943823) (lf 16040943823)) (lf 327691)))) (node (node (node (node (lf 1335429) (lf 981894678989979720) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 105564659515436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634004080183119200394) (lf 855785093397463048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974931) (lf 972886383511928902) (lf 974931) (lf 974931))) (node (node (lf 81000834017446539126980612) (lf 12214255640) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1116992771199778870) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 101164465651724) (lf 119311307415701) (lf 119311307415701)) (lf 3293449)) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 12953575599) (lf 8634112164368642523208) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 828759098526138390) (lf 14832738461) (lf 14832738461)) (lf 3211591)) (node (node (lf 121506840682645) (lf 981884780365135912) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670172896167502018) (lf 128658162139236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738601) (lf 7010555472807673069606) (lf 66527500738601) (lf 66527500738601)) (lf 3539321))) (node (node (node (lf 1409392645) (lf 1026937269984591883) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8633995055385167888428) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 891787498379329544) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 7453376422963449479230) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 1117002666804314136) (lf 385035) (lf 385035)) (node (lf 11879686289) (lf 8633977051981774651456) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 828744804740546580) (lf 48934106603593) (lf 48934106603593)) (lf 3277079)) (node (node (lf 84023517546408279848181766) (lf 8633941003393546321948) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691323553) (lf 8486484170782192386124) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024035) (lf 891795196571336726) (lf 6913024035) (lf 6913024035)) (lf 3391829)) (node (node (lf 4228112407) (lf 13422362664) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 630578721601978376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690250) (lf 855775195645329446) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539327))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 11068316686594672508940) (lf 126455380754476) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13893198023) (lf 666609716033650700) (lf 13893198023) (lf 13893198023)) (node (lf 141303956299961) (lf 108858631127110) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695903) (lf 136347495612440) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 8486484164185122619456) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006204616) (lf 792714905257377812) (lf 136354006204616) (lf 136354006204616)) (lf 3277089)) (node (node (lf 48929945329673) (lf 8634031075386093895708) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 8412697198885266473044) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382426180) (lf 891797395594592282) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3318163)) (node (node (lf 35736342732825) (lf 119852807929896) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874309) (lf 7010438362724686807048) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941733) (lf 891806191687614506) (lf 1941733) (lf 1941733)) (lf 1026906483658555403))) (node (node (node (lf 900799099506311300) (lf 981870486713761816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 109963377180726) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 828753600296828940) (lf 14295916739) (lf 14295916739)) (lf 210014640652382)) (node (node (lf 11879456909) (lf 981870486713860124) (lf 11879456909) (lf 11879456909)) (node (lf 16711688377) (lf 8486457146985404858440) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867162) (lf 972858890352525332) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309873)) (node (node (lf 18143888236557) (lf 9150611967044938924060) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 15301640278) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941383) (lf 7969849211738563002400) (lf 135805726941383) (lf 135805726941383)) (lf 3457387)) (node (node (lf 1859747) (lf 1117018059967332392) (lf 1859747) (lf 1859747)) (node (lf 972888033719779464) (lf 828753600028393480) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411994831) (lf 8781623053369664536624) (lf 131407411994831) (lf 131407411994831)) (lf 900814488306286603))))) (node (node (node (node (node (lf 286725) (lf 11543085067) (lf 286725) (lf 286725)) (node (lf 15369347235) (lf 7527091331768779194412) (lf 15369347235) (lf 15369347235)) (node (lf 58829979639883) (lf 8191102041038283653128) (lf 58829979639883) (lf 58829979639883)) (node (lf 17181819116) (lf 104465953325118) (lf 17181819116) (lf 17181819116))) (node (node (lf 221195) (lf 128649974317080) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 8412634131997808754742) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 7010528436916257636364) (lf 1744981) (lf 1744981)) (lf 2105537)) (node (node (lf 1204243) (lf 1116978477548240924) (lf 1204243) (lf 1204243)) (node (lf 12752076954) (lf 1026930672914841672) (lf 12752076954) (lf 12752076954)) (node (lf 6241869909) (lf 828750302432985110) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 85837127663781805736280084) (lf 94563771711528) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377182403) (lf 1053967664244621398) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 891800694129475616) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342703))) (node (node (node (lf 1204363) (lf 112155958018059) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 7822320301741961707564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 999900281473581064) (lf 44535388921925) (lf 44535388921925)) (node (lf 13651122103079349665842) (lf 999910180299456586) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112711552868493) (lf 105558888153112) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365801) (lf 125356540198966) (lf 26941189365801) (lf 26941189365801)) (node (lf 990909030104334484) (lf 855760901994168332) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260685)) (node (node (lf 117108525670547) (lf 100066027552796) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 8412670172889455689804) (lf 1581121) (lf 1581121)) (node (lf 12913148743045081579550) (lf 999900282413105174) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244363)) (node (node (lf 990879889489084556) (lf 900825483422728232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167501956) (lf 8634112179761805312100) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076604459) (lf 891813892429758502) (lf 61030076604459) (lf 61030076604459)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 125351037157387) (lf 13221568645) (lf 13221568645)) (node (lf 11611234467) (lf 8486457131592242069548) (lf 11611234467) (lf 11611234467)) (node (lf 8707854107422429315212) (lf 909801896888844296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798647) (lf 972881980096708670) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187975) (lf 1035940071326973976) (lf 1187975) (lf 1187975)) (node (lf 1515669) (lf 8486421113790339317824) (lf 1515669) (lf 1515669)) (node (lf 66526426882073) (lf 7969687075554907602964) (lf 66526426882073) (lf 66526426882073)) (lf 3522841)) (node (node (lf 100065692762246) (lf 8412616103305648078876) (lf 100065692762246) (lf 100065692762246)) (node (lf 141300197630113) (lf 136353133035596) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772475619) (lf 972859989864153110) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 12819112095) (lf 981896874993221672) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 828743704423596040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 91266445082662) (lf 1941613) (lf 1941613)) (lf 9060401176))) (node (node (node (lf 1122313) (lf 16644104312) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 9150611975841031946284) (lf 11879686315) (lf 11879686315)) (node (lf 16040845519) (lf 7969669056758351577100) (lf 16040845519) (lf 16040845519)) (node (lf 136905708208312) (lf 8781650087062056714310) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214731789) (lf 15301640216) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669463) (lf 128655746220096) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 855765300040679444) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3457321)) (node (node (lf 85232590831888008332066826) (lf 119857237147676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235342531) (lf 126458065109076) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 747685506053357600) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 106113677893777) (lf 14630469672) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333810761) (lf 675614717875765256) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906480301) (lf 101166881767472) (lf 15906480301) (lf 15906480301)) (lf 109960223064104)))) (node (node (node (node (lf 286731) (lf 12214255627) (lf 286731) (lf 286731)) (node (lf 15369347205) (lf 8633895976193365557292) (lf 15369347205) (lf 15369347205)) (node (lf 129206509478091) (lf 8781415865796572561416) (lf 129206509478091) (lf 129206509478091)) (node (lf 17181819056) (lf 1071961177267748926) (lf 17181819056) (lf 17181819056))) (node (node (lf 1269899) (lf 954857684640038936) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400518164) (lf 8781415867995595816972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3449251)) (node (node (lf 10134659219) (lf 7822194192156302082076) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 125357748158536) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 6494001593950499291158) (lf 6241820701) (lf 6241820701)) (lf 3473729)) (node (node (lf 88521223397525) (lf 1035922479140667432) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377215173) (lf 126458467762266) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 87967910199328) (lf 66527500755045) (lf 66527500755045)) (lf 3252619))) (node (node (node (lf 1597587) (lf 13691347020) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8486403088396713525292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140365) (lf 8191210127429340741640) (lf 51132727140365) (lf 51132727140365)) (node (lf 16510632146) (lf 12348883024) (lf 16510632146) (lf 16510632146))) (node (node (lf 112711552966797) (lf 1035933474257109016) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215841098488869093392) (lf 8634103147273783115830) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 909804097522712588) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 14295474325) (lf 7527136358968959959068) (lf 14295474325) (lf 14295474325)) (node (lf 1441187619047702576) (lf 13690912844) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 122610177917086) (lf 855766399552307222) (lf 122610177917086) (lf 122610177917086)) (lf 3490125)) (node (node (lf 2214846491) (lf 1026926274868150312) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 91267317694502) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355929156955920744490) (lf 999900283486847014) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3539325))) (node (node (node (lf 1220741) (lf 14630871130) (lf 1220741) (lf 1220741)) (node (lf 15772016811) (lf 1116987273641639980) (lf 15772016811) (lf 15772016811)) (node (lf 6376005711) (lf 972852293282758664) (lf 6376005711) (lf 6376005711)) (node (lf 16577781943) (lf 891820485338775620) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302667) (lf 14227767320) (lf 1302667) (lf 1302667)) (node (lf 34638307680279) (lf 8043735284817523802176) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526426767385) (lf 7969714097152671875092) (lf 66526426767385) (lf 66526426767385)) (lf 3326235)) (node (node (lf 13745439023113) (lf 8486421093999130017820) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231053472) (lf 8634112166567665778764) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772442787) (lf 7010483408616565243930) (lf 15772442787) (lf 15772442787)) (lf 3391835)) (node (node (lf 14966579355) (lf 1053954470104891432) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 7969660047360073564168) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693645) (lf 8781650069469870669862) (lf 7315693645) (lf 7315693645)) (lf 1138712))) (node (node (node (lf 79790579942186610048679940) (lf 1117021359777448042) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906218155) (lf 8043645207327418089526) (lf 15906218155) (lf 15906218155)) (node (lf 1513254010252492816) (lf 7453178237092054122508) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 761917) (lf 999917870841004112) (lf 761917) (lf 761917))) (node (node (lf 3288473609) (lf 1053967664244621336) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287311014) (lf 9150611986836148224064) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610379350171) (lf 891794095449096212) (lf 122610379350171) (lf 122610379350171)) (lf 3309867)) (node (node (lf 14698127515) (lf 9150566931048665137180) (lf 14698127515) (lf 14698127515)) (node (lf 46734412161093) (lf 8634103163766457532500) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 882806692772347936) (lf 61029808136231) (lf 61029808136231)) (lf 3359079)) (node (node (lf 864779649745649808) (lf 1117012562409111592) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 119310502125765) (lf 7010483398720960593928) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449927727) (lf 7969849220534656024624) (lf 7449927727) (lf 7449927727)) (lf 119852807553035)))) (node (node (node (node (lf 1106053) (lf 12886007872) (lf 1106053) (lf 1106053)) (node (lf 30239321546787) (lf 7822284272944942678060) (lf 30239321546787) (lf 30239321546787)) (node (lf 129207314800843) (lf 7969786148149640167432) (lf 129207314800843) (lf 129207314800843)) (node (lf 958547) (lf 972885284000301124) (lf 958547) (lf 958547))) (node (node (lf 42334217805837) (lf 1053936877918584856) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 981884780365398070) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785989) (lf 855785093665898508) (lf 121510330785989) (lf 121510330785989)) (lf 3211529)) (node (node (lf 14161207443) (lf 8412490002516081475612) (lf 14161207443) (lf 14161207443)) (node (lf 4362592287) (lf 8486529204579442917448) (lf 4362592287) (lf 4362592287)) (node (lf 14832853149) (lf 7969741119849947774998) (lf 14832853149) (lf 14832853149)) (lf 3195205)) (node (node (lf 121506572230805) (lf 918834384642424872) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111747289221) (lf 8634103167064992415834) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500754985) (lf 999887085186564128) (lf 66527500754985) (lf 66527500754985)) (lf 3449251))) (node (node (node (lf 872488965) (lf 981901273039798283) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 8043699245025388494892) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114897932) (lf 882780299124572168) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023543) (lf 122058139566174) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 13422362648) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 109964048269376) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 5903633724897170210836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195157)) (node (node (lf 47832447000599) (lf 105563585773596) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691389105) (lf 1117004865827684428) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 8781532967083465801750) (lf 7181475939) (lf 7181475939)) (lf 3260753)) (node (node (lf 2080595991) (lf 918844280247222312) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 7231754255613330292744) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962027) (lf 7305766428382346068006) (lf 131407411962027) (lf 131407411962027)) (lf 3441023))) (node (node (node (lf 73735) (lf 15301640203) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 8634058105779951190060) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 7010429357724455305228) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 972885278631592004) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433735) (lf 704536) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 1026926274868330560) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644776148) (lf 7010510426915794632724) (lf 16644776148) (lf 16644776148)) (lf 3522845)) (node (node (lf 48929945346057) (lf 116558702215196) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 1053958868151484500) (lf 5033730115) (lf 5033730115)) (node (lf 107598678076773038304280644) (lf 101165405372442) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539291)) (node (node (lf 1318945) (lf 1026937269984591912) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 6124994647185017716744) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726117) (lf 101166479114282) (lf 15906726117) (lf 15906726117)) (lf 981870486713761803))) (node (node (node (lf 110510650499205) (lf 918820090991050776) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906218125) (lf 9150449851752004452406) (lf 15906218125) (lf 15906218125)) (node (lf 6107603027) (lf 7453205258689818394636) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 1071978764487688286) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 918820090991149084) (lf 5436219409) (lf 5436219409)) (node (lf 12953526455) (lf 8633995070778330677320) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 972858889278717972) (lf 122610245001371) (lf 122610245001371)) (lf 3522861)) (node (node (lf 8043492070650799079562) (lf 136349911810076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926090784102505085681668) (lf 9150639019429028773972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 999900283084193824) (lf 131407143526599) (lf 131407143526599)) (lf 3359083)) (node (node (lf 2886000675) (lf 16643981352) (lf 2886000675) (lf 2886000675)) (node (lf 118760746303684) (lf 8191075019440519381000) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943791) (lf 891809490222497840) (lf 16040943791) (lf 16040943791)) (lf 1138728)))) (node (node (node (node (lf 1597573) (lf 13422878792) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 8412580083304722071596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058124478226456714) (lf 882806691161735176) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974899) (lf 108864000032838) (lf 974899) (lf 974899))) (node (node (lf 81000834017453136398098442) (lf 1026920777309929496) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 119858981978166) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 972878683977744396) (lf 121510330671253) (lf 121510330671253)) (lf 3326217)) (node (node (lf 46731190542357) (lf 7084369465202851627036) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 995415378645057692) (lf 7010555464011580047382) (lf 995415378645057692) (lf 995415378645057692)) (lf 3227975)) (node (node (lf 121506840682637) (lf 12214255656) (lf 121506840682637) (lf 121506840682637)) (node (lf 7822338331541218279556) (lf 136354743648356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731139051561) (lf 7969786164642314584102) (lf 57731139051561) (lf 57731139051561)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 1035944471588290644) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 9150503889449974857772) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062970472097464516) (lf 7969885227341442498568) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147447) (lf 891817185193279550) (lf 8121147447) (lf 8121147447))) (node (node (lf 647179) (lf 112155958018072) (lf 647179) (lf 647179)) (node (lf 12953460881) (lf 9150485886046581620800) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 7010438369321756573716) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 84023517546408279781031942) (lf 9150449837458353291292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197744801) (lf 8634058123372137234508) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 909809593470238742) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 6375596055) (lf 1026930672914726952) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 5534689829625983565832) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458690218) (lf 891803991053746214) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 1105931))) (node (node (node (lf 1122439) (lf 15704342535) (lf 1122439) (lf 1122439)) (node (lf 11068532865974057410602) (lf 128654404042796) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14966972619) (lf 7969660049559096819724) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 1071965570347958342) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695919) (lf 14630469656) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 8634058116775067467840) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 855785094202769428) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 48930482233353) (lf 9150539909450900865052) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 8486484175180238897236) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418583777348) (lf 8191327230915257237530) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3342687)) (node (node (lf 35736342732817) (lf 704552) (lf 35736342732817) (lf 35736342732817)) (node (lf 44535120437257) (lf 7305586267904576503816) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941709) (lf 909820590197129258) (lf 1941709) (lf 1941709)) (lf 1035913685262712860))) (node (node (node (lf 109960357789828) (lf 10469212184) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719399) (lf 8412616117599299239990) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 7010510422517748121612) (lf 14295916691) (lf 14295916691)) (lf 210014640652350)) (node (node (lf 10805715081) (lf 10469310492) (lf 10805715081) (lf 10805715081)) (node (lf 136352328261814) (lf 8634031099575349706824) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 999880488116797460) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326257)) (node (node (lf 15944730714125) (lf 8634112140179386712092) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 15435874390) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 855771897110446112) (lf 135805726941351) (lf 135805726941351)) (lf 3506539)) (node (node (lf 11476983971) (lf 1117019159478976552) (lf 11476983971) (lf 11476983971)) (node (lf 118760746303624) (lf 7231871349203642138632) (lf 118760746303624) (lf 118760746303624)) (node (lf 131407411994799) (lf 999895881279586352) (lf 131407411994799) (lf 131407411994799)) (lf 918828887084204043))))))
set_option maxRecDepth 524288 in
private def p29648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94e0488252877b01941de414980c205220a5c061029502ce04680b281630234058414780c2051a0a2c061028901f602f807c9d07023c7414177811e05da1dfc065077d0f0603283c09f3f192c78a4ebf86c63afa754c0451d5108be031822e9f3b057c0f14f9b838a050e03081429f33153401946f58f121bd27abc0ef1ead0f0e03283c29f2f176c13c47298e0e1ca2364c79f0d913e562028b2e9f2704440194f91838a03827c7c1f904253e361e88f489f170a7430046b180be011403e40c38d62030a03cc04100be01e2757c0451d5d3e260228edc8103011c0404e8b8e361a52159c05705651c963188e8a8df71c74355c7a10e49107e049841e800f015c06186ab0f3e1a5403980070df53e1e15e80e09f0b040c0f54f4381863d0c09d44238126108a7c1c3df08d53e063da867c80230b440084f3d9e7a108a7bfc03701390ace11882b29e63015c1e983ae85670acc79846af8d5e030a7a3c73108d93cf601280e08d5f1abc34c80728d6b1ad40614f39893a137279ac05702a604ea76ac6990e6907860a981e08f171aac06146fb9e6a087a159ced505651b9609784a68c4f1e9c3c586268d7f1a6437d421d82a603b4118827f0023015c35f875d0dca087400880071e711afe02b869d0d7e3d1a344c01501863cf43444f7d821e0b22377c75d0ddd3d3e14b86008f1f01840e981448e331e3c38c4f3f9e9e030a356c6ad018505960618f3f02c93a9622780c308de3a943554f7b852e181a7bcc0fd05813dde1c08e9e9e8307e47a04f758d321a92795c0631e5508fe044823e84733d8411c86e70f313d863188f609ee70c2c155833483c3015c07681b103c204e47b8c6bb0db53c8602f80431e413d7602f8f5c9edf1ce438386a89edb03f413982c09ea7023407e82731ea53dae3ca870c9ed30a4c1134f678cae3d9633887930f4e1e92373c7890dcd3d8e06480d51e8919663188477099a141c32c46918d221d0a795c2931e553d8631c86569ebf1ed43a7c7a70e9d1e563cb87948d671acc061474b8e961d843dd473d8f4e1cf27aec1011e893d6e2c78e949e5f03ec7974f4d81f23d32375c79f0dd51b8e3c786e29eb31b6c34cc78f0d313d5e02d82311ead01e607c807880f7010c03d4f57807201ba351c7a10d451be637c82ae9eab1ec43404e978c623c5c3d8c6711d2e1ec27a9c04b01611bb63d086ec9ea306bc0be80c301363d3e355879f0d413d36046804101613d2e35780c29e93030c1d786af0e3f1e3c38f43b386b212cc1d94f4780de001409c4f45808601e237ec6fd01851aee3c786ba9e871aec3c786ae8dfb1ac435e8138856303bc06186b305621a2e34586fc9e5f02340cd8f2e8d731e7c35c4f41853e018c16e82268d9b1e0c36646e18f3e1b82365c7a10d951c6e3cf871a9e7f1b2c79ec7a10d593cee06482c08287043c0a14f39827201bc35c879f0d29048609086d90d6f1e8435b4ebd81263af279bc7b50ef31e9c3bc4f358dca030c34586b29e670fd403f4f3183ee087237cc0c30df21e7c3554f2f809202c2796c063053e3cae0fc822680ff017c03f4f2985fa1992793c2f90cc93c96031829f03f208a2791c6390cfe3a1c32a4f2181fe01e2745c6391d153c7e1c48f1d8a321282100c2010c5d3c6e26886628cb3122c3a186590d231a443cd4f19814a1122349c7910d261ec478bc6390d013c5634186629e273b040194f1183f6012c1094f0f8c8a1a02384c7090e031ecc3804f0d8c621962785c5df1e13145433c4f078a3a3c162ef86789e070be4164478d8f1a189a39fc7970e7d1b1634886c49e03013c1094eff8c96199419b860e8e771cec3a6c7b30e993bf608182c08d1f1a3c38282d69df71cec3a3c7b30e8d3be61a78ef7857e0ae40704ef5805a00bc2a84ef384060a741294ef1826e12da777c29904a53bb628c85e3072a10fa775c5d90a2a105421f4ee98aca19dc2504ee78c8a0c4c16a4ee58c6a12f423a84889dc7006c017839e9dc307ec1844edf860a0c2404881fb0536094a76ec05f020201e2751c3631d453b6e049845d06c6108a595c9c5165616745934d839db6360c1e88d8c9db70f9c1ea8d809db33b6462483d1187d3b667668c4b07aa30f276bc007000209fc10f82af1dab1b843cf86f89da70324066852e9da3118c0e9852a9d9f033406e81ea9d9b0f9c1e78c42877701941dd407b80be03fc03d4ecb80120014000844d079e12bc1d6813b1d931c8435ec7830d793b1e04883089d8b18cc2af8ec38ce21d9c3cb87a89d8307f43174ebf80ca11741dd4ebd88be108a75dc0650cc6192c1e14eb98c0e184414b8eb788ce038275ac11309093ace34286688ccf192c3334eb1838a07aa757c0ff1d5b017c03c41f3821e04ca0f6c1f3019207b2755c0db03dd3aa602f810100f93a9e235871b1d4b1e7c3984ea38126117420d452d839207aa294c52d01ba14a2750c671065e1e943d3870a9d3f084410480329d3b147433c4e9b8a1210142e584e51d3319c43a68e978f661e8a74ac6310cae1564749c7930ecb1e9c3b24e918ce21bd43c487aa9d1f18ac0e581cd05e13a36284840509d53a2e32b8e898cfe3a1e3c88e858f661ec2741c11902ed3a06316862b0b16161415082269cff18c431f86589cfb11f423f8032845f07fc14c822e9cf711e42724e79843608e232ac6310ca9) (ReplayFast.packedGroup 6 0x434e06980cf0126023c29884fea1a314dc2ac50cf8d1a1e5480e50cd880a1392865c4770915353e049808f0a26353a864c4750982122a829c4050b5d353e23d8500999b19dc0d34c758bc209e2636c77d0b551ec63d8867e98af31b462b8ccd02fe31d2347c68f0f6d31b66368d4ea047408c3464f65a0a61222662c6311ec931b6662818118d9315e0bd817d18ad431e0bf8c78a18b0a640ff8228a1870a4c85d50c1809a02d21b8c9d7138a0dc44dc50bf8b9a17ac3b087b52165080e101862ea17b18bc1018308a17707e411450b982163d0a85bc08b08aa1c8a85ac2371b6142ce320867ea163040c0e380e0a15f040c856c1c901c142ae23283c0a1533a4c32b50a786160cc2852c5370ab93166214842718b13a2e74583aca1473d7c27342db8b8a176420d40158e520052169c2d30c3e0b6a850c0370852026a84fc4e30811427614a82c0a1370a541924f4380b23d0a84cc1f7047d425e0298032a12b1524849c64f0c5d42460538278a11f072c08a814aa11b118c1e0505f88ba417a845c5ab21130c44843c23d0605421607e80b4a1070d340ce8678a1030c6c181507f8a3a02bc0d5507d8a6a156283dc76f0ec541e60ac8c2ca0ef1a1433c50758c9a41ce3418664a0e30aec1a8506f894241b63168564a0d70c441a6506988f63c7a833c29b0649419623d84a0a0c71a0c830c5d50cf1417e1b183bca0bb178433c43a78bba18421cec39d003e0e9a82dc5dd20b31a0c33c5057809a10ec82ac35d073d414e3a187aaa0a317742b286290cc5413e3968434a09b144c23d84a2a0031724800504b849641260b78308a08f1cf43b285570c421222822c50d06ea10d2276c52309d9410e2ee8678a08311ec253503f86720c1281ec515015e40ee0b781a8a06f145431c8541082a13ec81b85bca0730e3c25450378bd2148433e50358f521df42d750338c5a1594029835f073d40c61258308a05f15042de502d862240ae0b78304a053145420a84faa04f0e3c77450258e861e6c78650238e7e122a810c681203f0c44182501d8c723c3280dc3790e2e1cca80cc51702de13f280bc6870cf1405609684a6a02715142a18032a02311ec27d4f87856e3e1a7fcc5071ff1403e7b58330a01b0c44198500b849616fa804c2bb0c213d967b28654a00f092c181500589a23c52801c1fb04a5400604580891ff53ffe3ca877a9ffb1e547864ffb8a6e16ba7fcc47709d53fde28a85009feb0d6c1f783ba9d93013405943b38d461c7209fc05909660ecc764813e9fe7151c2de4ff180760f341d78e8b9d1601c27f7c04101653fb62f3844689eb13d47414feb80a6084c018812f07493eb61ad8fac9fd303ac01f842d01393f9e30186789fcb071419e81f09fc7071c0f84fe183aa14c27ccc54f1f313f7e017811307863f762bb857d0c5d3f6e04681a89fb3146c33c4fd786ce0d94317416581120a1c0b24fd5868e19e21a1c3430cf13f4e23b84e49fa30fcc03e4fcf88c60f0a7e6c44f0e453dd601b83df085a01c47ba809a9f971a7c39c846e9f93074c0a54fc78bb2170a35bc5d50d6d3f162fa85c09f87006c7564fc18a8215927dfc29705813e460308f909f7b146433c4fbb863e038275bc1d51d6d3ee61aa83ac9f6f17d40704fb5828a00bc1dd4fb386c20e8a75bc2a31d6d1ade2a085c282471adc0914fb18baa170a7d7cf5903c53eb623183ba9f5710b404d4fa98a32128a7d3c35b073d3e9601883a09f473b041094f71895a078c7b8813a824304840f14fa186b60f0a7c1c69900e53dfe232835b07793d460228eac9e8b0d541d74f358e2619c2798cec30ab93bfe2f18e9c887b19c4389833086c30d841af862e84ef012c13b843d01693b360dd87229d8f114423647b385460c923d7c6830cd11eb60218eac8f4f039c7a842b384fe0aca3d2c0f11f051e86227846e876711541d9479f8d0e3bfa3cbc08f1d8d1e360d88f34843b06c410e478b889a3cc23c4c0851efd1e1e1f48ecc80e7015c039406f80ae01ba038c05700e101d602b80748ab718cc2ad455d8c66157204ec08501390906044824082cf021c0b343af80ba0eba04cc0850131102e045840a875b01741d643b180ba0ec2110c05b0441087e02d821e827f016409f413b80b204ea09ec059027904e602c81388813022c204409b810a026a04fc085013d123e31a848e891b18d4246448b8c6a122a32bc6310cad196e318865a891318d4244455f8c66157a2abc6330aad156631985588f0b01847a247838f2e1e323b9c7970ee51d263cb87488e0b1e5c38246c38f2e1b0a3b3c7970ecd1d863d387a48e571e9c39546f18f4e1bc2369c7a70da51c8e3cf878a8e2b1e7c39147138e2a1c4a37bc7150ded1ba638a86e88daf1c5436b46c78e2a1b1a3aac7610ea91d0e3b087428e5f1d8439746d58ec21b523bec7890ef91dd63c487748e5b1e2439647698f121da23bbc7b30eed1dbe3d9876e8e0f1c1c3c3475f8e0e1d7a39cc7070e711d763ae87848eb71e0c3ad46dd8f061b7238bc7a10e2d19c63d786708f571eb433847a58f4a19c23d1c7a30ce11ea63d586708d1b1ea433840158d1a00527b4c0631ed13c6e3258f1a9de702447794eef81223bba20dc093083502de04680b6816b023405a422780c6089a20ec0930839108604984208457018c115422980c608a2116c0630459)) (q (ReplayFast.packedGroup 6 0xcdc8b781e08247047403080651a7204240ac80ed00720f1406b80c7004a005c160907f1cba0f9489b8e4900de0e7c34b8487024508fe0088bdf0c3e05643e04021836205640768fae80232f7c30f815901da031c0328061002e05e40c0817b004234e46548d5b036202c412a8f5300c2019469c80631b7e37d411f8f570462004434a8e3f0dd60c0484c8dda80432f7c032806107d634f45ef83eb00ca018c6e2861f02f22f7c1f58d5d030201940108cac842f1454222402197be187c7a981b107d605640768065047e008437e821708963962010c23f018e005c05980d5004205dc1ef8065087613dc726844f0f7e085a37ec089011637646f983010462004471e423f80ca09fc14582851bd60c046e84217818e005c0588255036204240ac80ed0072019402a87230d5a1bf434a86ed00de3d5c10b8e4f047e37426aec17b00ca35726e7c1811b9d393e063801704da02c26e7c0e7013533e61a2916099df159431684a697bf017c032861f1842017c032806117be0f1406a80c71cce30fc26d8bcb1b9e2fc25e5c14d0f95187e5e5861f00ca017c6798cef186533ce6768c3b078e312a677cc3d07ba310a676c3d122d1187e67683e507be187c0328e5c99db187c5e58065188f39241f58e4e979b177487c461f87b20f345e5861f058e33b230fc0650c3d2f2e1eb82c7188e2f2c5e683d919f12f3602f8bcc988f2f2c02f83d307a22f4a5e5c06500be2f2c6798cee97970f5c5e583c5004a005c24e8c47073d396e33c8e118cc21372623cf390cc2311a1ebc05f1c22396c1eb8c229cb738441e9914a9c23017c0328c2119ef386c1f58e1e87af0f6471743c9879230841f18e1087930f5c1e48c1e99e318f47864bcb97960b1c72d43d587aa0f846194bcb80ca2f2c67b8cf107d233ba67bc3d707a633da5e5c06500be45ac5e54e5b80ca45d472d83d707a638aa72dce1d07d2386a725ce5b1c960fb47274e5b87c6396a8bec3cd07b20f5c72b517b87ae0f4c1ec8e70a2f306f400851778d263d828bac06500be308461283cf1845459662183c91875311e24e9165093a45ca5ddcc4708562eea865c507219545ce01280170746178c1cf517198720f2c6274be587b22f9272dc3df1cb545be1688e3ea2db45b41f483eb1cc545b672d83ed1cb933ce5e583eb19e545ae5e783cf179945a61e58c36a2cf14dc2e48558a2cb008400b8e9d02651e9e04387a6a2c714d42ab4be587ae2f94739458da02e45822c4c58d0c5216228b0c0d522bf031c0f84d4d8362353230fc61f07ca0f3470f461f9c220f6470c44b58c4a187c25a515d8bd2456e31c867ca2b310542de515789ee14ba8aac5e7015e11228a9c67922a3009400b85df0bba0e828a7c359081142e60db90b8a29b144c33c514b80ca017c61083d118514526032806100be2f9c1e88bdea28f019402f8bf907a22fc28a2c5dd0ac945062e8855ea267193417d90e0a25f11d424450e58c9a0be48974ff186aa3fc235fc6bf055d39de18882f49ccf1f2c42184c5103d399638b83769a33203442d821b0fe5332e612815517b530be0a68bda97ef2fdc0a9815919792fde665814f1a0d1f7e74e87de97cb036406a853097a30bf4839484982a635da409cbe510922fda3e1c7cb10260bf417c87c2909305345e847c381aa03642988d1901ae0c9440688490f861fca424c06100be2f941688c2e8f87346403087c3046a3522409c7cb01aa03642988d192282450c40987f304362032409c0d501b214c4030881321ca21223e1c0d5018e054c17e81f122660be43e14d1981aa031c031806100be301c68c81531b5e35946e7c2fd03e1370e7328dcd1b8615a46e74e659cee39942b58e669cef15b42b78e76a287192c839514180c6018432682f2a27f0c4c787913d865e1c4c3de513b8a2e05bc0d251398cf2146c28e839ea26f019403183d9046a36fa89acbe904662faa6b0c235046e3582899c06300be35945fb82351b2d44c613382c08fdb145c33c47e399ba2f1411a8cd28f871f0c3f681370fc544be031806105e544b60328063225714fc2c551298d361c841e983ad001201c22ddc5b90b761612893c1cb028944962358f839f061cd2887c041221d3cce0238f32a247007c012802b006239f425251218e321c9a1dec465077935ae6b582311acd447e06e80cd03e144762fe85470b09446e06680cb0c0144661ae841aa22f0804113511581623a7405a46b380b206fc359511386720c0a888c36b0c5d088614282208c1f01441d083a5093a0ffa305c60b0ce6183a887c0f900f9435e86b85f0a21b403c32d510b8e7e1c32884c77d0ea5441e0a282f4a20b01840a2802701c1440e3c987650aad4406021807e9e3f134478f50ff8a6e155a21bc30f086d43f633b81a7034a012405a50fb882a111a87cc53f0ac941562b2805320a910de2e980970f521cb421b50f78bce02bc13c50f587020e4c01950f38ba20c2c1558264a1e30c4c85350ef809a02da876c5eb0ae543ae6cc8da90b4e36ca874c21b1b61432632590e09a3b34746cd82d11bc134ce287811f21913196049808f0a2e13fa630cd3318ca109c6304d33885210ac69950e78c961992872c1371a4d438e291884ea1c31a1433250df8a3a111286ec5e90cfd436e3b087930cb54366046808f0a3604bc0d450d78eba1aca86acffd0d19) (ReplayFast.packedGroup 6 0x40327adc5350c763d6a8eac5e923a93dee7bd86109e9f3d3c30851e18c9e0bca8efc70d0d860582755c1031d560b027b2c6351ec9477607e860aa3b733cc177474582c6061a363c7450d8e05828ecc311060546c631d91b0a3af012c05b51d5854a182a8e9c5cb0c6a1a343b38d50a2230da488851d18d06181a8e7c5890c1637cc79551cd897e2df251dc5c91475472e29c85eb0b51472686e8606a38f0c6c1824b4b969617442e78a3c969729942e98b4a947717342e58a3aa38b3a44131472f812e1eac3978434a387470c4ab85111649470e286850f1295470602580b2a37f0c4c19851bd899243528ddc5cb0b922d028dcc5cb0b922d328dbc4610c1946d6241817509f946ce2668ffca363163c32b51af86c6117420e51ad87ee011c1ff51ab82ee0c228d4c5c90ec1469e1918302a34b0c0c0e68176a3473b0c2ac51938192464a4fcc5a10b2a27e28d0c1dd11cd467e0938032a33b148c272519b8c86148c7aa5199899e239a8cbc0dd064946562918b809f27024c25084a306ba3e4a8c9c177019a00bc21150158a320e5c80a519189862e028c7c011104544261899152804b0094884518d86221a027fdc5c91ff5462e32283130cfd462631f8656a21303642114f578a7218ec313917e8c2f1d0c3b546159eae185430b85af221213aa7abc7a3206a1d347ab4e999d323fe28c3c36b06ba15928a5d14b0f6d46162648b12a3070e2c87c518185e2072e0e5811502ed45fe3c98656a2fb14fc8bdc64b0b09376e291913e8f0f376c3c3473b88ee3fe439d8488a2f31c4c19751758a462dfa8b9c6750c2145c62e48ae2a2df047c32c516d81b607c28b5c6931e1945a629c85eb0b61455e0298448871b0e3422451558efa1ee433f5153a01e39fa8a8c38b07f5452e3ca8f60a2930aec69c51478ec21e4c7b051398a6e44de31c8e94a25b1e4c32a5129853a182a40dc011103544963199124a24f086c11c41ef838607ba892c5c90a6e40d281bc0f1224910de28884369ee3176481b41b9836a3dc20b2c1b902c937460788dd08c3f163c30f4d6b81e244a26b0cd611ad543a62cb90e89f3b03b47ce413f837e04fa7efc4651fbd0ace07782b29aa317246a84fe582063f92676c3d919d9392e8be8e4aa1f7145487d4fab81d63eaa858c2952161440e0e4853089db11e427650c78bbe18427bac0eb1ee91e8607a87a09e73145c79c4e598a26396267bc44b19ed32b60e78cac97bf073c5ef4dcf807a373a853c51d22a941c63439070a14b07140a250998b92429283fc115224d40be1898f0e8f1303943c44fef8bae40ba27ac1cf09e93bce2db8ef29eaf18842754f3982de13fa777c4671db30a740704e6788c63fd272dc301069d39660b78d5a9c9f07e41134e4d8c8619f2724c5930ba241f271fc29304590b6e0fc822a84430b6c2df41f783ee088271ece291c72169c6eb4d5186ea4292591cb230ba62902375c6eb218e354243cc8cd0a1621e2708c64f077d37d61e981209be7193c29f85849bb7376c76c47879bb6312c3c38c4e9bb745ec8b64dd986ea0dcc4db4dd187d211ba6dfc0f91fdd35760fd82129ab711ec27e4d438c5e0d8469ec54b006534e6343860c99ef0d5c213840899e707fc7774cad88be455a654c5e10581311e08181f097c301340584bcb8982131c5b5483f8d6201fc066801f07751f7e2e785568c3f18ec29a91030cad163641c81e1897e210a00bc5cf1d29004600b801103c20f641e980611a85078602f801700c245245f040178c3e005c0a781e08673146425340178022005c02f8cf283c30ce400883c503c2136a1ebc50708ee122200bcc47078a0ce41eb80110c3e017c5e587cb029e005c5f98499078a45442c64017804a005c1d1839f22e638443ef912d0cbe13623efc06300be32b4654883f023e1f7a656c05f189532a62b68c0283c307843e14bcb9796187a638c67d1d0e3c32623c61f179600441e883d3078a0ce41eb8c47228e0354063805f004a005c0f58cf918e20e7c1d084990cf2179405a8bbc98e314748a94c4780220ce41eb8c4709320f146388cf922a531c61e99146988f0f141e99173004a02546238017073e10e41e28e5a988f0f140128017073e03540638c470a3a07ac8a34c47804a005c1cf9173088914ae26f852a97cb17cc2c44bdf89ee05da3e3c3cd1ca51f0639e84888dfb121431746eb830205ec638433980221bac5f283388dd712cc42143398c3e0ce40a887ca86731f2c02f801122e2017c30f814d17ea0f5c1e280d5018e009400b81eb03e20d1489c83c522a10abe31582f4847f0c448bb41e189661f1a010c1bf096604ea008cbdf00ca33dc30f8bdf00420042091d0a7055d00860108123029e078419c916083c3048c032806303c2371472e8df71c8209fc078823122f10786032806307d644dc6df8df51c7e09fc07791788247019403081228243311c1ef83e51cb900861a0916080232f7c03280111b0e01941f58d8080232f7c03280610022048401081b1024734e41f58d3c80432f7c30f815900ca018c03081231b7e34e46fa80211ead048e5ef861f02b203b4032806307d6078c36d869902463d5c6e2412380ca37da090c12317be0fac008861f02b203b401c81e1021206c409041e180ca018469e4123847e00445ef861f00ca018c0308e1b1b7e34e40848123064e))) (q (q (ReplayFast.packedGroup 6 0x1cec3a081630efa476c1844a3b94762d2a468ca9111a204dc5aa4203a4660c240168202a4d31d343b151ef8c223e241fd51ed9fae0f0a8dec125032e48cc18482038062121410150bf86ea0f5c30b855ea09f413c3a94f77a5622c1426088b69dff442c2474ee5819a14c2744c5cd23d900960128b7b82de3b7a425ce891e191bde15586711d421bdc402c311210e097a372c70b1ee5009640280251dca20143728b7b1dbe20e4415884b10c2058c31c92910ea216347fe4ee5900a3b944258b7a9dcb2014772886716f53b964028b7b0f86148c42140258a3a0e2c2f1843f004a2dee937821124d23b7c5bd91449d37117c20f4b7b82d63dda402ce9b17222dec74d88050dca27d45898b690b42132432d87930e7a0f5c1b78eff16892dee74d8b7b17493a6e4028e9b217e1b944f38b0b16b61684264865b0f261cf477f8b5b23d22ce41b78ee516f142fe74d8b7b17253a6e5bd88051d363bfc10886e523d242fc57c89d50b421374467807f00da133c62750bf8c7211dc85f84c91ffa1d4476f8163252246ce27391858a462cba85fc63915e23b7c0b192910ea246cc45b4e9b900a3a6c77fc6871dfd3a6e5bd86e5168e2c545b5840506de3b7c0b192630e7520163728e9b23de3a6c4028861217d20165bd8e9b100a46145854805a50e18e485f85070c6a205c402881f061617348de528790ce42fa8f7c81b217d461600890bf8bc63b7c0b5821124de49a42b283851d3d3a6e5bd86e523d24a2474d8b6b14862da45ad8ad1164a18c418584050f461d3476f816309da2d4a74dd2890dca47a45bd90bf1d362e945738b451626297c8c2836f250d42fe31a8b0b14a22b648f78b929d371b945bd91e91d3618d49448edf02c642fc5a38ac3147247be31c84c923dd42fe202836f24ea1cea74dc63525122adc5788a2b06161e8c76f874d02c64a425bdcb7b0a3a416a5bdcb7b255e1b948f49289164a28e459c8ac30c6a11dc1858edf165e1e8c0b1852317631d342734b7ba55e1b9476f81630a5213545bd8b5314862da45ad8ad1119e2be42918479098a0c2c5d88e9a96f7109494486e523d242fc5858a5117222b641b792b106162dea85fc635084a4a2423b90bf06de4ac439d8f65080a2b9c1858a5ea56312f426588d6a17f2c4c55b8b051456148c1858e9a96f718d493787a31eca1ddc239847504220044934862f0c962dec85f8a4aa55f1b94956c68505fa4aae26a8668a55301340d452a786da0f5a952d0f50ac94a8e16e8302a1fb419c06481c721f9419e184906706094976547925d08ee2a7a950cb690a1a2d1294fc2ab227d4a760fc858a9f031d847c0529b88be1072947c1fb24bd42fe85f85eb0a72422a8f4d1e9251d4a662f48d389df305a40c98ef8a52f0dbc8f85295968e49fc5c98e8d17494a4e0d281a901f602d2948c4771d194a3e592850916b54a3629f9092a5134a242e5928b8b9a28e2944cb450ba6297a942d2850b2a165c4dc52698a8a150c9345287861647c2942cafd0b422762941c50717254a06155832ea4ff2e4c23b8b6aa4fb2a3c2648a7ca4f7141c56c5279881a10fa93bc45f0a611cee283873aa4eb49d49399262a4eb2d4c5b584c315f149ce25f84c9160949c61dd85889173220445c88bd0b2e3c8a937c08f005248ca931cb15097a2e0a67cd1c7063605a40a282ec8dcb1b941cd8387072a146c09782c91fb6158c104867924c633e4934526d8c624352935d261060a071c0d246e58a3617742b2862d0dc90c1e0478091060d49a6019926782d648ca932d265098e133c5825265916e130c46b52639fb606ac0d290c102d6031c0194fdb811e3f6a930c1a5035203ec0f8525f8522094a779c3031de618ba92eca9f249e2a143d1874d1d19496e29c85eb211642ca89ed13d0cfd39362918e4ca4b3148c8ad52578b16161c92ac4650775494e0ea8304a307178c8c15251a3160c4c89e524f953e1424542524d82c613aa8cec4792339441e3268303060a33cc0b4816b220d1bce379870d065e0cd418881d7060606ac11e809504c1492e7a683faa4931d243a85247809202c2922c2ab13e9490e2f4860892f725ec2e8891aa4831a0c2fd858905270a4c304523f972614245a3523d8c9e152c317523b8a462e0a91ccb930a1625da91bccf30605479e8f38111061148d628c92349eab0c4c7aa523581560e5c224523386120c1414d8252a463177c28c9016a45f2d042848b8ca45b166c4d3522b8a462df2914c36d094d489e7498654a44b18c48675223855627c2910c5c90b9a245a90fc321060548764bb8511168d486e230860aa4332b0c2888936a42f144447f5215968214444b84d438c9e350a909c51308f64846029804f094d407e78b8163203d483e1898ea0a41b0aac750520b862642fa8e5cb5f0a122ca279bc5eb23963cdc85952098bba4742903c64d0c5d45262f09148a40b2d6c2858956a407181c654860aa153172485490fea403472c79b91f2a3ff17443b051f78a1e47da78cc51d1e313d0e2598f42a3fb141c5c851fb8b9e47e61ba8f64a3ef141c4b351f5847a0c228f9c5eb0c8219f28f8c4771ec9411e1ba9046a3df0c2c86a51ed86161eaa8f5c59d13cd47a6283850d1671479e18491a702ed47962308606a3c717a430551db847a3fea17dd0810636193417d91da8edf1dbc3c8500d83ae) (ReplayFast.packedGroup 6 0x14dc31c8e950b3a3b7c0b781630a361d943a7909906da129c23989e713be3a342769267139112d617d8639096a2da43dd88eb099a3c343c9873d16f62e441eb837523f22d123ddc4b514be17445b482fb0c661eec26688ea8f77297c573830b16d2433c5bd91fc896b0bec31c87bb09693fee52184cd11251eee8f8873b93aa15762668882896b0bec2ae84b50c7246cc4ea873b23f227222aec2fb0aba172431c8633096a1eec282851d21aa4b0c965873b061628e23ddc4b505f615742e486390c663c343c987650e9e46cc76f909902c60db43dd89d50a0e433c185898a8f772b4494392ca896b0bec2ae863909691e0e2918a4c8c07148c80f455d8c7205bc28b830506120c4411e8ffa896b46cc4f343a980a60e84018821285f7080c17d812f1dbe05bc5c9851b174a14dc433920124de2e0c91d8643075212ec25484a306da014c2ae8e7d0ec607ec742918d06050ea61018edf02de2e4c0b18603247e47e457482fb025e3b7c0b7820302c62e4c5d292010c0648fc3378b830c8611e491d851b0a6e2984319802513ee1eec155862b0c5a1bcc2ef87670e921e0c84c8e49096a0db45d183a90892162c0558f8e9d13190c09b902f0e971d2c25b460385f6146c0978203174a14dc53092010c662e0c91d84790c86180c87e8e8909ce2ba43a88cf90f060b3c556501f8f261e443a78e85203e139a8d9c5c9236547c629b85c923e145ae31c916a9ff73c343c987910ef23a147fd8f170806148427f526988f64ac28bcc30b253d35062e491788f77129c1b680532132084c3b181fb1d823a141818637231913a632285370c66101492784e906da1d443aa84a70f7611cc23e86810f0610841678d40a49f426420287630e9a13a2744c63306163a2434687550ece139c84c8473245147c62ce8e949aa30c94151829f0b110bee0128203173e47c41018ba505f62dec76f816323f22d1c94a92691aa10bee1018ba514c248048f8863315d20c2c927928317260bec74487a90a3a1d543b48edf2132058c1b692879ff2499e20185df087d49762ef8448a49f080c5308ae9061648040b7830506120c4411e89f705564a1c19752498de21c2a67ccddb19f148062e885c914d533e684082f719e633e28fcc6871e0d47c61018b6aa3a73dbc23549998b3a2662868d0d10cb546f62c7859d13e546ce2ce9178a2f717442e48a48a2f31954868ce9321a10bee5d28a6115d20bec5a3506b899a12fc46b479f85fe0b223abc52308f204dc301d24909cd080e01282030c061d5c5b2812f05fa0b223abcb7b040600945c68507040600945c686030d0a0bf476f8b7d0592058c0c7906b21f9180e01282030eae180c8cd8b648c07080c012875716f62e3452d8ae30616180a3abc203004a4ae45a08a5b173a2a9c8bd8b650f3e2e34284840515c60c2c2e692c902c62df430a8479047a3a344f883030eae0aac18891788f3f080c0128aa722f61e7c5b2517b8406009452d8ae3173a2dec5c6922322f5466e17c92bc8c07141c31a8203004a2e7452d85cd0c062df28bdc30b0b9a18d4283920ea20f0c4c197479f82de4b22301d1070622466a101c2030c061a1417e8edf17020b240b1816f025e063c5c88b69069a47f418890fc8c07080c4758a5f0ba218cc573830b25722d145bd8b910a121e8c3a6860316d24b245c0816308f2148c27346038c660c2c2e885090d1a1cfc3b0870b08ee0dd48f8848d023a056c16490f105f22aaa17dc30b23a5080e95c8b7b04060bec342802505fa3b7c96082c902c604bc0cb818f23d219e41a8834d0c060c443cf8eb31fd612ec8bd90fd165e1cec5a9517b96f22a7c59c88df16b62e3c09b83750bd634da87ec64308f2148c85186809ebf10148ce4ddb805a499a101cb7b0b9218cc95c8ddb0cee19d4282851b259e4a441858e8923f21d54101864d05f246f41644203861649740b190670406036c06480dd0c96180416086089bb74ae45bd90fd259204bc0b1816b02d20b240a282f922f6376c5288a3914162934202852309da3d7c8174ddb861648048d9924f259a14241558ddb165d46ce18585c90c663a243d487550ed242641b684a708e63a348d95201861617243198b3925aa279c15586f31d420cbc3b3870b21321bc421990f2a2f714a42e48ad915aa2b0c4558a710a46101409b92011a822b9420f8edb08420dac230917aa1fb4ae45bd802525224aec87e529194a228e49688a42a1fb2dec95c92cf23d217243198e8906161d5482c91f924ba058c87e8304a4bb47a43d18e8524ba4b4c9489185205d4b4e9698b52a3f347a45bc8b5b11be2ce423a84c123f14b3e9678ad0a577193488382f90646080c164816b009e4aea96ac313153d4b4e291902ea5a3293444984c10e754b3e56a92cb098222aa966c9c90a12279a965cad90e762b0a964c51b025e49aa79ec0931e794b1e15589d4a58b0c2c50552c394860c2c56852c1a11e051c0169232a57f0aac12f52bd825e0b2279ac30b1e6a43c295dc1451f1e0bca793c6830c9a3c9a95cc51d25654ade1b6855ca56b071c1825155a2aa16aa959c5df20b116ae29b85aaa17b42f491952b18a2e05bc80c850124a649da761cec321fd31b63d4853718d94abe10d8572a50f1c2c378825ea493492425b51db95b60c2c52946c38d861c325a5c16f24d51cee202837507ae)) (q (ReplayFast.packedGroup 6 0x3c8e58885971379342e06d8f3a96f7446c7df4757833a146c2828675026a17743ab85411d5213746858311052a0b0406280c70192472496982c91bee04740928145231a3fbc2f485f3215615943c3836d24ea2c545bd8f230e7a123c942518d8a3649d426e813502f20d746ba8e17184a38ac64f918d1a494b4e2a0851d0a2e0b1c17081a30c5e0c049764d0b8a3613740ce85170a0a1d5c754813502f20c0c04881fb05220b0406380c9019a14bc969830502d6065c0199275028a2f3c6858fef0be642ac97ac787116d342e93a84dd06ba4b6468552f386262a12969c5410bba40fe02985649f570334160419d8d0e17747ec819c8f8b00fc7d5419d8d0e177433c87c50326067481f82c89df32f3c96c47c5841a1f12685ccb1189a39547ba8e6e8f8b49d428287570a82147409a85dd09ba084403f8d0b0d6e3fbc2f985f50f8a065c8e3903325a51f16048868703460b240b4816b06020bdc77c801102962f3c3e24d0b8a8214742ee905499830d740194bcf9a16333c5e7815319814bc64ea821b16cd068609d800d0e4504d609a86870bba405c0d0819905920c1419b86109a174bbc5f181591a154bbe0a6814f17e94bb631685dd0b7e1adc2fa92eb86d2106a94bc2f305de4a060e88144a47f2984185923e826b04d493bc5dd0aca08342a08024a47f47a45a38b1516d62e4c2e99296a21f17a4392505786164a027e0cc251bc608c46d64fbb8bd216fa5c5c64317153d5e14f82289cc749dc2804e45854618026ffd11b0c15278631890da8fcf17747e043cb9b2239141968df885d70f2c61f413fa536140209ac135070e0e5428d808d041a4304063812f027e3a7a10ec127027f05ac9354135a0ae04d409f826d004a17cc7f7413f8bba415c02686b7004a02bc139839f2066182c84a8fba826b415c2ee910f011a083401285411fde17d42fb85c3218a37fc7b68675026a0b24092819503361374182813f077a3a7c3c3881e827f443c1c283612182472416582eb24ea34946128de31b5a08746ba41359eda009482b8fef009a0b1c09a839f014a49d41de910f09ba1e1c046926b02d203843f3813e826b431482b80251fde17a4026910f06b60e141af836121824a4c92280c901f6058c29784dd026a194209fcdfb137a2adc1558a2a826b1e1c16582e724ea04d473189e1027e301411b8d9e9cc7398c6a384b3160937de6fb8e9e9bff18447bd8f789bef04941644de785e6373608b862e9b430f441f58c2098a704940194c158c623d5a447c88f1bcd304e300860a93c3314c4f0413f846604fa4f0c9e5137616544f0413f846a30546098bd9178a15b4084813e98a7148c4f34c1997ce12cc6214c079a4212cc6fb413598a6301c63889ef13ca48fc09a4c079832368411b8c06983308cc11a8c1898a7314c6a48d971bfe08746e652e9854208a2425c63910954b9e233860a98e318e463852e58c3a1222931cdaf184e3794693821d1aed379e9318b6a904712241eb847516f120866148de7046236c23f3c7e71042165c41152e38a3639f4019812709454b86290914aa1bf02bc86f52df95d22b442648ab6a5bb462c54c52db96a6148c5ad52d991be4b5e29188d6a5a7194431752d18c9a0bba967c1130c5d0bee31c82fa98234aec6cd823518213fb628e8feca59b07c40d152cb8fe6165c42d4ee784363b9a964c9f704362e8a961c0a3034d4b0624184fca57708cc11b8bfca297452c8ad4fbb86120c0c0b487b2914b0c747dd44bd914a4aec26584bd114d22965668ab3098a229294ad295097e4a5426688a6a577228c2608ab4a53f118c1ff5295959a131c452488f911e1324266888a911f289c267888ea5230dcc761528788ee141c25b526fa0060c0a933c3ff235a3ab2922c16f0a012e2e3208b8aa393032c0648324a3230d6c1df518d82a63dd286ac5370b513cf62308f3ca19f094c18150a3825e1e7a2d2c5230b493bc631c91b2976304dc6924b7b8c721ed48e44ad38c9e161a33ec47708ea2b4a2d2c4791de112de5d887a285f7190c3228a9c859f0bf41a642038d561cca09ac6430a4611e4851867c804b009410182fb173e39dc17d802516f62e341018b9f1dbe058c31c8f0d0f261e445be8e85173a296c2e6877924b62e6c3a3874f0c7218c423c852309da12dc340915b0b4a0c443138303059e33cc09a8aa69d8b146c25147578eae0bec0128203173e39de47384c716f9376e5cf8d3da39a2d9267cc30b0556483a3abc02505f6080c5cf863916f62e345ce8a5b0b9a18c476f90cf02c60c2c5718cf9154e239c3ab8b7c8de72a3c2838a9e89d3152469e44b58bbe0e2421f41358c9e04d217dc2fb0c7212d428d84e914be04bc2e88edf02de2e443798ae719f22aac47589f50b3a3a547b086210f261e443b2874722820db425484bb1702148c77846f3825e174428d830b0de612ec254919106da2c4c1c489f5168a16742848ec48de70c2c097851b1e1a1e5492286f28f7748f401941358e8e3a1423c8523096e1a0409a8e7689d314dc2e484b50a360bec31c8ddb025e3b7c74a816302d205bc2ce87bb19f2052c4cf89e724624b344e4852913be148c27447bb85f612d409785c90a6e18e474a859d0b363b7c0b7851b0c661eec3c98f0d097612a41b69099135a262c4de876906160e2496687a88f770bec25a812f0b92) (ReplayFast.packedGroup 6 0x5d420d535d8122024c35b535b92ea142c5c853598592013c95753579f120d42749ce930ab54d5675388169d1703c47454ec38b923b0a9a9c63f201d4d462648b64a69f1334474534d8bf61822957c24b04a2084a323c647255d4d2e8728e3f0c114d268c3841ca68f070c7c25345848e0c227d2c01d1f494d0e28c8395094142be23390ae9e73105479c5253839e494a97fc51d0a2e2ce23a5c6430e961a02890c357081644841bc404180824bfa9a0c05109412b262a38ac8a67f044408984fca67b146c2534ccf8be63fca3a4ce030ada368a25cc0e500e50b5e382874905ae189425c4cc78c6a143c3b04c5f98be331c0be8ccea67708c46415339846e01d2665cccb02be054c692402b80560e8299bc0370131493e284924ea66b042c09d53338216059a998c45f09ee4462997c4df02ed4cb61ac8453075d4cae01b8070a5f7006c9954bc5805e006c2ec85d707411fce3f992fb17894cae01783a0a65317942b2532781ea078a0ffc1ff0532089a0a5c10f1ec6052a930ce4f008a032c75641a5a4c207140d2532381fe07c298ec149028e032400d807ca62f11741b183c2a5973e3c8dfc2f7009e0b223e5c5d70f9545fe2c78574a2c310547fb5151821e051a872c2a10459436e0e881489f3b1334794c50f24d91afe07786bf00e51a463488cf09ab7112c2364d4b8a2e4162363c6c7091d346618691be9a2b04bc8264d138a32112265dc5470b0d32e63ba87b898db17a48a44c1985ee0b22603c20d108d2d2e15d88678d0e0d3a430c6310a220c3486d485b80a62c0a42ac63318d921262f09016908712fc02ac055203920e62b7856b1c3d1a3e322868f1e1d20ae5d585cf16a1093e12782430049207e07b846c8d5f06540bb42e580ae1aba115c3c323da00c4172822a902f114c1ac83ac901b06d47ce433f867e19e23f9c15902a632ea3e5c5410b7d1f0e2898d5a85a336b41688e088f7f151c805461f9a4e2124613458d9c1e15bc70145258a2e2d2a158c5b90839035e188916a81ab417401240658bd231c2030c38f2289008e0a7814d17f100463f9802310ce4394011886710861a0c06a806500c2017c4068011102e035c33291610f9604dc1588d191aa20c4c697823517b90ac6031806100be2f5c6818159058e32e206bc011102e2034011886710861f0c06b80d500ca018c030864b064a34641898db70966344a008c80d0046219c008881f10861a0c3e1806500c601843e581370a4a3c6c8028d19056212ac68a45258046219c421880d0f9604dc341883909823ca4158c02310ce018c030864b1a32344432f8d1683c312cc3c640d98b921d9483e40238046216c31d92cb22fe008c965885b0c76195c3c88e850e7a004440f80d901ae01940308843056221540f0854110c218042f591f31a9612cc73442b190861d94008881f00464b2c42d86530a6a14941b682b10fbe4c5c1c4882a8a4b004440f806500be0fea158c5350e7a1d94008881f06da187c3ef866b105644bc1c4883883c3210c032805f228a45441b6838f105620e42c6850d225d008e032805f0022008c40f859d263a215441c853f228a45440f0884306da20ac80e850d00ab1e4c39e912e80471efc06b806500c6018402f8055004616242f485f322961c9418881c1264620341898319102e0c0c42182530a4a306412a82bb0562301a992c303047a16aa991c06300c24c8632782f4a63f0c44803500b8bb6402a98ec59d10aa4c6e2ee9319871e43e298bc58d10cd4bb62c092e89ad711346b552458a2e4bb2564c5d515913fb60578feca1ab172486a52058a2e49122d5c5c90b5512d628c84b4a3ef47dc90253158d06431a87fc5c921fd43ee2ec90faa50b145c94250658a264192221c10f21491106221867708813a2e1ef803b00e11e360a98d6b07a61af43c68013000a3a2a85cc08721714c4e0228f12a3ff18cc8ff53118c661d82987c5090d194c360288ee302654c2e2a483baa01f403c32b50af852e42ba7a7cf4f0c0d4c266708c25029e3492349c6930cb5111e0468093088d4c1e04780930a010bae7258c3905d6313a730ce731cc20f64626530588aa138c8a7530385c218ba980c62b02354bfe07c80b4a5fb150c1c38564a5f705640a68bd8971718e45c5457f8afe18ba97cc64f0b1549f693e8aac826b083409a421d8a360874019516d819645b291fd23b1725457e0e381a2985f00cc0b58304833b0c140e39066826b04d493a819c97ef0b9c317475797ee2fb46178bc6873f181c5bd8610833b0e7c09ac19d0eae04d409781a90356070c8af8757026a04bc8c78fdb103a3a7a8c7c38708fa129a564c5f30b7d206e2e985cd15910e7e012881b231e0e7a7ddc23d1f750e7e3cb8135033a1d5c108881d0bba150474f8565070a0e7c1ae835f248a48fc5744cc196d614345a3481b90360092581c0931981206e3ab81350bba15042b2836d042240743c9873d103a206c7f785e918e21114290839f1e720d6c8f484dd00fe1e1c96d83d7091211d4581481b8a8215941b6809320aa0d7420a881b1d3d20760b581250351206e40d801107ae207297bc0c501a20b02976c12502da06a2969c62b24ad4b0675f8588a50b05b49604fab81be3eaa8c6c291052e16fa3abc6750bba18443ab819d0206342c0f84fbf808e01fa3abc7570cea0e9a79dd2850992)))) (q (q (q (ReplayFast.packedGroup 6 0x170c2328ed89e27013c789536b81ce4daa99ac1b726693db61398f6c88ab11542138cf704061e9299bc257266d4a06087928089df073c088819709dd3af627b8ebca89b0a742dc9002837305540dc544b8bf20ee48e75449825a049c2745447853e08b2a22c51701a9510e2f08fd8a8833c7ca1fc62b2009467e2f1839525fa45143168545267a40548cf42d58e0a0b528bec687057e0e9a150c64b22fa44ac1508e4ea87b028c0824fa188023e841ff543b8bbe4532811c6352045411e2869046a69f18d49a751478c62451aa1cc713220d50de29a86469763131c5d85435861e1a32a19c395179950c62cc821b1b894fb623d92131f454dd634393eca1db4dd460e4d2b9af634ac0a98c2a8d2714e487641b3836a06cc3494e91861e025c2888e9104c950be28b816f252550b62a0813528570e2c8a24f779eee2be446784c516a550a617882f3053e0802a13c505256550966b18d1102a62ff2a11c1ff06060c2414f81cd0649508629a87de8e131c2416a541f8ee6191aa0ec44d08d94376299861b21ba16faa0dcef710cd50667cc8fb0a79b1a1c830478d889a1e327f3c1b103c518163028fe6a523172494850fb8a824f3c87d81fb009609b49e642cf8d0a0b3a6ecc30f061a287261acc37085230d2698cc611a610dbe6ec836f13950dc67eb83ba86df0dc46ec836f137d505e095812509d137666ec83708f4f11343d354158892145421184409eb30f8c4068f592761427e22a909ea827013c02581a89f173e2c72283028f7742543dd54118bc24532a07c11102ed503608881c302ed502e07d80b3809202caa04cfd7077d501e24184811d3d50162e985cf14a545662ec9158a80700b400d8212a803011403f436b86d610829ffc51925654ff62e785c9167d21562e48854a7f717546678ac91d4616ea804c6870bc240227dbc5f71f6d1f7e1ba87dea7f317642f9937d27ef19d422453f583ba0cc438985110ce144360ee910ca7e718742879022a69f143c08f9022a0d72f2c83584cd16a54c269a78b66a15b024c22f90aca0d72f2c5c14cbda0d623b25e3d309178e32f40ae8bda978f055c0a88bc6a0d741ac46753f1a5d216fa9f7c0db04514fb615d834aa2ff118c7f04ccb999645fa397c30f0ba61cba8e2c30f0ba6025c28891c4a7d70e3c252862d2289180e23c8602a7d316744ef53e78626415a9f2c62b025e4cf49f1c36d0abd4f86188884aa7bf092c56453dd954e16744cf53db88ea0dd42868488a7b30c2c8ff53d79f1218429eac01b024a4a4a9e9c5db0496170a19dc2e106760c929e8c0330a9e09449e7c4151f8d4f3605880cb1dd6094a9e5c9770a1e2daa78cc0331cfa0e0c99e40c7818e3c6442d8444a79317642f38024a5074a0c5b553c78cea19cc21f52878c6a4a1a86fc5e721bd4eee31482ee9fa3113c0e087229edb03f402580b51ea6147480b8f6c8d5f0444357472981e64eea367c0431fa11a9e22780eb0852138c0b386cf0d9a1ca435384090012026a9e2c6750355457e0e6915e9f9b03d47e641e181da07829e1c40f278317647f953bf86b60eea277c4ef02ed3e0e01d83df1f0544c614891308403080411453bd83f2425a023c0471d594eee1418f4aa773118414b939e9e8b11341e38f44a16f06d485b53b788ce14c29dac1190b0516d62da8423083a145427e45838af6160c317457f8af215fa76aced527313a960da8ea4a76711441478f4a97ef045c5fb53b181da4ebe0af8070a75b1ce43d053ab83f6099c1294fb9878e3ee29d4c6770c214e9e25983b0a74b03c417243c388ca0f0a9d1c1031f21018e031862f06c2045c73e8484a743112c1ab840a83431cd439886bb03414e7e02f810101c14e760d982810e45425e1b09096a737071c62352b583864ad29ccc0f708dd4e5e2dc8600800f022c2258006a72b0b249c9c04f02654e4644a938f8ba62312446c5cf11194e362668b64a2ff35d45f681571a0d33d629a917e996f055c0ae815f196d33ae7fd8a6098bb147421f4c5998b233aa62dcc5b19ea10ac62e4c5b885a109c62d4f8381e23e0c6ad5121884e448299dc0eb0852112c8e98098a5db1194976858100620f0a1e7c44d079e11ba1d2c0530749356e2138d5aa26b05cc1824cbb8c9632562f98cba98f738fc0ff8ac8977b0c240e68302976b2ef463d8bb504662eca63dc235046e31ea5decc9526762ef2410cc11104135866b0913517f1334e4418bc3935a077447f47e38fc62f0c5e9823119b12f0e6698233178525569c689550996250a9c6c4c5098225029c5c5d304c54e265638097127546362ea918d0bee18229c3c6830baa181c2fa9385a4a614c20c2c18521e5242e185830d12154e0e1e983c7187502060808080a70311d425f848aa6ff178c9bf4c5f88ee047c24546eb8dd6317a3edc7db0a1e20ea9bfc519072a111a427c82f0a12213a9bec5df0c0d334e11a823719a54dee17e90c8a6f304dc68453778bce3a729bacd6d02a6348a090c3d902414dce046808f0346033c06281f098eb02340488c74a6e311e4273536f9952181a9b6c09301223ec29b5c17d03c53e3602e80eb1f194ade2398621256e4cf29b4c5e30ac94d9e2f09058a44f172c2888760a1ff489c87f5365926e142c56c5363848e0c0a9b0c03302ea0c1272dce5b04f14d7e2a0802f0496402c35b830908c2) (ReplayFast.packedGroup 6 0x3fca616cd2d185a054c6be54cf89360b22a66caf5043626daa64d4432991532e0298e7ca993146ca4454c78b2e2c5aa62c5d124d9530e3b187770b55530673e84a295e325142888af0a97f129ca3cc47f08fa4bee1058fdb840a00ca709d2fb212d32660e2814897773f6c5dccbb90852109c64c4bb99c2610b464d4bb7976e2eec213842d17713f6e64e8e230856385278cc51b015e06a40b58fdb0416081478c41a5a0fe06929ded40302ed1ba672482ab0eda1ba4a3c401180224ef2777c0111ddd34c60088d3088b3004422c526180224982241c01109053c4e0088f129db3004476c52a580224a92a24c0112891467e008919ea8330044a0c54078022501a856c011215913a600884e8a82f0044a0b47bb80221eeaa0dc01128353ede0088fb6a12f004484b485b8022216a78cc0111e314d860089360a027004480950af802242ba617c011185d0876008821c960700445814df7802237da452c01111494b8e00892e29a8700446a14f9380223e4a87ac01121e942c600890b09f0f00447c34eb780223ada77bc0111ded3ae60088eb89d3f004474f40e180220382019c011006539f60088e7c9d03004474054bd8ee2191aa5dc30d03ba0cd2a5cd07f05e14fd618693f49ffb3e648054a138c7a12fc7fe490b921624b41878a12a96f173c2e48af6a96b143c4a254b385be436aa58c1dd08794936227846a9ecb3d9430e926ca25b411c8964fed815e3fb40d48403249952be2e885c9146152b631f8f66938316742c789c0a95700442a084151f8e0944a55848307321f9aa55c011082a15047e38251294e3bac1cc838526c14f461cb93d0a94f00448b08175205210542ea83012832170475b80a1042d406612883029753145c008816f294e40640958ba8a953145420a93cf060213faa53c16f1e72504c8189292a7a300441d0916102ea4f42a52c62f1f3300447cc54a18416528230bc7df0c2e4f6aa51c5d91e11528600890492032091c24141e98386063c0f4549f85ba07faa4ec3831e39526e19e939a876712cc1d94c53802204ac6294ad384462b4a6e6c10f028930d66e68144976f30d45db549986aa0ddaa4bc475204508fe290823ea92b1a1c1d354938462346aa48c6872085523e35e8d6aa91b07ac1a7548b9b46307411a8e0ca913418401254878bbe405aa42c2c7179d520e17e87aea903164c8b150418a264102a3fc71320ad2ed66b08181176951f62e4925aa8f7137c20d5339816a068a961cbd502a22f026fac12f28ed1a4625f86910a1e37d2954c4d707f10b461688d249cbb456431690289beb12fc8974c4383ce4b0a5d4c4831637094418449ff80a24aa24e1c47b1d0516462c889c31752167c58f49c38b32164c58d4591938627f42c889fe8f8f310c62587c71cb9310e6fa9339188533be2f183950a3233ba837c38f09a2198c339867520dd51e62c98e78a8ef146c25450278c5218ac2689026a8eb143c08f9380a8e710a43c441e19c6e387c22b8e1f1af238bc69481e1185151c64b3946f8a46258a02fc05f28013a3e3f392ae98df02140458c6e88b3023c7479261281d0ec622c83b0a8db18cc31a8b70813b112c214846b1ede0272a35c65319794ef673e84a6997b41ac65e4f498112017422c8f48a76b11e456752618c5e120e24184810065017e9308f2700bd34fe1b490949a630edc9da803298c731846988d3f18c5017e0228ead019642ec06293bd03f2017ca35858107ee15fc73e84d69a7f10b469f546b9f12182a9dec0451d5a032c85d8f8928d649840228ead0196017c3cb90bb0c9e4ef4a36862f02320b247a08304a8db49840228ead019642ec3278f890f2e017c9de92cf28d715e4305546986260c3421e546788a211ba6a6c10f1ec60512681d3d308c2402a680cd01035e06dc6814d019a9a34027dcc5db0a9e09242df4f9784963e5a7b3c6311ecd0ac623082b0823705d4241811a87673ee41d98fe89ddf02447774ecd810e3b3299ac4ad26693d1e22580f5216e3d1a35fc27f01de3b5c35f4b2995ea2ca41b98b48800f08d41f580069d0f39fc743918aa8cb38e441c8db080df00e4076815900dd3d2e044827d1e95205e9328b148df7114c37d8816a403092c3e54be1888a2f8421f4a3f947e2d342e98a66947f17442e78a3e9757480453385cd1755518e2e885cf1471518620a93c08e131c241984ec38c663b0aa2dd45b0f25517e2f9937c805725142858b0a80330064015545d8c76165c32b522d88c2106a5dfc155177d3dae7b58f60957348b42ce85a1157148b691689aea54b081c952545b8e7a432a859ce852165343666880231a195166568850f126d45c65b285c916d10a2e8b88ae6850f0a2c1438d98a8af2b9c4ba81dd11d54e9e28c8f04a6d706bc9b550478b9e411a62fc50718bd1a4e32086929eb300ec7ac538388ae4e9a1e7c0f5079d4dce17e9372a6730f449c14cf58c7633d2969c0ef2671207e228881ea29f18b496950b5846242d2229c453229d515621393a09f7311347dc4f1184da3c429dcc09327714cae072932a897300dc25c51d18bbe4742808c5132021502e0cd940aa81b063ca064ccf8baa333a989c05f262545562e49154a8a7192c2c352d389024b4a2d2c6430b4942fe2e790bea5df054497752798a2a49e24fcc59b13f1514675f8444a89f1a1c7bd4ed98b7a)) (q (ReplayFast.packedGroup 6 0x110c17649f98b2e2e6a4e1d3090b2e163c9c68884938327e44e089f9298e26fa2bfcb09137646cc5834007800e0c6c327900905ee4b2c177457b85ee4dd21e5c6870f2e3bdc9a680e0865314344e442dd81923b920a0c5d50be6181a03bc64f05de0bc411281412209001e03b82dd000e1e5c098812909d2193c194400785ba01dc3278007065335a4294400785ba01dc003862d07960e2419443cb894e144c294432985ba14a43cb80770c5a001c1c88d4305ba151c2a4929b0a2605d428042dd8c9e01dc3cb82dd026204a42748d69065204bc18891e70b6a18e41238ad30bd2212c33f87b517ea32a4263887f11ce224c28594d285bb0ca432782dd15923254a4f82c885bb0b743cb807706520c441e5832328f215e676f8025138513c6a78860a85bb0b743cb800700ee0ca42bc864f07220e249fd862f08fe39f4191820503f600948d542dd8f2e001c03b83290af20c44327862d0a8e0f2c1c484f105b90f2e25284a7097619dc33a94f10c0d0b76194800700ee0b2416e879704d218b4188857b157215dc1e5457b89760fbca7885888af311ec3e18513094e0e446a1907f02350ca603b864f065215e42bd84950c5d15ee32780770af235a4003857b0bbe146425a8389089201e41fd8edb1e222b222bdc64f00ee15e400383290f2e18bc2488493297e15ec305857f00be4bb41fd457b8c9e01dc6b493fb1a1630d491b93208af301dc2a580070afe15e42bd860b1a62543c1094d31872201141fd43298c9e01dc00383290f2e18bc6be8d311cf935f61c8804508010ca6003864f065253da6b4c47b0c5d34c611194f69953277c2ce8b7c98f323fc2ce897097eb47ac5c64af1a32a2e4255cc3ff0946040433b91728b0b0e442c284008b6b39f48494585808612922c1c30d244d13c62fc83b909e20dac2c244f18bf20ee423440a1814227542ce8b6481af4b6c8ad40a1a39a12fc9f44077800e193c32984d700ee17e41dc8ad70652161203bc65309ae001c050807725da017c1ff40778652088c112864f0f2e161430583b701ae2b248059359293e0b0418280771a61035e31784f105ba542c06b44f1860a0c0c08c8cf3090a05cc7c340a18ca632f405084f080ef1e5c00e801b00ee425c200457f8c9e53da278c65309ae001c1e5c64f0b0e152c316860b192a1e5ca7b83230642542c9cf8f87080242f49de8175212d0ca62bd857907fe46b418bcedd0c150c5675a8ef884d30c84a8340d785924b3c9ca40a18bd2193c9f094f680d741fc182406585be3df40a24007800e194c26d926504d21484032864f0f2e0284112822301ae033406e84630c161614654806b0cea3ae2134d2650ca6136c00382690bd231c4a89847b0f864044289923d26823e4a134d2650ca6136c003864f0f2e0284112822301ae447c1348585289201aca8685132a263642134c0cd0f2e160c3058e7d04160b0206bc2230c9e1e5ca8a806b06e21612035c62d0a9201aa050c7970b0e480c316854b0a9219d4035d4fd0945001e003864f0bf20dc42f484c918e2212c2909513062201ac2bf80a109e20c12050c0070bf2193c1b884c90bd231c4290951310960c44035857f044618e42f985fb0ca6134c240831115721e5ca8b8315226a0c14302867303da543407084f90142360c6b4832915e101ae32792f9229e425417a907f0b6a140a003c65309a613243278797000e148498582250446035c066846308be447c358860b0b0a1e1c160862d0a920954294916b06220c0c902936104d2543401a8bf51b12363463c88b7137a01ac04e40d7a70a001ea8a8ab90992193c0038d7d062e447488f865309a613243cb80252942544c719916b1b22035c16e826707950c5e26480071afa088c327879706e216142a38549282e0b2416e8315804a082c61740079572194c26984c90c9e159c2c485871d7e20fc31684fb06e2544c88f8e6f22d637247358c4d1b2203d418b8315000d545e82e9236a9fb04c4a7e54b78a62073c2804af195e249b4579caf3296e2c62a24c51b0c5a512425155158cee19d430340d781ae0c0aa89cb0b2a2316842cd89f08143145410b84fb0142120aa5cd4b906094c2e2c4858708c64c2aa87c26706051326264950f0b3a2c1c25f8afaaa1f26ec25f89b8a40716241b880df019a480a6cacc53059135f632984dd03da54346ba8d951b220b746be550d99a616742d08b0eaa170c8c7c38024aa13500c9ca550786460382579d4b70b962bca9a0d34109455416587859d137913262d0859b0992275aa81c6770cea18226fec8ad0b36228a1e5c1d7065a0f2c33d8dfca2773c4c25348b5916a166c46c4ad78bf20ee42c44ab595ae166c55a511d8baa4472806d00d2275540631e926d0aaa210a8c0c31b2302471a748c5d31d2153fe2858602a9fb04a401954fb88ea4d3a84ad14f212953e6287850712d153de182907f05e953d611192f8a9e7049c01954f18bd2212aa77c4e924c153b624187baa9d7043c37554e9821e0bcaa73cde7252d53962878970a9c70c3466354e18592537e0888132a9bb104c9e350dd86224372a6dc41927a535f633d8d7ca9b3229418154d7841640c40b58ffc83ab05bc81594a103aa419aa6ac20b006552d6a5a8af8a9a70c3c8ff4b0b9616148c58254d1815e14740d352c183fe4b027f6c51d1fd944762fe911d08ba) (ReplayFast.packedGroup 6 0x17e47d5860a8687166c5e6836d099214fc85e8653026a16843188343099e0f9c44988c3086e23fa1a1c59b09922f341cd85dd25fa1e5c1048d5f29fa39f41648eb51cde1a1c5e685dd0a7e0d3c1a1862f093222d22cdc007099222142cd890b8ca6428a2cdc8850b3646642cd89711216166c0038aa712e22b8c8d091089217245c47dc30f143d221601284c90d0e166c2d0898d14fe27ec48088850b9a18fc18784cf24da142c28889e92876272a2bfc6390cfd1326264820d0ca649d4264857f11f6194c09a8e330c723c343ce8713144e242c2d08940944f001c4ea85a1156629ec51389818556441a47dc65324ea13242bf8bcd06da194c09a89810cde242c2d0894111f526062648639179a0db4329813513023c342d08793296a456c39e912f1452173458449818992194c5e6836d026a278c31c90251301278e28788fe93033d9489789870b9a278a4a1c3031dbe07346a84941861e0c344c0457f8992194c09a85dd0afe2ad44a18aff144e25042e6830f202e141493a9224956b083426449438d0e13242ee86070bd217ec8018303062249cc425457f899217743438bcd0ca6001c6af82090afe250c8824a2d82ee284e06d8947863e49ba4a1c4d3116924b62878926916b1e1c2be86068aff3cac9a68226899313242bf8b0f0afe16844f8457f8b3a166c4dc8797000e15fc2cd859d128e265431c8f0d0f223a1445a81d5161640bc55b48b58b363c343c9873d125a22d44a2830d0a1e540245ac59b116a2c244a185c9061a3e72496cab5125a51d46fe4947a01215fe31c857f14262bec5168b190b9a3ca401289469e530c3c7944a138b4227c42bfc59b0b3a52bc01286390c62260c4dc857f11ea143c5099434a2b752d49364a7f800e26842d08a7e89d313a42c3514f821e1e3a77cc5611df144ee521850714a10e161c29368a257012c02781aaa20b14fc895835b24ad3e4e2ee942b0716150c7c950bd872a4da2774c54308fa3ba284ac48309f53b665a1850d16cd350e76d83f68dd71bac6f149c5938a144447c4c718a1a23da2f2c5e525491f06314862d2852043c0a280db03a242f2375c2371849123e5dd89b685cf006c1cd82e6873f142c2888b3c85e70a4430442e7a5fa1e5c2b2862d0c5244ea06bc761244e4a2a031c1272679001e03180070bba1e5c37580d7071e018497e8ed90fce18b42a2820d29fa129c33a839e81af1bac329800700c60bcc3cb9105229e1f9c108820d04120e0487a84d701ae314c8ca919f02d6068a06bc653000e018c3759105229e1e5c2a084d704121f9c87a820d0422157417981ed016e035c08b916b0c5e0b9c6ba915b19a5035e003914f0ca6018c17986eb0f2e150426b863904121f9c87a836d0aba42542ee91b3091e0c8c08d8d431f123c3430587930f2217a439e8e8501ad123e8d98007229e194c03182f30dd617742a08209235a1e5c26b86390fce43d41b6855d212a0bd49808f0d0f261e4439e8e8502e205d46a18f890c1617a406bcc710f82035c96c847507ae123c08f8960a367001c8a7865300c61bac2ee8541041246b426b855d058e0bb418883231a863e242784d438f2e3e841ff80cd1a8546b686293f0a33f01e405a80cd1f41465688f8eaf1f4144a61298291225145ae83f94eaa29f001c1068025000e018c375820d0ca64414179855d212a453c6ec88ff22b7165c4b9514fa512489288ec797223944162ee879722fa46fc10484d7220a447687a90130ac94416343802f0526499a87cc5f52231425684a83290a1a165c5a142938786181a114c22925d20a4a2aed3090b2e157484a50bd8a8a08a49dd509596ce165c4ea46eb8ca6001c03182f30f2e177487c931b0c9e14fc1b683930702083474f820924c247a43758cbd251a11cc08c93d50cea42542f487c0a12b177430346eb8c9e194c003806305e61e5c29f85dd21f20e4c104926107023a7c106900d263643bc28f949109ae32f40f6853f0c9e4a34967811702322f3c375887ea0db193c2fd82250b0d40361f8805f22551f0680e8c710f261f0496d42f3a856150c314838b0fce460c3cb85dd1d3e084410682f31f2601e46ff8401233e135a7c9c441282a3eac90d4dff81623d4c6ff42f385ee306408782f29efb25cc0ee88e8929f24642e9894e9df3124c317406380c616547914ee5a38209e276ccc1902523a7a75cc2530522184275ac341292939be3438311066e490c42548fb908623ea670cc2519c205646ba4e6b872a41b49a14e339282168447c4d91a82a36368f284409b131514a7e4d5f9d525252179c2f31e4a0bc267dd2790a6116562d083158b2a27ca031c0070bba1e5c3278bcd0a7e014c6c680070bba018c819928c80c7194c0038d89179a014c29f864f026a1e5c1ca838509a649d492b822300be49840198529259e4a34031811903da0c546c88cfb1abe334c0bd85a1128936265e680530a7e193c2ee87971b12363697e9257044616d26c4cd89179a014c2ee879720663b8c3dd4d89979a014c29f864f0f2e0e1492b822300664b3c60c491786160c3448b4041a1de010420043fd80be0ff26c1c5cf0b922d3a6bed00d2055350e98b8ed8986b1e5c6a14007800e30d400391bc9a8717847c386109a6346f461a4aeb95d6165c4d74ca98062007c1094c3593f227c25fad22b17192c1e2868b649573))) (q (q (ReplayFast.packedGroup 6 0x2d12346c0a1228d155e318868d1ece1d9c30d863d0c7e155c54d4b6f894212a423e94fc96573abc9ab4b1986da3fb2584c971061e296a194c32913a92c1e139908486cb00c41b28e808f3f052486d81c506991d162f18e6a8b072d9c287897287670ecc47b850911f90ece288850b138d0d0e44f8313115902860508b0701ad028605080d7000e194c80490a30686035c05087450bf21e5c559800701ae0d0c05085e10c2219d43cb90090416081473e8639263207b432982ff0e8a095431882c91fba4544a7e837f09420fec25d80791d5a3c3422482dd0f260ecc669859d18f22d04571858317390ece6bb8d7318e635bc6b883b31a0d1d1680480070ca61e5c1028745076e1e7a3d9c1cd0f651bae0ee9468814302841a186eb01ae429c1be9009000e194c3cb8227840a089a127c303177a0c92050c0d7041a34c41a18007014217e41dc8744844f0bfc6ca40a181ae402410685670dd605e412a8343078a001c329879703aa107c12780a10196038c15e80a3044e0bfc26b8e2b193e38946f18dad267608cc76b46bf8ca60bfa127c0070f2e082c5598205049e1afc6a89067076e05ac01946bf800e3cb4106856704aa0f143298169177a071c050826d03460b1c7b184d71b5a208461286bf1bc5093e182830302d2093c07046eb8dd6035c06480cb2012001c192865304160c1417f94e08dd7035c3758b07841a34c2375c34301ae1bac804800701ba037c1928ad715d707fc1814a69a3762e720b9c17324a613fa375c0d7041a035c53480070ca60bfc3cb80a109ae07b46ba8cd304162acc75686ea95673e1c1338bbc94d3402406b4227840a089a4e7d25320cd23662c788d8936317741c5942b218e3d4c2a1941485cf17743cb80638a3601841c782e70c5a018c8094991a2ea2e3a4a0d0f5228924b623b90cc81af009406b4917960e2d0247dc2c90266158496745459dee0d2a1e5c91711f624e2179c5df0a320e2425a8449262e492a06bc0d707960d0c17984bb0a8a34c22aecaeb0b1e16744d845458f2e177403092fd1b124faa179c0d7000e0d0c32987970aba177403092fd0a8a0bcc3cfd4fd0f3d0bce2ae834301ae01842a286290c5a177497e879729fa0b24737868706063bcc17990028abb0f2c69840d78aba035a482c94111e60c2c47840d7925a0f2c31c899123863c3406b87930f2219b43bc8e851232165c92d8941120924664e78919061624ea4e7c30d061e28824c8c92d07960d0c5348d30925b264434383cb0686270c2ee9043125a147c10882091dbe05d488e492d8d0e410c8be85dd218e1454a278607125a284c79e49c582ea48ca4c8c3cb15660d0c69885dd138a39bc181894383f644a206bd2251286165c58480d7139e174c4c84b0991ee172c4824ab38d0e0f2c1a185df218e3d3c30382bf01ba11842f48be1125a14544258311277a0c12534cf93144f012c6ff455d879615724a7cecf1c89250e4a7894301ae2d3a4e2c5dd0d0e0844104911d0592044408990170a3e181c7a7846708c2140a496c38b1ea611023a2c60b1e5616221e5c02507951326493851115090f2e1e585050686132498d8b090bbe0e2425a84491e9a0fec76d847b208204c40588fdd23b913261e583430992460c8e144c98796194c26489c50b3a2aca264c3cb0e8a24b425d866f28b22abc264492d8686289c2ce8a688993001c49684c88e8b0d0c1e58745263648c4584d2150b3a2ad690b89c88e8b1a1c1e585050ca61d144e2859d20862ace5598b2b0a222562559c50f0a1a25323a2c6870bbe3c248fb43cb800e1d141e58343179a0e4c2ee8209223a194c76f81110f3d0f2e1a1874528961774104917d16320f2a557ce7f0f3a1c4c74391d5220d2a0ea1c879c92f725ec50685c9141d25ee2e685d1155d1d163a280070ca60bfc4bd4a2d809e00ca4bdd5090e8a001c4bd82c91dbe04c46ae8303039a0c942fd860a92f71d140038d0b0592013c6ae909b06051d163a28c78928f48844bd47458e8a0c3c4c5859d14b51d163a28ab3128e48c451d8ab50c7e18c43b0926d0f6a12eca0182c7209a2a0c51683048e8b2acc4a3923114761a1c1a881d70c621eac36a82c91dbe04743a24ab38686001c5844947956a18fc4a3830f000e0d0c58486870ca633ac5098f0d16de1e448018e85156530ce19b90ce96df032c18e948c9633036c1298afa96130ae43cb8f2b20062b5c57d8ef6928f2c2451d868726fa17e486382bf0b8e3dec3cb894701c12c2655a863f014249b257fd29d1d012bee18f8302956b001c9ee4ab386062a0e18891e30cfd29fe8bd8a450b9a2dba4e2c9c50a1e31c2534c999145353945b24a279332278e4f189d493330e2425a90691a851326003899915210d0e26483431e45287e3da877724b527ee4bc85111691272e28889729287174c2e58a688b2b0c3c48144c98686165206bc6311e1a035c3c9434389920d0c1069504916b146c42448858a3604bc8c784a308fe3a7a264c4c9000e194c3cb88850bba4bf410494fd0f3e132444287970412177497e94fd0686194c34382c91d72205c7378302910b0d0ca82459b8bce3ef21a1c343041a5442090c12119da30cc1ee8c3c8933368461183d91c3510de0889066873714442858a8286870d0c2cd84c90bba4bf4003839b077610dc4a185fb200510de1dd91ce8737) (ReplayFast.packedGroup 6 0x3a7a09fc47b027e1f0a0edc23b155608ec47581db04760aa431f80a10cae1e7438994571a3225d2154c23b15cd076e0ed84cd0476242c5b4423b847622740ed823b098e2a6211dc1db014218fc11d82a90cb2150c17986c51ff617347b388cf0a1e21fa32cc2a90476076c050854305e618fc32b879d0e261334521895703ba3dcc4ea454384760092179c1db252a0aa611d81db055219643e887fb0c7e028432b87930d8a12ec318879b05e6489c3a285428f3718fc05086570f261e5436284bb0c620e3c83288930b9a52b428284a12072044c23e879b26fe3a7a3fdc7d10cb20aa411d863f03b6028444488731406173425d88a711460e3c8328a8d11511f4632c81db09762212362c30d061621c232cc1db0552196448580a10c7e1b123cdc79b244e142c460479b90fa4c3c43b46598fa20aa611d81db098e0aa432c863f097602845269265061617341c780251ece41942abc9630a162de2154c65303b6428c31f80a10cb2195c3c984c70476076c25d8a4d24ca39dc4b18a190b9a4f64285855720ca2de211dc20d0f3608ec15481db014221fc69e85c911560c34a56850f119d1f4645685370b9218fc0508e948f37083411d82a90c7e076c05088ab0d8b12ec73b85c921520db4832887f061a3d9c28588de8477076c26380a1041a18fc11d8b7c8cb3076c2638ad48a8722fc26188b285e721ec2618874855318fc050865303b6428c1068d3d0477172429b8e9483b7028432982ff0476076c4d18a751142196c3c9879d0e7a1c4c1548a0f0556415ca5d831112564af454982c9205604748658aa48553028411d865305fe0aa4050823b03b6196c3c9873d102a194c17f82c9257a047454990cb03aa2a920edc23b0ca60bfc050863f0caa1e7438981db1162221c17988970556415c1888aeb24de0c0c1828291211e3472179c0a10ca60bfc11d81db05e61f44050863f0caa1e4c39e92bd11a60b241068205023a365447790cb208e2394464851702de1204208850083b708ec05081db0ca60bce17f82a9a8ae07b46bc41db804a083411d825505e605e4050863f0caa1e7438987911d0a194c17f85430cb22e742e78b450a3a02bc4fa886310be0c4c8178e87220e442422d82a505520ab40eb81db0d5a43dc0d386a30602027c64b46599216150c11d82f3014218fc32a87911d0a19648178cc50a4227048fe465984762da22a1c65305fe08ec050863f0caa1e4c3b2866d0cde242c3cb82c9023a2da40ea85430cb215645cb45438f261cf411d862109162da2179cae7047708ec44e80a1118a196c3ce87130476327c4cf82f3055652ec49342f3814208ec1798c9f118a194c17f88f1133e196c3cd86c50f2635cc318890903ba489c5038a210ff614641ca821104120044a7e811d0a860584030806d140923c6050865b0f3a1c4c4bd88f114160aac4c094bb12513496018802f0a86250264fc2f3004926062e690d091e343444d048c5847629c2179c20d014208ec17985c9154d0bce8688aa6847708ec4628e33041a0284179863f0caa0c343ce871311e2327c4c08892993f18fc32a879d0e26327a478c63f0caa1e743898cd31a310bce719823b118a0834050863f0caa1e743898e6b014218fc32a879d0e26334c87888f0847702844628e3305e6083411d4bb184361a4a11dc65305fe34945d888ab0c7e19544d687990dce28742e6830f156e01b411d921913c108ee1ca8bcd0476086c5724bb18ca60bfc5d8887285e72314719820d01420bcc32982ff0c7e19543ce87130f2607b46bc8cd31c8a39ac0ee8893119e1734a714e6ba7ce2452722ccd30ca60bfc98d82db21d23df2179c8c50ca60bfc719820d014207b46bc8cd305e628861648edf0422537a179d31b05e6084416d80b721d2328c9c48a209763194c26d8bb112c538ce4628e2b841a00926a0c30d221923160508d41118a3892575cf2d15d5389632982ff03da35c46bc48c5804a3504050890b0ca60bfc10582c9040a049446888c49a4b137471a48d1a14e2c0c86f48c58ca60bfc31f86550f261cf41648125023a194c26b81471a4a2344462938116f93506050863f1a8137fe3c9876522cd37f62e58a149bc70c34185890e9b43351c0a49151263a0714670ccfd189e05646c94bb199c24c745d84d898292423c8a880c9038a4ce2670cbb1029245440e28ce09ae70c3418589089ae325c48d08ae29adf1e5ca6b4c65825e3c625d4cc651751270663294a08b2327042c840f781ee519a6afc0e5266d1e36076878c910b43644424ad38a962b4a6a8c51720750e162a1838498df021c63740c78c6251b2052c0a5018d1cbe0428f8c8c93144439746138c264fca0d0c05903410b5e32482d69a8703cc9ce4d31836a3f32353c1bb0d4d341e18393608517515c2e4897123420a2a524c30f149133b68a882c8943333b449984c7140721cc1878888923f247c1878a02926728641878932914f133c4534ced86160c3443884c71221285e50b830f126124be676892f061e2852676c30b061a2432675cceb14460c3c49e4ceb86160c3448d4c9f83ba346263cccbd1c692316468850d150e2cc409b88c4914f130c4534c73829e351a638c2c72452157a546c50b1ecd248e491850f0a0e2492491ca8d0a16248a566d3b51599155e050836d0712155c26492150c7e42a461ec9750a22)) (q (ReplayFast.packedGroup 6 0x13224dbc64b09b5260e31991a28d8b1b14501487d870653747de445d88ca11742e2487990f2143c283887c86932ae41a4495b88263f1a4a7c45f0b8113f673184fc87fb0edc1b083fd0b1524c64ad830f148d24ae0b4831e91df30a46bc81531a510c7e18f830491a7131c5974839840a36523e0c2a324e10fb60128305032e41821f1ccfd18e6313a1f0c68729910f56686815902a6330a06ac3e301aa0fb41f083e7186d0bae1758e4b07aa2862397cedf14264ef226ccbb50fc5133e2ea8610898b316c62c8ce887c7035426283e307b6312a262cc3b07d2394a1d1c02f0745127e44184cf13ed00a6a0080288033125c1ce80191f4a04bca6584a287cb14fc3e040d58e5e03541ee83df189d035662483e51ce100a6014868701aa136c17e92bd25550356a4180d4892f146c28e839c81ab03543438029092e04d424f812f1072128a24fc029026a03543438f050739125e06a80290a36147406bc13507390356014868701ae418406a40d78052146c26a802901ae520c09a40d7a012520c014851b1eee147428b86770d0e035ca018ca9090a22f417584970f2e46fc3dd44978a523ddc2628b0b1caa3134575836f02e308d46e440d78b222b3c2624029a802035c01482fd09b5035e26c805300520b1c343817101ae128c23e93a720860e8206bc029058e05c482684d90d0e0bf417b86770a0a146424b88ef04120e1c1068561117a43bc31787870ca20f3406b849f11a5035e1e688b90a524b6473080d691df40241d4402380462f9a26cc029058e1a1c17e82f702e2136c89184a5095218b433b9145117a283c26c48bda4aa181a45cc5f3199e4b04564483988fa014c9d383a08b4f0c3c8a3449f8a522c2c6268cb1093e26dc4c1809711e9127e11b82351bf23da46e44029a80200a2144d1c7063602de83f82ec805300a40b8868720c202dc0b880290d0e41843f3849f05120b242f98ac9026245246ae449fa99e3aca247cebf21563fba144c4db107107864778bfc81db46fc6ae9080805305c434393a7201200a41d49043016f127c164402982e21a1c05b84db20120b2441c8131179a3e3c1098d5d195200a40fe92570c56128433b86110c0e0afc2fc94d8816f3acc8648687201205c48708f270c5233b416d93ff059204c424e849b016e451465482131aba00a407683510696253c30540eda1920efc09086870cf24ffc15f860529b23b3c076929b03c20d0458840ed824224ac24780ed21d60a242d38a80907313641048ee90f2e27421e6c3cd102d15a678e937f1cf91366a41859120ca13141e68ace898b205c58585291ce50f3693284c4879336b40ab8d10869b0f241e642e5a74a0b940728c9c86830d042b5856d1c410d066d385691b650a266958839284905c6a0082890d0e17540b8834d068218421a6c8bd02e30a2434385d50c220a24343906105760afc7a9834d05ee0bf43cb8337144217cc7db865106060c141289135289a05c428f909708810d36343828912620d341888aa50bd217cc85592ad09b249d4665878711712a9634382891443175430348fb9aba22ea477cda707a636aa469c8d3189d22f614492ad09b22a9457582c9009e04cc0888113060a0c2419e93591d1e175c47d930d067e194421c93c11fba1e1c45e406ba96601aa45ecf7711dd22ee2df85c101263e621a8c2fd0d0a0d42397ce571ca20fac61c42b9857230ca146c05107450a26a00828920120a344a19112851b4024146828920121a1c7bd861120060cf4181428d8bba5422144c687051a0a2417e84d924ea1cbc1a794b3179e4024a4a860b195249543c394b501ad1cbe144833705724eac18140d7917a035c397487184da0c22397c8bb10ea222c45e830f10e10a361638289a0e20a16510950881db0a340768289050a308c6108bed18562f6c6068c1f01ea15b41aa81b11e910a265f48c0117fe302c5d98bd717f6300c1aa84510ad20a240d8872e81db08d46d38d631b6636946d580ed08a215a47f8428d8bbe38f494d81e0850b0a141468c0e8b4f11042d38bb9299923be7e089bc91a72b3467e48c991a623bc47290bf11912bfe7958f2d06952b3e72b8c4f07be39c2566c14f1b412a9660c91bf29be471a546c02f003e04ca53ac0cb01b607aa3e3c267251d048609087c69433392c8b24a0f8c5a18ac57f491f923e283c1f583dd183d283e61483df1c31126624c8a0e898b23b42628b828b4f38c471185a71ba5283e6148e2f07a6387a4e8d4fd0591268e4e8840513dd0f361e68e16930304dc556497b8a1e141c4b749598c664a42498c2c9009e07ca443c38f04224c6433b82c7110d0f3661283cd1c3924ae5dd8af6923f38bc61183e51c291dbe3b7865692231424288896688474dfc1ca85190bc6463c224804b0022081c05880cd08463bb247cc8fd0a0e23e2484c9310a162b3a478d4f916ba142c4ac413f88f604fc1ae8500918b142c284894a918325cc2858b8e917f23fc28589e6914f4c5c21f48a19ae6247a444cb690a1e25d2443c209002121ee0ba830890ef12fc8964873a1960f5c08e8b188cb3143c32c48718b9a278242fc30d0616378c25f8910909f415c4f4481584da11023fdcb650a0e2e323e8cd4f109d1e6e82b8a5a8e8b143451c467d81e201c232cc5071269150e33e8acc85e70e5482042a986122ef4a07423b870a) (q (ReplayFast.packedGroup 6 0x1c043cc87750dce154c25f857903b6077c98f872522ee116c41689c912962a145a18ac31cf2086c2f793531dce0ab467a82d303b207740868f428af3191c2bc866d0aa612fc31c8e950a6e2d12323c1df0af219b431c8f6113d63a522bcc579180614149e687f08af3154c25f85c9168a077c4a88553097e077c7b089c90f321dd42e382bb0d0e2a145a185352486191a2aed1d31fd1077e2a984bf0aba163c2ce9463014228e44cb88f7156a27342d1830f0282077c4d4455d8aa612fc2ae89030af224bc4868c03140648647b0879d28fe28e2486c553097e2432481c55314761fc44818c028fe344e461e45798aa6050425f94631eb62d0a2aec8f7156a261468985a6897f173c25f858f0b3a15e450380a10fe215742ffc24b0f7e17fc1274a07920a1fc22bcc4bf0af202844a891bc8af312fc2ce858f014215e40a085958b2a26322bcc4bf0b3a2ad42e7899f0c7e194c63144bf8af212fc50381da897f12fc2bc85cf1eb6076c7b0879d0e26284c6018919159235749098d089427144490c8ab51406415c48a44bf8af2076c25f8a078c72005c32b89eb8f223a144ae44bf8b9e15e48e18c03142e18e425f912c92bb176c803824b21b915e6804857892a317cc8a4493193d6401a2bcc931195200a42e786530c723d8400b87930a6614dc3b28c3d0abe451c1ba895d15d6284c76f8579277a18bc6e98ad70ca124c69e685050baa1a1c2e786391ec2451c7ad80170f2618843b2855f06ea24c48a68d091322407c5c74931828224c2486c92f0ba22854503890d06264d4c0ee888c920718e44a88e95061e14dc51e455d8aba0c3448147f183b626b490b87f09493092c8188e23177a00bc0bb495d94922572738c2c926b20aa2737d07d21661d8a5fdc403047a170a33fc5c70cda1e443ce8e850e2619fc5fd832e90ef18f443b4e6ba8b6196a246c3750919254631c895123e223da731c007228d39762a390929b43144460147f18b46267c47f81df8fe21fd4318946906263a840ec81df1b423a5c141845b21ad39562ea80db05363002633c09718cd394e9ae94aa8ad3164ca1b41d1872a15a2032c1d100c9256e2a6895a9ca311f4a4e4e4ba04e41ba0eac79703a9391626094fa9c6703d475240a58a3a0292559c797156538c60138ab280cb019486d4e23a7a6340c20d423f938208fc8154c0398063d9a710c50d06ea4b9489641418d0e050270ec6870baa45346844e17a3b245da4c7c3750abd26364c6858f131d3856584914696db2d042e98a5a93d70c4494c884a811f023c04984fe93af40743c9873d13ae163c2ce89eb07ae27624ebc9d70b2e2db41eb8b94954b25ec266888da7222a944464dfd88f6424a6fccb032129288e8098d68813b03ac04e413f8a2605d409f481b903637f45114de38a82175c2e190f90f95372684091c7218a372205bc31b210233cc05b4dd38a6210748084dc983960bb26d0c6310c721ec26cfc1d30f8535fe1c98381185d35ce12694d89a3b43149514a078b9e17445034d138b9e17444c24c639ece49b473b859d18c534367b389c3244934262f98ac9199e07fc75185889a0b08d46cf40cf819e023c60c808d018a4b32639cc7314c133a603c8f8904f10ef682f83bd0b81318e63189f684bf0c2c12f924920ad332685b8e7299634c5c65849d793ae0f5c4f44cc5a986459a661d233176e3a0a658c3c30b81114e1848bbd277900561ac801508a505b628b816d27a9327e86c812f297e0e441bf8fda960f012c5834c9d96ce44b45a1482ba37220aa63cc5e1056e183206cc5930a6e0364a5e4b4ba1b605240e28b4a8847108c43f45bd8c5a16f24e8c20513a1108e263896285e70bcc2114b318ba2174c598494184122502639c893098e2932631c9df098e220a47cc8f90a16143c4e94c5b8e7627da4a0d013128123eea0188fa94eb1454a43434f94ea0d3a62cc7e70141312e5c084c711d5312612582a898774a7c7d04c398c663cc261bc4050c2930ce316854d0742129a60fc14d1b25303e5358ec314cd2fae2df85c10a9a106a3f9c7f319922fac0a78d04870f0e1ca7e46fd86c21bf205bc0b70609303626b8c7898033edc2df493398024db242fc0330832506225fc653142e217c25f893297a7353c5e94c0ba396141c2868b3c9807186c4c1490f921e143c2858a40980318b49834bff89ca39ec5aac47716a9243e4878507122521f63cb94fd0bb221f25fdc2a524852fbe2e7867097d34b5456c4a19943225da523d405167528562e785d114292476523891d14492f7682f908d20212f6e9198bb7281d2f4e7cc8d68923b291c48e4bbb8bbe2ee61c48d12976f036c1298bbc975314842f48e5c939f05bc4e78ba8976b423c8338bb383a20c125bbc50d23f52dd6260830d29f52d8e801824e82af055c0af815517b9055e5f781571a1113162628bb7029e318a597d05f1efe16f21eacce71a5e05346bf402387aa008c5e94b27986235fc0ac8ce69407280c90c4a8d951a0a3258cc16f0a2e120420c8500959f037c8cb4acd96ee17ac5ba4a45994e390c2168e3a85ab191433f82d50f6d217e42f830b123b0c3448e4a3586264b7a4bdc97b0b9e174451a497b948a174c593495f92f62d8c285895e921319644844ab98ba22d9250bcde3142d2a962e8938e948f0c3c185893e943307745744a038626) (ReplayFast.packedGroup 6 0x32dc5df8bc082af227418988aa8243055c616401980520bfc0b880190a7e12a200cc2c700520bfc090817109224dcc325839d00a600641098f8f03fa0d921ced33d0c5a12a2090c02905fe05c4325839d0cc212a4316853f0a92124409080530742166c7d1412180520bfc1ce82c702e2198425484910a9218b42538677117a0b1c01482ff02e212a4316853f0922129c33b83392082151c014940102e20bfc9208e4f0b1217e40908e4f118a00a40f6940115e601ac5b1865d092e2acc26c44a98c9618bc1b28a0f1c9e037c1b8449189aa0e7212fc2ab04bd0d96317836524ad0e7601482ff1f3e05c20ced40d033905c601482ff0d061244a6484d500520bfc24892b910ea0e74a0080d500d600a417f8491257221d41ce82c728020b6c2548f770a4a2c2c2948e7302e23132248c02905fe1a0c43a84bd0cbe204c248941127d91246014868309224174830894308a51246341867709223dec30386110c5e093c2db911b2261204e26a84bc8cbb3c448e080cb049d12f603582c7280212f4826881323221e1c32e4813858e12f4826806b2802035432ec02903da50045858529102622da25ec06b058e500401488a300d60b1ca00802903da12f406a88b6895326e4440899513760dbc09b84c11a69125e4df88f5132a269c669863328d1006602982050032198432f93771c25006624b801909524ddc32e8fb2982f146ca5f4b7b8466305a4c1c3e302a205745f343a380360e8a4aad111083522661818295049d222e4cf813713bd21d601482ff12aa3efc8c885dd0d0621d46a592b9041a4164294851b09aa3b8c7bb8663028e18a4012918d1132260c96c8e611115226677e83a690eb00a417f895510ea197c77c84d490eb00a417f895523220b1c43a9387113200a45da8fbf114707b425e919125e922661068fbf005241340f68bb50f0e2c2c409888b91162202409c8131305222e445889922f2228a409ccb7102521d6341820d00522dea26cc4d90fe621d24aac20d00520bfc4aa86610fce2dee9048b7b074d255601482ff0d06414225ecbcf097a32dc4aa81dd25851fce3f980230fc6358411b8233029a2f5a4a2c94503ba2ada73dc05700ba3082545c62b151539e66d384571b5d3946003872490df024471e886e9c430aac7484dd3a18a3d5c1814dc9809602c26cfd3172021344e77d90ca987307744b14b0186da30e246ac8d500da2c02624c54d29b631224ecc64f13b133ee201941899eb17547db860698030c6c549cdc90c9e4602111c22315250bbe60082c9040a0bba665c9d50a0e279a64ec0a70209318e521850f12293006a0182f1a52e3c9485d82f101b605125d4c2c9025604947c7929685df0bbc7ab94e9252d0bbe17882ef27de37325c5d08919892d5e8888420956b136c1e68e7293ff2e2c340412d8a3604b44ff933c872304b41c8933c89fb41fc27e4a938c9a2a2e31694e6940741fc6cf8a02942b190c29185071f01284e80a821c895339449718397025a12a2503cfa9074212923a2c7451485280e2898a029223146421f48c592222312501c47b09f927ae28e93cc918b231459c49d9a3c2043c94b49d7881e09a24e6d27b15a1270e2ea8c0093530494468499781b6037430048fb8a1a2b42113c4bf11f60f840ed865321be104c0498226931b22e42c848fb87c2076c2ec84bf0aa624c495788fb0bee093a4c2c5d9246a2614481437d8bb2104c1be8c5c930b17641c1841318b924c628e80ab22ad0e3628e80ab071924360b583088e8f104c0194173921a18b40b943e1897e154c1f0858f0b3a028434390610a2e146c28e8d09138627644e6837513ad0f8625f83e128d612fc1f08687097e47e43a390610baa145c68486390caa1e4c3b2898528c60aec4984985a0fa3272464c5cf16891d1e25f91f90d0e18e432a87930f221d9439e874722ce51142a988c9130a38845458b350b4a2cfa4c2ca9316ae16945b04983a90a332a4a8c3891be924ce73e94a4921b105490241738a3a10548ac8f3902e64eda481d019185d23de2e889828e5f1a1ca5144bf8e5e043425f81db0aa646f448181db0a8e17cc329915911ed1cbe25f81db0e5e240e8038647159e2acc2fb860a8e5f1cbc25f81db0ca6154c47bc45305fe4d62397c4bf03b6043428a89330fe212fc0ed810d0c7223dc48188f7097e076c08686390cae1e44742872f097e2872481c415199e195c3c987650ba2240c83e86570f3a1c4c189905713e5240e4d68e4915c923de25f81db021a10546678a0b0c72195c3c98765133e3924554472fa3162ea481746478496093a2cad3d11dd512fe25f80a1021a16742c785530d0e29d4804945f274e47dc31c89c3131a1654a6244bfa01212fa2bcd16f11d512fe25f810d0aa629d439744bf8c8e15e408685d90d0e3ef4a2f8f6111ee0c3c48184bf1485240e7b0810d14ea15e4343945f11ee0c3c52848f78f261d9448a88ff1c9225ca3f8c41527a6401c31694a68f7f10542ec847b071240448b081cf19f51b9e528850b122915e67b08793021a521c28291ff0af2191e8a485e9263e1c922bcc10d14ea521c28c8a4314a212fe31c891522de224a0efc47b22b240a42f492e0821b154c25f810d0b3a2722086c1df0af2076c31c8f610f223a1408682ad92ba3a52086c57903b6077c98f87250bd21efc3368f610f22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c7b087911d0a14e4290868106221e4c378839918c6177c335866f060608f480b89e3257e516229cd1f72386141495993cb0c7214e444491b52386141495993cb0fb6278c8f8823b145114e68fb91c30a0a01362ef8415205218b42408fb12952111421f8251009a341a1ccd1f723861f6c3f883991452222429b91c30a0a4acc9e5866b059d0e668fb91c30a0a4acc9e580070fb63d843c88e85117a222429c8583179a14fc10383990906424a45ed0fb0a824f3c1248f710732120a29cd1c30a0a4acc9e580071ec21e4c3bc866b0a7217ac8458e50802b017404580149147146c09794be910350b46f187e690e305ac438881c8487090c13c485f82ea217a031c063026921d60ba823a90cf007c184434985120c6c8408c1905ee43143e38348902f17741c589b11b923632409c647200e0a8c6b747b9803e2b22177c2f90c9a432417747a7a3064d223b8c6d90d96042c0b386a189be14a2332c289004919862148ca28513420412886611ba60a22330c64f06360bdca5c465d86360bdc54945b789b6018426b428985ee0a222cdc0a10e4913ce10b8ed289e300a40ed4491a336006495e407f960a190c2c8807f0bd213c458f86571ca21e4c3bc849089e32c3c03f85e9160a190c2c8853509e23a542e48b1289e32c845c583d489ab1dc43ba87790f72496a03fc59100fe205c26d8e7489230c4458b9325163901fe58286430b2201fc32b87930eca124458b9167163912462f58b1287ab17ac2e48e6e875f0be400c43a99a3a53da13fc64b1e4e09fa167c0a1226d0b06325827f8d0600643324121812617748c381210842106c3f380df019a03742308de319ea182c13386870581057e1e680611979048618284f3195a17748c38093236a3a7a073c02905fd01fe58f85eb1641010e2138d5b06ae406a01fc043058e0ea40908e3b00f2329c01f807f01ce010c0eb815f07aa0b8c7218a451b7a016c13f940107e641fc72087a71ab1048609083a900fe03cc03c8233075e017c6da82cf19ae31fc0c0940107e636dc26a842d0f8a3dbc24844d580be36e2090c0e70242135432e812100fe27dc25d82a509e1135600389f6875301fc073804302423ccc1d783a902be0b8c00382cf046627da1d7c2c7008501fe7c4807f075e37bc0ad8d4d19b501fe03c8f3300fe0f141f98f8900be37b46488de91be237ac6ce80f5089a15b426a407f9d524404358807f19b6032400d814d028a347a2c5c67327ed0ebe6f781551a3d039e021812105fe075c7c48866808701e464b80e70b163ccc7038e01085a010c66f8dcf0d521ce4a0083f30922380a021ce0700f2325c7998e01085a440402183c507e63ab47068e03019611341aa84910e6a1c7c1d7856721761d222c5ce0902b6055466f8d4d1a45048609080791f12011402f94011d5a0f1416e8e071bc2325c6d18e0b010a166a090c1210b6e162a32ece4702b605546738d4d1a5d16de7998f9e8b172f347cf80451d5a0334064940100be192c33083f30b1618b461a8fa28b37016c13f8e32859f36ec0ad8cd682430b3c09081d70cc201e47c482c7275206aa167c2f9024201e42cd81d70752423c0d1412183ae0b3c090415f9c8e056c67341219786075c17c81210cc23ccc1ce815f058e0f520afc14b28020fcc2c98d710bba47ba0a5cf7d15c9048617c8bc31f3e04841d4815f211e01e462b89730296164c6b886830bba4f5a090cf9f0242166e3d68f5d01960334341842b899e304a090c2f922a204820afc15f20f233920afc15b02be2f221d4c3a9029a055467243a9997e056c696414b9c8e057c0ad81551862339c0a58d2e83ff0c2c906417183fe05c405041ff82e208643278171004a04bc86c8205182e082c73e836d1d8a12ec317853303fd0dbe3cb87ba84330f840ed41ff9d26196a0b8cac90496007a072c007180500d69fd864f1a11007e0fd8035003e177c4988d5d28561504894401f81ca3574027804b1aa201140298035004a086400f94c9267a4f14315911f27f647b41fd401f81ca357401a8025003e1754022805302e21a0c0ff8ccf05270a4c1fd42198baa0244343821903460c040b4941b0bea181a10cc68703ca079c67a417181ca35740228053006a135c20040e5806a00943f381fb012235fc01280350bba02440fd87e707020c0407285f502e219d43088b072162314c0d141718fce4f5487a40e58c0e182c33a8687160e4e6c0d340d7a8c62db201ac03502e2177c0fd9129126250b46ae403583f644a401a85f70522182a01ac1fb2252035c33a8171026a3574895804f006a3c441d4868702f23bf46a8860b289a039426d947681af05c40bc80252992035c3f38e8f1e2200d40278d5101ca07fe2ea85b90c0d0396a0084dd24ea1f9c0148f11199e16448628cb31cae313c7368dcb06de015c0728231085637ec04d8b292262342c62386a104323b4c6648d9282e31a0c0b885dd1e0e00947ec85412066481c82a8ccf10ea4aaa0b8c171005244c434184cf004905c66ae804f1e0607fc065900326b232ec0b844338a8250aa132c6330ba61d943788761228210cc13245258b2614d42ba44d9892e080c67b44d5885a3a9c7a240e981d23d2a25ec683255512a683a8b1e892f112c21387a489230f1ca0e439d828e052400d80c91d590d965e78cb706ca4bbc0ad8bd486cb) (ReplayFast.packedGroup 6 0x2645fe81011b360a0413e8da31b3201cc39986ab0d46027c6d483590852427c178409f9b56038c06585b9018a400c12a83010732027a062c425085a0ac41ae8da4813306d406085e91b56113c1a280e3019a2eb401b80c50d4a1cd43ac846b084a10a42178431085a36a46d2835d22320ac426f8d99050e149c32187b104b2060c04c40c580ce075c1a280c90d320b4499540c19b6603046cd810117fa040c6b1805d068a36ac06287a10e6a17bc1a280c90e3e1a649c1932b04463442062cd63010a36ac1a28e328183021402e8dab089e0d14071828301ee1cc43918ecd037e0a62037c0011b4e01746d783451b5603f407d8d9b1ac601bc6d4808b018236cc1418e32818336a41ac80fb1ac603f46cd80f917fa01746d58daf089e0d1407185e9018a3694060842508d63d1c399828104fa1aac6d18d99260a0bc2062c44f0076125c21390370e6a1ccc7a392bb0e321aac13e8379198a5152060cda9011603ec6b180fd1b3601746d583450182366413e8e32818309b400f90ee80df36ac227834501c611bc07d8d6301f22ff402e8dab089e0d1407187350e621c7c0f380fd1b3603e45fe8dab019a0a0c13e8db31b3216e4037841d06a61e2c2b38f8a80df03f46cd827d1b320a0c0628db2800336bc000806f1b520d8c0608c7d01fa366c141827d1b66366415880c5814e5132060cdaf1b56113c06086a90e7201ca060cdaf000201bc6d48363018a03045fe810101fe366c6b1828304fa36cc6cc82b10b72109476d8dcf0a2a335499f81fb145903060378da9018236ac227834501c60eec6cd81031ac608fc66a815903023ebc99543bb86c60d14141827d00e636cc6cc873505621a6421284b9054e1e2211fcdab089e0d140718fcb047d0e660be8d52847f019c1a280c907764caa037cdab089e0d1406483990e6a1ccc34c86ab0d4601bc6cd80fd0206040463e8d6317fa10a46e7823f26550eee6e6942480df0d146d5828104fa368c6cc806f18fa0f9c6d283dd07762ff21f3ccf709c60bc21ddc0cd06b60fc41dd43dda16a12e2037c2a5068a03e407d8bfd1ac636c441092d300de50949408cd487330d146d580e308d610a463e80fd2732366a000cdab1b5e113c0008c7d01f203ec0398bfd00ae358c6d5844f068a038c39881e783ce3b34a12907f1aa5079e02b87350e621a64698800300e101ce1a28dab01c611ba000cdab1b5e113c1a280e3019a02140008d1100b206fc39186b50e621d7c2358425085a10a46d28da91d46137c29384ad1fea36b2000cdab1b5e113c1a280e3019a032c06280011ac603fc9d18bfd1b3600dc0f38ed500e5079e0f38bfc80172ff401b80571b3602146d5844f068a038c214809d08d6095c3988d991d9a3f446a983011b4500060428dab1b5e113c1a280cb07321c5469880570002002c5fe81011b360f746d48429013a102c12a82570b46400c6cc43dd80ae2ff475f931707e60e746d88667000e21921ccc3451b56038c06686950e6211ac21684291b4a36a47fa8ebf1b5a0fc45fe8037275d0d166d583451b5a0f9c6d843459b5603341a28db107ba3fd46d24345878a36ac0f08da7078e3efc6d2432984aa095ca268d9885e30c046a942d1a84a088e0ac82228533354c83f8d10847f5094111cdcd19a9079e85a8d9a83ab1cc46e841a983aa40ac4e083110a421f6a0b9c39902e6095401281e703520b2c0b982550732141434082230ff6089c959928284470e640f392b9285906a60d4839903ce05cc12a86810de506a60d4839903ce05cc12a868083533c9c665822325063d843ce87130f261bc40d489cd02e619ac33782ab100a415a111c0071e4e4a0a0f3c1730352160c19491e9073219ac2f1825f047a41220f2c64d05f20b24027822305e106a60f281a90ca614143439491122e0f8400388d10f261d948309167254107968fc8398835306a40f28505073206a483b817304aa00940b782fd0bae4d6418441e582e609541cc8681198106a68f485df0d0e0e6474e91e882e70e640b9823f111206a417b82c9237e08144d441a9847e05cc0f2872f035107960b98889041a14e494183e10ff506a628290d302e60a641f08539073205bc65e8539155a14148698399047e2224057817329a2310c0d481e51f36079c16880df0a610b4685690de85330e6411f8889041a14e45cf8aa7014218e469e86550f223a140b794d1047e0e64444903d02de3e6c0f38521205a3c3a0f3c173073207940f3823f1112179c29c850509fe3a7420684d71faa0cfc1a280e105a20a6487b423f82e61d142829367198208fc8f483990a0a19ac869820d237e306448b8205024a3d6ca768ed8847f0f8447d4173873214e44448173117a330411f91e891a33d8466048bd91120e64282881d815e2074105820511a105ce0b9820d173e0e640b98cc1015e4a0c3cb88bd248a27dc2c98ba30c9e082c10294ee917b05cc94181d5073105ce003817323d2083411387fa82e705cc45e88fb841a245a45ec1730b3a0ca20b9c0a102e60e62444c39922761a043a247db800e45da111c2f90f76088ca76468182e600922f1d02d0731160e47d8ac28a731414341936707323c1c3a243998732160c51484bf0a724f2a2c1c5830a0a470c2f190168b070e648e191f70a724f2c72981da8a73509c8e14399a386141495993cb0c72)) (q (ReplayFast.packedGroup 6 0x1645f280a0813b12ac2578daf229e344203dcdab007a369483283f71d4636a421388c280cb01248348056809336ac2438001093a12546d28049084a019403bc7ad17f90196032803d01e200ec74586970d3e1c5c39c949906ee369c1a983571b52024c98b8ec71b663f7c2be8f1280cb00041e383df1b4e1b3c5fe4049893a36946d58487007a01941e2807b1b4e0d54024809917fa00ec03b8e8a813300043d64049893a3694000842d18fa502c02480b31ac605e40ca8d5301323ab45fe4099835e03d401e8faf1d1501ee26883c5093a369424a8487007a00041f98bfd1b6203c401d8e8b0d2a1a5c34f86c90e2e1ce403d842d084e31f46d4940b01663a8c8d793171ac605e40ca812709be39746a987c31f9206bc04e407b807a232c1bd8ec70142163c6d985f3118d019624e8da51b56121c01e800100ca369c3678ebf17fa36a41ef803b1d16109c1ab807680cb12746d2849b1b560f1c03240779cca1a5a032c03d000222cc26d842d18fa01249b380b480af00f4294805680b3236c46c88dc80af4b646d7403d9b5600f403c80c91ac6000402b81eb038a34440e381ed007a2ff40a78cd526ea3cba02bc0571b4e113401e80c91ac600040cd8191033e33546a9805917fa07840a7815d007234446d681c503e201ec03b806502922a2c96884a709ad01ee0648d63038a06ec6d7878f022e13f4294407797fa021c03b833f1faa368c6cd828110424e9203bc00104ed016603c803c80af00f403c803d0192358c02c8cd503360004758803d0192358c02c8cd51e5e09540cd8bfd01e2015c0008d110a5a36bc22781bf03d6070c0e38d531b46021c7a98d9b10420a0437c405997fa01646d283df01e203246b1814f1a22429483f802f1aa601dc7e79317078636bc6d48db309c6109c67b82031d8d01de0648d6317fa053c68881c5029201646d290a500f62a2c01e808d00020ee403b8fdd2162182a03dd07f1aa63afc7da8da908c636bc27184d880b300f40648d6300020d6c02c8cd5029e05746888dad038a0fbc733814920fe2a2c75f8e111b5e354c2818da909c636c400383eb20e62c3202cc35b03363cbc0f581c507920fbc24e820d051900f60648d63256a00f468880fd0132369463e80c91ac603dc07f8dad079205445fe8cd500f636c41e283f100b2368c14a833d064901666d384af0f2e038c02c80eb010a06f40808daf215e36cc1a093b30e3e0ec2080cda701d604049dc8da908524d52080c67b1b6503fe04c8da501fa00f468880c91ac600047998bfd029e3354a4d80ff03d20c1207fc0fd0192358c1a3803d1a22000404c8da51e662ff40a78cd52936368c0de805918fa03ac0f58179031e420c6a9810b01fe36bc22786a702ca36a46cc85b304d6009207fc0eb010a00047338da7089a05946cc82911dde42b46d98da9051e3cfc85040f78192358ca4d82ec807b03f407b8115020207840648d630886335463e907f1aa605fc0e28145004e038c01e8149000236c400381031b5203fc1a08589095103de0648d63038a051400d80f6822b0f1408080c91ac6110c66a8c7d20fe354c0bf80fd038a051401380e3007a05240008db1000e040c6d480ff068216245d18fe525a1040e21480c0820303246b1844319aa31f483f8d5302fe07140a281070132369408183ef07e204046d641039f5a3afc6d786a71b5104060ae8bfc81ff0a5c2308f9081fb000404c8da5008e2ff407e83eb1b6103f607e817918fa000404c8da5008e2ff46cd81011b52024c1ae83dd0d2e1a8c6af80ff1b31040607e817918fa000404c8da5008e2ff401b84290896030207fc1fb1b2903f66d88001013236940238bfd1b3631f407580c91ac6304407e83eb07ba23d434e869f0d161ce42968daf089e11b404b81ed064e0ad207ec3c51b3602646d28c7d010a03246b1800117fa304401b80fd0a5a0fbc73c81eb035a071c17282811b4503f65fe80c91ac636b41e4815d08863352060c0eb23a6026a04cc00101320f141ef86b117f9026663e80c91ac60264060949b060d03060648d6301c610b407580c104aa1572060c0c91ac6038c21680eb01fa05e406040fd8192358c7558f85268e0c7a04cc0fd17fa366c63e8099085a1a9439387350f12207c12a82571b6636640fd944d053a094c6d485a3274103f602280f681c711442278db3215e36ba064c00101922ff40718d11029a1eb466a40f780023ab2071d07f01922ff400080e319aa056c6d68fc31e6636946a98cd502f61e3c07b83c507e636ac73c80f5018a01e463e40f780021ac2071c0c917fa00043c240c980ce075ca1280c91766038a074c14725a2135a071c06703ae0b42064c06703ae41fca1240c5885a03068e987c4813f4eb436f409d82ce042c688407380ae350c0ea406f9aa64cc46d4400b889a10b4236400185ba36ac6d7844f068a00046d3806f18fa01cc6b180ff02062ff46cd8037013e36a4214800b013a0a9c81b409f81fe2ff40818d9b018236ac227834501c6027c23587330d460ca43c4409f8206366c07f8bfd010a01746d5844f068a038c06680c9084a10b40628da51b320d7413e841d0b46027c37686ef0d5a1acc0dd8d111aa604540a2409f84ae09f402e824103ea216c04c80e9037606fc6a981151a21026634c83dc80e7021402e8dab068a38cc0608dab089e) (ReplayFast.packedGroup 6 0x1cc568807b00b2290c2ed8007107605cc125900706223d848a38e510f3a17a438992010b820cbc5b282a50b9e3e5c59280a713ad01ee02c8a43061a255c6b7900700eb17a41888e5080e701645218065863615ea02cc07315a2275402c8b6500ca2dac1f0863923e20a245b4406580b22d944ea807315a24dec17e802916ce41cc2c9864d15d60194547405980e62b4434385dd00ea44cc547937b25e24d2c02c407580e62b445b58075000e01de17b8c0c80eb01d45b5863900e62b4412a81730052460c59281410ba602847b3830f004a255a03ac9d516d62a3c31c807315a209540b98b6725e2165ca2e87990eea2ec45b4802915d615048be942b228a2c9486082390ba6320c12d8f6680e701cc547830b064e01d45b581db0c7e275415580770ba2174c5b28b250a8250ac57c85a11506195a03bc9d5055601d45b5863100e62a3c1858173241d01d603a89d500e62a3c32280710bd2482203ac9d5055601cc547830b02e62d9431985d1241d01ce793807500e62da42e88b650a82174c592942b16d6001c18581351ec2255c3ce8713258e0cd40ee88ce80eb2dac003830b02e6451a039c30b02e6168c2e68f270d1a2daa038c30b055601be189913c80cb2754314864b25e201bc55c806480df50ac59285d313aa4bc4032cbaf02e6016467c8ad080b30bf40004057919e2d4c54781370626346c86d8dbc80930b2474f8111246500f6849911680271d24706400b980a2dec6274009a96e14a2002c01b206202c2000c0010591000e75483a6800301246d7800b1b4a000c6d58057000200142218d1100121144226844b1b66369c6d483f1012642b46d880e310421ebc2fb80a113ed00260248daf000a000c6d68009095e369c2319102801300140248daf001636946d58057078a00040098da7001206f40db8da31aa604440c7940d03de13bc5ef84df067e36a413b86fb085231f2009c0491b5e07240058da500a236ac02b803d00020d6c1f8846317fa1e5c07880e104f642e46a98111031e07bc6b980328013000c6d68dab00ae0f1401e8ecb00121a5404c867d17f900160058da5000636b46d58057078a00f40008d63000a0fc43c28da71a2212bc22681b100121cc41e740098e361ae41d68013027500166d58d63009236bc0058da500a2000c6d68057078a2ff4002800900b231f2004c0f50002023492380b3084a10ec6d4808b089611ac39a87330d321aac9d8800908163d4c13690eb1b363adc0398da2800b2ff46d58d63009236bc0058da500ae0f1401e817900ca31f40ca8d53035e4c9c00287711a21019607a803d006e4cac34b869b0d461b7404d90a126d61094037400582f22ff40248daf000636b46d58057078a00f40ca8d53035e4c9c36d86d90dba1a6436593b1000a059c26f8ed11b4e02746b54049800636b46d58057000201240bc80651a221e145fe807500e2358a03ac06508863442038c3c5013e2032032c00300e236b2024c0031b5a002c6d28051009200f40f98d11095a235a02cc049007a537c1cc887e8017000c6d68dab00ae0f1401e800100ca36bc22780591ac6002c688878517fa3a2c7ac869f02f21ce403a87a4801706d407a844f007a12b4005852709be01dc6a9810b266a06e436081790e7201d42354077807a044403b807502ee11ac0e687350342368c35d8319027901de0bc8195018a31f2005c0f5007a1d6c3af87370dbe11ac0058fe680b301946d780031b5a36ac02c8d1100e312b401e88d680b300040e2878500b101960328d631e4200040328d63039236ac02ccbfd00b207aa032c36d0006015c00080651a22074c3c283f908c614c2032c06501322ff2032cdab01ea015c1e2803d1d161a6c34f86dd0e723f9c0bc807508e1002e0bc8074800736ac000806500ee000c6d28d6301ea015c1e2803d1d161a7c39c807100ea002c9268dae80eb0004212842d016631f2005c03d1b4a3a2c34f873901ea015c1e2800100ea002c63e80b3084a11c2005c03d1d161a7c39c80f5078a002c0be8da71aa6118c0e7853080eb00f443f4071807a000c6d28e8b0d361b746b180f502f23dd463e81951aa606bc0f140039ac6012403d80031a22043c94080e88007015c1f78da7089a0fd473d8bfd01ea0f1401e800103621e342598daf00fa1a6c995807100ea31f40018821018609dc13d8f6c80fb14a426f81b102f21b34999816f1aa501ee02b83ef1b4e11341fa8e7b17fa01446b180f5078a0124000813329be041c089810f1aa6340468880870f1a12cc6d7852909be01ec366816702fa31f4764843b1fed01ee5fe803d00021a6c061827b265601d463e8821248e09d47b640659b56015c1e28049007a00040328da500a20fd41f78bfd1b4e01ec296813303e636bc0838d110966523c010407b8f2e36ac5fe80f1007a05e40cd8c7d006e4cac34b86a3013642842128da906ba37dc307406580ca3c845fe4065800201640f681eb03860c7a02cc03d02f2066c02c4057809212f402b40599eea31f202bc0570092137202bcdad1eee012601e8dab009236b402b88b700020f6c1f48da517fa014403e40579b62012401e806500f60e3c05a83f100ae016447388ed000e05c408640599b6236b401e8fa11876016406e8daf1b9a12b468840578cce015c61d8d9e816b36c40248dad007a369c04e87af11ba))) (q (q (ReplayFast.packedGroup 6 0x423c1b241f38196033415f842a83a3511c71f834a827f29a48dd88c8805700ac25d80a10ca651ac09f8c4b1cee2214106842318e617342d3413f9896031629b85c9059d00ae0e8802b03a212ec32983cd02e641941b6847b209a353c834837f071e30f409f92151e2618dc06241d182e612ec68a926502e612ec0e884c716f214244a888d283a305cc46f850912a2230a015c4bb0aae130c01588c5133205ca098c0a103e6196c3c987650aae438c9ad88c502e60284329916717ea0bcc08681310412136c0e841f3814251c40f9830f13c2173457841f38f0629420f7d3590f8d07ae26883ae83d30be4802801883cf2e742c98ba08167014c1b08bd1075e3c5480280b3041a08242b0905b0cee184428f92f724c1078e86c88a2830b0c2c2e886f1030a4c420a6c687029a00920f0cf27024d07562e78765131d074e0038656839f025426d41cda7c637d205bc3e105ee02da0e4c7650abd01665e6805905810716284892c81934d7406440718c8a01c2075c0eb214102de14480b68387143424641bf81a239520dec51b193d06ee9b689c28373141c7e941b58a9653d20d8c5fd278506be3e88172835b15241fe41a18a8230ca047c08f1bf1067e108894083370f245fe4191800e3d820c7c6830c8e17dc63c418395520c4c5724181a5922ab20bfd447000105f61528f9682f709a4803409f8e7a1d3c04f41678b96414a0b2c5931c9241ec5d840638bba018a0add1c517f619220a8c2b7048505362ea801f0fda22020a2c02305be2c9a09ecd211836053c66e412985b6030a093c6830baa17cc65d8c7b0c11044e4c08b82812b134404a88ec821b04a40988940820721c464f4095820603d44738095000e163c113810d02e223a204ac4bb11ae33c4089810301ea239c0938519177612d404a841511be521c45587911d0a1e4c378888321e6496444985e92015049e25d88d719e21e4c3b2810301ea239c46185cf01d222ac430887f02e241f44744113820603d447388d70c7a12ec31685330a8e153c2a688e90b1e19543c987650f9e005c2ad88c306da53f419c41038206239c98d88e900c218a429988d70c7a12ec05086550f223a143cc877511d617ac34991f302261c942b884b1113a0b3460a41138bd61a4c8f98725042a4b641888a0305e9040e46b863d0976028432a87930eca459c47540f7871e316207ac38f0fcd03a614483e0816315a483d9162810317ac5d88cb9231501fe08f81dd0d8d01364cb8608801301340048f0b0d02145403f8081278e1054343925d0162032c5b14081809a1454040407f809a145403f80818096497203fc04d00123c2c9e3841501ea0024785851521a61a0402693c7082a042c208803300fe044c14281fd20064c0c181407f809a0024785851521a61a1c2ef847b20823bac085808100fe484c3dd8911081a10447c594fd022649747bc860a8103002428a90d3009a3bac081407f9e16013423d8eeb0d061a1c0ed8f1d00121a04909821316c63b0406580b1174a2eec03f89b70b2101fe0ed8b9f15d2076c9098d5d13ee459c1818a610eda0c44a3f404d80123c2c28a90d30d0e013423d839507060e5c1c48595021601fc3dd94231aba2d8c18180df0f8101fe28a8f0b21a601341cb8383001211ec1ca83890b2a1a1c3418bdd01d240442068f8b0c16020407b807f022b136c3c340f79aba2262074c04d07120e5428a90d3070611ec2ca80e901ed044e126921e81ef002434085150bbe2f8427d911b01ed042e01689c4820721d476f41018682519207eca3524f903d627c8ede809b177c00480f5009903de2ef91dd09e503d634082dd00a602c410b80e9882a10342088ebd1fc20c12026c0e90a2a0132074cf0b0d0603a4063817300121a0434380f5014224745d587a90ed22eac063817306da014c6ae8303062203dc4fe8a6703fe2bba07bd099174903d6785836d00121a04343868300a635741818311018e05cc07a810101ee03f462d890513c104067fd865b0f261d9452d916714bd03f607b817303fe451c94a863919d643fc1e540f7928e29fc2e685d10d222e1a07ac91d1756303c57481ff13ed03a628a91b521a608ea071c1fb1d710026071851521a603d407480fd015e02b407b84f5001103f607180f504e603f207fc2e9040103f697380e881ef3fdc9a2848281c703dc20880e909ee024c07140f781d21044206802d00363f8468340e98a2a023c074851509f6120404780f5015a46d47ed40f58bbe085a074c515236a104497d40e38612091ca6a40c98a824f4c103820f26be106401940c5814242a2061c21b000102d61d38f890bba45148f78367052502ce02983a109a20e9204fc47710e5026e31d876f0ae502667cc8e5480fb44c444c405781322a3c04d92f100ae01f417e809d85b6000204dc07d26f6015a02cc3ef0541015e02c8a430bc201f43418a8f15a2015c3da918b00f717a430340578ef2016452185e100fa015c03d8b650c661a0c568817327be2da48b885370ec20c344ab8f071a962c945ad84050b5e16a411e85e91132182204ccf2700f9015e5688a8f13aa0b6c9788b6700b2290c1068b650b26015a03ec9d500f62d945b5807307c22a3c5688313097e086402c8a430b3a1c942f48d6e80f701641068a4280e70164521807316d22dac1068b6522e214dc167407396d6) (ReplayFast.packedGroup 6 0x94e05783e110ad077e05782110412083401486530106021404486870bba405c0a6917d033e44540ef824101423ae464642418a8203d4a15851e83bf1a1c04181750216068e18f8cf4831302bc0038083010e022c04291bf05ee3064102907d0ab22174299864f0c5e06246aa8c9b032a11620c4c64f259e34fc01940c983223ffc80040af8346032440387f5015e0c34043808501120aac12081df04c219ac0c486d50e223dca120c241015d077e37a870f1ee503260648087011621340ef86d10e9a13b442241df819202bc426850b03be20641868087010a0624120c1dd0f9902be05787d884432b3c5f541e58c662fba064c1df1032079405780830fe2032441688570b9e1f6418685110c66021c04580850f5219c439686d7086a062c1b68375023a410402b41e58346218c43480af011602249b385050fb20c34892820d10ad068e0ef8818824b4124105824709064ac2057c86903be068c0428089015e193478182f929720c8c09283090d5e3212092c64d05f252e4043808b060204946aa41ab8606093c5678220815f068c40c80af100e203c3fa8845109a148c8bc41a3815e009404181e5139d04963268083010e0214781812505f231ac8888e9f1e2102be95c81ab04b6094c05781a322be090420f89551f2e193484d42419e062b3a0d1c0af04a606ac13d8ea3010a096c803836b0842107c1b480cd08c2447c903827d16ae192c42e822f04824b641648f510cbe068a13ec0850112323c645867b190d09ee043808501123a6c656824b18d106ae057808504b6094c0458089191231bc180824b194a09ec88f81ab18ee1414043808b01122064416884d10c60cac2e5861484f702bc042808b18de02246448301194a05a404193671f0e064c6498c77065a206212dc0af04b609f4637425b84a602bc12d827b06d610841b49207159e0c1413ec19726cd09ee2308d6e84b70214044841f04960b1c64242538a2e4d9a057c253015e1a0c2f094431a960834416825b0b96173c818886c84b7215c0b980870116021442680571ff20dd482741e59e0604940f2425383324d9a120cc81196a15bc65541df90d244cc17e937b05b6217440780c30fe9009e013802f13a2500a0bec17d1e4e2e8a0bec17d03be09041888252848305f412081df1ca217a4012801f0f95094e00f830283bf06440be825303be27cc1558a5c83bf1e74389834902fa24641298f7d066905f631c800702fa09ec32b87930eca459c3c88e85041a077c599825b171109ee10681df170905f610681df170a06443ce87130f223a1431c85e704a6001c3cb827b0496257480391a7243e0c4472885e90b823a54207866d01c20cbc053817c84f708340ef8b8904ef001c6ff819084eb147440e42658c72096e4ae801684af4f8c0f1424194ba03b45cd41df83220d240ef824103522e3c63281730c0509060ef8191001209044bc94ff172909060ef800903221e4474282530ca6095c8038e7105c2090212bc2570b9225cc18688c10d19095e5cc94ff12fd077e0c8879304a618c43cb82050416077c12b89791692096c1869227174e0966125885f2061095e003825303221e4c3b282570056096212dcb9513f6180a0efc349000e0644105820504aa194c3cb81a903be04bc73e851b094621c40de84da83bf194c605860316be2cf443b81de84b3360c8b3855f169e0db41ba886116e6078c4bf425783221e447428639000e257400b8b4284a70d2457241df9746298c0d48b9482e3092c2ed900720621ecc2e04055897e01541f0890a80ab077c02a84bf044e03b40b88a3880ab167402b8375030a05cc0768ffb00aa261a0efc227043212fc1f080ed0c72195c3c981df03aa015a0efc8131471061625f817184320f8440940ed81da077c0c282550aa605c425f81910f26039412984231296095c9ec8009117e3bc49ad425791e63bc449e425384aa0394129894b0f7e114c7888bba84a70954072865309b6252c3cb85190012114c1288b6f10fa0e5ca604221854608820b8c1df24d205c2120c99113fe0c441d441718ba2077c7ad825502e2007c4c88303062246f48bb41df81da06140ef830b126e03b40ef830b252a40743c9873d02e6095402b8ad527b6180c561868115b1077e12a8241097e08643dc81de81db0f8412a855301d9090600381730ba2451a0efc3e103be18e40b985d10aa634320efc5d106163d6c57240ab8a3a176462e8449015609020c2c179097e001c18785d104aa154c6018511030a306417b91bf2596084c0fe913702e612fc7ad80070a6e27644608b4303be2e820c2c30f0ba212fc0038c031eb63d840b985d10f261e743b287130ab214cc129818526ca37f45724185830a3dca129c173117e37f44f940e584a612fc2e7800701ca095c1878da084af039412984bf000e23fc49b830b05560644132879281cb094c48a84bf0b9e14446ec80e484a7296c2e98425242a0f2c31886710ec21c4c3c982531d22488c5714253927224049f381911251093618e834e849300c42ed854f049208fa101c797040600ca121c2231ae20a2c167424181261d1a11fc5bf245a170a11dc821123e26f2115d2af0779088e50c88ec842f4d8c012420f804a0a12103c5350b2623da101c1fb234a3b82100c22d01be08aa0fac1471696006c6c441c38fbe18840e141a38346)) (q (ReplayFast.packedGroup 6 0x3864679841d007638f48908e2880a312ec015840126ba3fbc1c992611d45006e00d80511e4e500445b802903da251426d80cf1af22fe46c982c702ba3342028cf272802014400d8f27019f001c58a4051803622dc4de802909b60f346278e35058e033c1f18ce105c645b488f93a3017d006e028801b01aa500417540d583a6014400d9401069a3c9c26d405180a20be47df801b022901467df849900370354028801b0a9e4efc128845c803701443cb835b1c22072400d8bc503be2cbc2da93bf03623e9a0efcbc500360d6c2a38541045501461ad8e1100a2077c0e48bb72466042c08c816b0c5e15849de41dfa77e11941ad8ad3077d01461ad82170f2e38440ef830900a208341028053212e0e8c08c84db140d0146184835b0f2e01440888fda842f1e5c17c8f03041a20e44e88a8c83bf0d6c70882470392006c1ad820d1e2202e41d183a10a3251420e4c797212d035641f80d50392074e17c84da8393500448f41a38d0a2caa0c4d1c900f901261068687034601220b6c241208505a62918a9882ab459c5cc8a571c9227b209dc8df03ba2b62091c217185d03a6a4b8a968193082c73e409d85fa4dec04e40bf817e08c411b8dca817f34146fd40bd846a343a05dc6250e9502e61378d5c816b1e5c086838f0412084400886770cea4c6405a40a58a3a007400d9413225602940b481f0815f05bc433408b8d0e460c1c580b481130c2c1034087861e081a042c5932902072450f8762810713545d8401791aa276a006c0af002e1e4c0c880830fca020c00b87b50f26032405780e9064e194c31f86570626462c81785e9001a159c2b580850f9608bc007c2ff0001003600b879301d202bc73f870b0e0603242d180b9001e003405f80bb017a17c43c087070d761b8c37f821f05a612b409d815502460cca042c0af002e1e4c8d887f8810702bc07480170f26203c31f86570b42167473f80c928ba21742a387b50e16462c9f385e920161ff440480f51ff5005e04180c901d20c9c00b88130109005e00b8252810b02bc041820d01d20c9c00b80c90bfe12fc13e4017802e020e37880e9010a0224403830b04ba0aac3fa40178192092c5de816d0416401c041820503a60b2400b851b1ade21c482e82a3067624ca00bc16d040a074c1648083041639f40649031200e0c44057824b0f223a143a781df02ea096c317854710ba0624043858f015e0324041820b040a39f4317854710ba18ec29980171e2e20a42918826810f0834043808b180e13b442841898192020c1058e7d0c5e151c42e8533015e08343b28089067206241b68389000e156c58794091bba0eac423425b85c206220efc1d3059203241258bbd041640c480385db01063ff4499817705460cec8a641d38192020c0978c4929f9062607483270d7e02ba0b6c16d0312074c0ef820d1079077e057865303a605b44128073044d074e0b681890e9e021c0458ff903a6096c0ef8851019203a40578083040a082c3f7859d200e092c188903112b600cc0b587c90fae13346a0425b8116021c3a78ff9105203240418221840a082c12c41df8192020c3f841d3841a06263a780870116077c7fc81890116021c3a78ff90de203a404280890616097415581d283bf1bc4074808501122004185825d05561faa0e9c7e900121fba0c4c7ff0012200a0b6c7911d0a05b40e986f10312201a0e9c08b010e1d3c0e98ff9019202bc041820d04164c7c428857f0bd23ff4125887a83a71bc441e8189041a20020c4c0e9010a0224185938a82db10943c88e850e561bc407480af010a02242e7825b02da12fc405918b0bd20624400830b04c5062606480e9064e176c1259007209608820b6c0af000e1cac12d85cf0f3a1c4c06480e9010605b40c491470a221f5458c816f1afa0c241288c5283130324074830b061a200482587d482db02bc00385cf0f223a143ca80c901d218c441b930f0616099440040c982da02bc074832703b60324431416d90c602bc074832703b605b43bd8795032105b605780e9064e076c0c4885d0c9e18c4043808b011205b40e988310322172c3c985af0e9e14cc3108e8d10a235a441e94e30a1a1f743b0830b035220220e9c0af01d20c9c0ed864f0142022c04280890a7e41b40e98b571bbe32bc136900283a702bc074832703b6020ca03928c82db02bc074832703b6062442e8083010e022c04481df0a66186c31081d30f261d3c130943302da05cc2f484eb212616b42e69407041a200a130c0870116002442884ed108d077e0c4885d011602242d885e910ae05b62ef80af01d20c9c0ed864f010614fc81f8ad31be649840b681c38f8e182a0c4c08b011245a20b6c0af0142022c0448edb1bbd03a605780e903be05b405081c304c24624408416d903203a4057818903be05b40748819015e098413d827d90ba51743fc427b8d0e517c68441df83be20620b6c8190052070c53a816d015e20640748f6128ba02840a0885c82db02bc318808301121fe43f4820d033e1f840b691c50fa509860748253832202ba0e1c0e9103202bc0c4c19107c103a640c80af0f261d9439e877903be094c53a8857200203a405783e1183204748df80071066173c0e1818920fa2104109885d08f648f212dc08b010a173c82242538d0e094c84091c7237e0bdc60c8d5d03de3c44137940d1cb5) (ReplayFast.packedGroup 6 0x4692021c2ff1ce1003616581db097e00340218b9b13e22b241558a5b048a191a021c2cb00860c34883870d0f2a39fc16584bf1ced010e25f897080431c1c3ae804300a2016c169400d859612fc09084bf0c7e195c3ce87130f221c043cc877506261c942f6917710a625c41868d19065e07740ec800d0d7627c410d8ee705a6188c16280210ae904862cb89f0823345bc473411786ea493a084c0b5003503f606e80cd19e903be69e80ed1ff503660ee8d332216346204dc5e92a05020e07e80831621022631985d103fd020e00d8a7d010617ac04d89bd0092036458740839626026c04180290036063a041c09b009226f40418b0f01de022451540ef80522ada041c5050106416404d4083813619dc02492b30baa2c3c07e8f27137a020c077810914f22bdc0b28af481df26f404d8f2701fa012458786330052171c04180ef157633e454040ef810626f404d8f2700922c3c0148117011229b2041c9bd01363c9c07e85e10baa171c5028a2f146203bc0414109937a042404d850d0a220464090821b075e000208bc9bd0136012458785d500521ba408b8abc824303f404d8afd0922252208cc09b1e4e29ec2488920822f26f404d8f2701fa0124587802914da059455d4109813600a4793942281fb09fc04d40f1875e19a2077c6770136164c82d8b0e8153028c054900704d240c4681816b1f3102ce014801b03b5026e00d8b1509e202cc58a801b013502ce58a8003841a006c01488b90005026e02a8b0e80bf015c32c8543091101763f1814f292604f202cc49b0ead00e60b98b8d013e015a00bc0390c6a177400b931900ad005e09a85dd064e18d400b40398bba016401c8173263250cc09a921c80b308345d285cd14c100e601c820d14c100e618586710e264f9c4fb400f803e2202001c0030cea012409a801b0bba18c40ed86390a821f9c16d836d0072016402e8f0d0f261e7439e8713001e415c18989270626388454290bd0012015c1eb92d4801f006c0078a0b0436297202ec2110412006c3cb84bb00ba03f44478f3b1ed6415a02ed2fd29fa530202cc049137a127c0248135120a00e400d8aaf133d00e64d6801b15ca29c4024801b05b60bfc874400381e202cc2ee80590c0e17a4001801b269626b400d8a710c721f9c2a085dd165e2b942cb945d21d2086c8a587250f220b1c04d82391b8a302466c81c106321c04311853b0a7a017422b803901de0b64084805e81e302cc2ee86070bd2006c078811700e20c4c39285970b4228ba08bc01b1552012409a801b28ba1e743898a0b124e0aaca5d889c81e326f44cf8313062a1c92059c5dd00b2150430385e90fce2cbc00d934b00922e8c0598049003627dc0248a61009201c455640b38006012400d8abf136a29dc2cc9431043630241e98dc680b3012400d81db15d2016424381730c6a012409a801b03b624745d180b3140226949058992816701240598a1114d628cc2cc80808167012415580b30f521e8c907877d1d0a496c55840b3809217345d240598bba006c0ed8049026a005e00d940103da039c1118bed0f2e0b2400b820925fa53f2024c05901e20afc0598e4b05fa1e5c1048211033e00bc1648df729be0122083c8a5226902ce01480599e4e03c41068d0b21361a0c2ee80590fce038c181405981e20834685909b00b24bdc34180b304220c1410483ed070e537a059c0f1041a4bdc7d58d0b0bba1a0c7bd939f2136045c1648107023202cc32f8fa1003104661c583ae822f1a0c0908439208504566208d3b02a63612083c01f0d6e0092078c5dd0d06184202cc0591f3d023e8da808e81d73e0c60e40bf853a46dc9cb400b817e002a06ac16f285e145ca0940cf8a7e033c030801a819f14fc32780070ca6006c104821100760b1c26b8cbd19fa1e5c93081ad0a5200cc7398bf725b2260c6a38eaf183d02362b38313043605fc704400d801a1ca202fc00d0d11014600686b28087003435a403d8eae23b201dc53f228a00ec1c9864f0a7e06d42b180cf223900ee327900d070200ec3cb928d000e14fc1f7866700a23a7a01dc53f00764be402f80431c3e06d401e80eb07f5010e06a803b807a14fc32783b70b02379c021853f00760fbc8a2403b807600f48c191af1c5238bc327853f0b02379c33380f10bca0234330883481e32f342b383f118520f1401e858100020b2c2b1838f1c6a199c29f906d20d6316c80188211bae3db40fb8ca30dc21a54995403d807614fc32785871be62b4c11280f10a7e161c8c185d726ba3fbc81f803d09063a8a078ce2f0a7e161c8c191af020e0fbc1f880f0820f38a48c1853f2652159470c8cf30ce6109c71e90e716a103c629f85870cce1004437803d21ea014608b92cf178e23b201dc051007614fc0da92f91c3e03548a280eb80be30a42b18e2f01d638a423087a681d711341e28567265a0d6438e87210d561a8c35e838f0a7e193c94680f121ea1bf404684df19461024a39809701d503c61658107022e04649678d291aae338c0db814f0271035629f81b50c9e4d743f390f5019f4b3c164403b80a214fc8c1864f07720edc2c08de71c5e00ec0158043a6ba3a7a01dc3c50aa638d41f783f30fce3864614841d007603c40218e2880a314fc8c183c50aa6193c71c85871be62b4c02f83b9076e30a4717845100a238d41f793290fce)))) (q (q (q (ReplayFast.packedGroup 6 0x52e202cc79f1a4d010609c8059036a01bc02082fd29061344a844041836a0164020864b200a279c03781b702722e3454f8ad902e60c4c0744041836e01bc0da8139013a010406289e914a62b6c4788aa116ba0aac0388635241e17a48e88042818b0104062806f13ce04ec56e8909010e286a09dc9e7008206dc062806f027628245518923010d04ee4f38041018a01bc09d850f121e1ba45af413b8626279c03780e981122942020c1b7018a01bc0da805902720274074862b0c6e3c7c021819d0c6601044d5899d11060ecc3754041813a04e406281b7036a03a431b80590c563c7c0378043033a01045518add14aa0e7c09d4041813a04e406281b7036a03a431b80590c563c7c0378043033a13440208593038229bc5608a1b0436025c16d8c82838304e40378043036e03140e08a090736021a0e0c63300de0274374831311221b9ca58419d93d22b6c4708b9515422cec18981dd04364fd430c870881d306d48028058818b06d449a80c51e4e2492062c8fd00de244ca38917880df06d402c809d018a06740db81c126f61a0c98a81e126fa51047cf82a50bd212ec0378935124a51c489f406f80de2b6489f8a9e80df05cc5c892db25b2172408f902301d2184c03785428383402456c81b7018a06d404e931523a20a942f481c124a22a8a0e0c641036e027496a913c836f3c9c0da419d82722e32062c139171a40240da8f27031e03120b0c5cf28d103160da8f270c664ff456c896716722fa49fa88de80b30314041801b005201644b789ef15c2039c476806d03ba50045f6819d059104ee189808880b30164014801b010604e40e0813b12d22a8456d88e116ba077403684cb023e05843618d18827704ec04e8059119a07040db8879010600a4454895911ca006c44d83130112063c448413b80b20704014808300da072449a890900ae0dcc265811f02761b1a0e4c1c903ba259a0e4c08300b2070403681b7005250040f68bf8838300a400d8083027223f44f489ab13a623e44ce888303ba0dcc265811f1dfe34620dbc0290036020c09c809d0b3e25a45508adb11c22d7418981dd0996047c03691df066101660418139036e01642cf859904fe2e5202cc0590052006c09c88fd131227a44d5899d1106174431981dd117e3cd20dbc029075e14a40f68d791c6e04eca384059810604e402c88e11106167c29492d9075e38da02cd4010052006c09c86830bc203c41d781b70cf207b402c4019803600620dbc1eb004e051a0dac0c5172504e60628049172502ce2ee942b23060e2c1c28541144e162c6c84003800602ca062c6390f2e03142a984bf000e064432e87911d0a06d40db85db200e092c4ae831106460c847288ce90bd23a542e081ed0272103c07082bd193906de06281b701da1b9a0dbc0c5097e06443c9809d23fe29420dacb91018a09dc25f40c5971a0314059809d041a08245ed8edf038206dc52b81b52306295489485eb06060c442cd41c1841a02cc04e81b70d1a17342e98b3f23060e2c51384410b16464c40b41b782e633bc46240c5818a006c0148003001a2a82062cb8d02da15042eb820d0c62451407a942b06da378c01a823d018a23f44c4815b138d031631880c50b2e29544b58add1c422cf2062c8c50c6202748a38b231086258452591c51659027604e81c903820c3456d830f2012294a04ec0c5013a07041868ae1061e402452c40c583820c340e484bf018a39c460081b715bd031625f81910f223a1400381c1061a0c3c33682f7143606b40628ade838302740e4896912de12fc0e0865d126907061858913013a25bc0e48969097e06443c88e8511fa167433681ad018a25b20d6c639055902764b381ad013a40240e0409d91fa0724177809d26f6249410d896a83a7086c04e41c983b2083448981c912da0c2c0e9893483b308340e4830f061a295c50d81d3805205b6343816c83830c3c1868a1b0ca64dec0ec81c0839308340e481d303820764024896e83b30c3c1868a591312286c899809d043628220e9c1d3061e0c3452c937b1435074e489896f06164dec49a41c98b461e5c33680b30c720834050820917b60b2432b87930f221cf43bc8e8524b607044438967061e29045258d331121070652a830f12d506de0c887930eca168c0509167036e25a4186865d15b506de33681910f223a143c987790b460834104925b19864a340be41b58b4602848a385cb146e083459d40c58b4603120d6c30d15b106262e585c90cd619b4385870d0da61e540c88b4d11da25f45dd81dd030e047c5b8416585ee4dd41888c6d1ca104e606b8065026b035c10587970b9e04fc8039031062239442f48ffd02ea04d2090c8c5024218a432781391cc605940ae817f81ca24ba0b2c1910f223a143c987790eca001c0be907d24b62e720aed0070496388c191802f235504e609f8a4901ad048600381210cda04fc7388035075218e418881350b9e35c48078ae2826b001c3ed947125b2234c6a08ac282431e5c46281910f261d940038e63024204d48b3855919d614cc10280c90c5d04d60f68529000e2fd46b88d96824306443c98765000e39c401a83a902fa0c4483e8bf50fb5010e52394050ba228da006c2cb03b61754021800d097e2b1407290070496016e8e481891dc9010e00482cb03b6194c02140518a9e00b41288b1b279e) (ReplayFast.packedGroup 6 0x1c0c887930eca02bc3a780bf105e412c0209007025640c20bdc65300e5055628c8447002104be2f3879727be092c0bd808f12b60ef420785f508d103be2078fc4817f02fc13b8226817f02dc13a80bf044e04e404e8009008225d432980730c7215e206ac065016d02fe06a8139016e027432984d702aa02fc564826d27f102fe07785e7025e09b42c58441017e1832097ccb119d20fe2077c5e71f12099c1fc8ac91961035609c809d28d60024113836d03221e4c39e804107ae194c0d540b7816e0352076c4fb0081035607680ef02e6035448a851102fe28e206ac05501da03bc0b9866b03221e5406a863124d201040bf812e81df194c07781ad0b9e01540768a39122a224c00480410c7245bc0d5c17f00e503be0d685cf035601540c8879d0e26001c2a980ed01aa06cc0208a39143a03bc188832f23aa1c92077c79703221e4c39e8653060a0c0c4c2816b04a203bc03992a7015506ce3409462835b015400380d5228d06ae02a81910f2603b406a8631035646a452f41ab804a05cc0bf805503221e4c3b2800722ce30f20d2c97b154a317c446417f813a04e2097d30f147104ae0b1816b060233ec7fc40d582fe06443c9873d0eca001c097866f0cda035450b86c5099a1564310848b023e06b206ac17f03221e4c3b28007025e19b42a9812b280632a47ad855902fa14cc327862f090a1a0406a412b858e04ac0bf866d0aa6084c0fc8f5b13b205f20bfc5530ca6086425f82ff139e0b249ac8ca9009e084c0fe81aa825f19b42a986530272027402a80ed000e06443c9876502fe4af409793e50a3607340e78c71034a4fb495b84930366084c895804b008a447c97584c5147106ce02081910f261d3c003866f003a35747c781fd25260abc0b1831109d60094201910f0b8902be2e7898e801f02bc00740438bae3fbc20b80430c0d06b60768914833b00244158221147d062653a804082bf08342f382791132006c04e80c7054a0c240b1830306222e940af8aef12fa2dc4186850f065e0624750415f841a179c13c8303052a2ef41528311061214dc0af876d033a1c4c49f8243066506762e4820d0bce09e444c801b013a031c3cb830902c608143b18e850e9a1ddca3e8ba30c9e06742248445212e100c0ba804112be49fc275419d8ed214143d4830d15d1057e2f3909906da11242c584410a2a464c79e860682ab104c40a895a82770b9c09cc01b0005040e04e801a81e70bfc11181ed1aed0276004809c81d30bdc4ec409d813a01e45dd409d813a0e241fd8edb0969027607485d9177201e41c48ac9013a0fea074c0e90a320e242ec844717720944025801081d30e2428c85d9087e111c209825129f9030e2b68d64813b0e2428c88a6811f176c3cb9007049605ec75b894e811b194c2a0815e8103145402040759cd60102001c00300aa0082036d2111f45008603a802903b6194c4c68021001a24a403681dd113d008601486532146008203ac0290ca6008453990a3001901b60068f610f3a1c4c31c892914e60c344d081db201e3dcc98f8a0c80430084014808326a240743c88e8503b601b444f88ad2316003418585e91ade2252010c02901064d44329901d0f3a1c4c3c887011d0a0bfc0ed85a300da227c1a188ad1e1e212c8a9832f1106263422d8283036603cc01084dd011a17c2036caa701064d4480e879d0e2601d403683130f3627c2036c02901064d4432982ff135e500403684dd184901d6014800d1026076a02cc31300e23eec12f40438a82175c81f86750fce4e14047403f807e35b2020c0430092010456c80430d0a0bbc17e937b03a201d402c8a9713ba030c5bf407580864dec441889b03a6238a02cca9f00861a140e88529026e01644f380c3132101060208b8d0092010a020c0431e4e010454f40638496176c181824f159e0a8c5f5404193ce01d40408b9100c60b2c0208327102501d602083270596018c4098b8f00ea2e44021806326ce010c7cf864b228607a425d8057013a42643b5874310450276020805706ea4bfa03ac075008502062c9808080c7018c28280430d0652240204075a2863e7c0f5817280c70c4c528808913cd010e074806300822e4c02181db00ea09540078b8c80eb01d45c980e90086076c409804080eb018c5c980e90086076c020800f14a5018e5c980550087018c1068b8d008609dc5c94063813a010e03a8041004a01040318075172606443c980e90c6205cc0078a5101da476c3b08043003603a45c980410baa03b456d879703221e74389838d06fa240c188884e80c701d45c9806301da2942031c0410f2e018c5c64075808201d428d8103003501d603a8275008101d61068b93008204e45cb813b00ea35ba09ccb9303221e4c0038139006a2cfc0ea8b6082732e4c003820d027206443c88e850f261d940d6817d167e50845b04139972604e42f48725062204ec80393fc8277401c5cb4139808204e46b78b96827301046b793fc81d303a409c8b9307c2159c0c887930eca001c2a980411eb601940aa89eb008504e65c980e907c201945c980e907c2154c02081390c9e0bdc5d44139972603a40768a5481d300a40208b8d01d250b40748b8d008208349ae8d250a82175c00f823e81d32e3410680250081031615d884904963e5c0cc8308813b01042d1802480df0bdc1a4831b0c9e)) (q (ReplayFast.packedGroup 6 0x2a5203ac00313ed01ce0018a6080cb000c512406180062ab202fc003127d01660018a4e80ab000c4f240438006264a01cc003136900d600189648023000c4ed400f80062e92006d2850081001e23d80408007194c0038003001a0834007400d802200340038003006a00e43cb85d5139e500c00f8303049e2b3c8e482a3037e02645f5854f00a602aa01cc0030baa001c8fc8797279a145ca018ca9003e2bec11f83090c5a18a40c98199262604147db8d38806b00440038003006a4f3400f830306120cdc0cb82c8806b0044003801f001a2262008c00d000e000c0628812801b000c2ea8139000e000c0c887930e9e004400f81910f261d3c0018139000e0c24181816302d605bc18880411ca217a42df85c1001a22ea008c7972096092c05490310082469c7cb816302d63e1c2fa8d031ffa1704006c62d0722100c7fc8056800f00340038165006a0044003820d000600340c887930e9e0154818812102c6019201ac007040a082c001879704b1001e008800d000e00e401a80d7008500d63298035001a001c09c800326ba15040cf80f5181a0b1c5fb811a807300d400185d5001a001c32982f7202e144c606403580061754008800d027200d48df816d19523574109854f047d00d6008800d000606443c9873d000e04e432981ed006a15048a2808d01ea16dc294836d1ce6364c02f92d903ba51c201ac04103221e4c39e800700aa010c0728121034a2532010c02f033e32a2008c139013a00340c8879d0e26001c04580550ca600440598d3d00e6296c03a8d711ee62b8a008c00d0006015409c809d041a194c31c885900e6239c4b8916f0fe20102006c00d0022000c2a0935d027205b4343917d01fa463408380e0801b0044106800d0042246400185410bae04e40458631228a02cc07a817306da297401a86f70072174c5444039801a000c04580590ba62d0a01ac93b02b62b1a010c021054a022c006800300220b6c10482110a824d7409c8653228a0e0401a40218022083404580211142165c31c8139016613247b38a850ba6282a010c597224d004604580550042165c712900900210086006805517350046006808b00aa27e402a8f610f261cf409c8011013a25c402b80090082239c69e8c5e80230154006808b13f2035c02a92151c2900360308011004200e4001805502821ee400680e5150d00860088055007200840018653013a376c80e87930e9e333c0b98403082a01045fa8bfe80cb01040b98bf509ce4dc45aa4061a7be000a021c0550796043201cc0610022000c32785470c5e333c201847303221e4c3a78055008635a4020922f0071010e32785470c5e1754239819102e6010c66785470c9e18bc27c8ac9192a0c147a0935880c3000c2a3864f0c5e11cc0c887930e9e004402a8139013a17cc6679461080605cc01c804080871e4474287930e9e01540208bf509ca100c8ae8ff280732fd4272403585fe00cc164882102223d8c833402b846a3092008c003159217cc0fd81392306010c01a4003800600e4008802b02720bdc60c83e500c1000e015820d005600e409d8065005600e432980030216353c90986511445000e008802b0072000c1c780a1042208243cb8e7d17b6129416484a709760ae433a824d0262400c70b4065805600e498d8002807300ac1068025002200e401585dd000602bc80b851f0f2e019201cc0110142194c03b4011805617740ed802b041a06443c88e850f261de400886750a0a00e407180f71cc6009406740f783b6064440d863923b219fa01cc20d0272147405940118056083409c8039016600e40ed802b04120844106813903221e4474287930ef2004407b866d019f33ac92d80cf123103de10681db2512398a032c10b033d00460d78010807338ac015c13900ca00ac01c809d147603dc02a80a1021b48548a340f780ca00ac07b403980ca00ac01c817300aa028470a403980ca00ac4a38a3b007204e203acc1914ea047403a40f780aa2c22032c02b00ca40240ed406580aa25c405081390072485409f9147061a019457140398c720154004809d0082046402b402b804a028402a8f610f2603dc0048c65005600e207bc0a100aa3d843c9874f173a00942f08b4101ee405c45a851700ae01045fa81c481ef028402a8f6101ee06a4020860316f903de0b99269245d02fe15e943c816f003c01240af8166000a045c13900aa022c4d689f10fee0834108820913160c2c05b89f50b9a02bc282801182e604341c78010816f01544f8854101ea50ac0b989c90ba602ba045c6870272015432989f1041a022c4c589c92086174c28280af061e053447f40af8c723d9c91280f70e75015602a80af026a11ec23f847d016e082c1014055817e01540c880af016e1e4c3b280070b9e095a09ac055017e173c00381910f261d942ac907d0a66424c0be40d5a082010205fc0d5015e02fc05b8135116a2b0a09ac4bf017e02dc06a80651585035609a80d51ec21e4c3b280bf22ce2d1209ac0d5017e02bc05b8135200e0c443ed87250bd23ee40bd9185008105ee3cb921304b104d605b8327102612fa06ac00700a902be05b818502f602fc06a800703221e4c3b2817f015e2b0c00381910f261d9405780bf129606443c9830d198e02fc2a9813482ff001c0c887930eca015c0579167017e2d1405b820b00ae) (ReplayFast.packedGroup 6 0x14181823d0a6e40d400e80f7096d007630e847909c20072019cad5061a00d2018cedf00422edc997402d9ada307487681590286337a010c02d1dc207ec5de932e803f045c05b800d801a008400f80330006174431980c506161bdc03a401d81fa035a006c117003a00c4098800d042500c608b87b90049007600f93c9014900369e4804100ae003400f81170f2e009401980030ba218cc00e802d00622c6c12894191206058c201812b01461d4418587671c9200e2020d3c9001a03dc3508041013a2ad2020c09d003e045c3cb80250b2206c45648ccf04a2104c509862b06e216ea010c173022e009407481af0081007e8fc81170cca02b407380250baa00343cb892b0d0e4f342ea94030042007c163830322260c2407f81990c1a17d47db947b020a0114a0c40ad822e00949e682c926b2065c18440a38a0e3a62020c0a7000e04b428d80a701462c6ca7992928067045c039400d814e1e5c04f8117004a00340578041017e119c2de400d822e009404f80a31636504c01993850019028e05180ad017d049686c851b014e001c05f8b1b025a02b410e411984e2333208bc117014e045208bc2750142045c01e800e822f0834001827501d2001429b81170ea61df48438166822f10148ce80ce822b00141824041814e027c020410b82224cba05dc0bb0d1d03fe19b82c881cb03946c08d8f01922fca072c0ff01ca020c5fc40ff97e203846c340ed813603b207ecf5515a903ee2c9807481f318cc5a189731396052c0b040f59336164c54d40ef81ca38ba074c5090141020e1e8808281cb0f4c04140e187d6020a064c3d90105030e1d58082808313fc02040bf8a020102058c415008102be20b8040815b106402040a982ea0102053c16f0081028e2408040813f145c020409b8a26010204ac0e91831024e34381f28123141c04f408f81a603f2031c063288d021631a8a1480c70a7c07f405b8a1230da028c11f0275012e722813a801303d400480e4807b00148034037805204d2013c59301610016031820d012240240028009013a006c6328bbd061205dc17f8026800b018c002820d0006024401b8311201200f43cb80750416006c10280c9009624340de404b801e028409a80bf02620dbc327887b16ae01042948119013500f60318005041a000c0078091201217843cb805b03c60494184836d008204640b1924f014100160488ac9026217840288797064600147cb82bd1f0e430c04781bb1f6e15342e08cb1082e04646e140058122018c002805106120c8419187970bc202a46df8273009600f48a6817504b22f4c0fc833b104201d201ec0630122001402887970152470416e80cd009636fc184832320122b2409880370622092408c86af02ba072c01e86291e8247b461a803d0cea53040d08095026a0454061814480a30244031800520122b3c8e480512382412c0b8841b159219448884051a01202442f08050800b40242f0809d12b60214097817104ea0014028c151049d00160288093015a10ec019815502220012042c5e1057a4242031c0a302e6024418890090f2e0c241068163000602140928041014e018c00790fd00820464057811701c102fe2c983d4814f0244102879704160c24042816b006608340018075006e0c442f0801b027633a405f8269076a03e41b780ef026209e42c98195014d03e61af92a881df024400d82050f2e082c184808502d600cc01b85e119d202fc13483b506de04c47ab80ef032e0b1c302810081df0244106800300ea082c184808502d60dbc09885930bc233a409d80370622029e0a282c8810b0244105830900ea028c01b90090bc2016c04282a903960b247a0813b014e3b7426b8364814f04ec772827901f21fca042c20d00060814105807506121e5c42f814d10f6003c050805729da0dd404281308147024480485e100121e5c5de8309041a09d415481771d060b247a080a304f2029c07780fb04d20bfa07dcacf00364c0c56b8ef481df02442f080a304f2029c5de87971f6e182a051c009177a0c24804827502ee17841398e3101de0502048c09104961f1a04dc4051b1502461258037060203eca68820d0242000c0488125001e0c4404d813107aa164c0858f36813700dc18080fb0146057c04d40a38bc2028c8b981a682bf17e4305409b8622092c00780fb041a000c1808091047a00dc134826d05f6069c04d915481f74024125800f047a057c10680030c16039411e80fa82bf083400480f52012003c001860b01f717a442a80c1818a0c340454037a0124e6c01b90090182071c2f081f101f609e4163830122e649aa060d00903d900de80481ed038e40240af81f1223e03ec7cb800f040a05e463a90092392006c164820b024a0f144d480410a5e107c08c8e271c5a309c6508407080a00dc060415f838e4024991415b9cb20102001c003173d0536001819c8283000c0af41138006044a079c00301e5005e0018016807b000c01e413b800623b209cc003030104d600182228263000c5d14121800620aa08dc00312390466001923e821b000c566410b8006268a083c003147d03de001923a81eb000c91c40e580064872071c00310d503860018b5881af000c54e40cf80062e0a062c00315d102be0018b368157000c56540a180062d1a04cc003120d023600189528117000c4bb40778006))) (q (q (ReplayFast.packedGroup 6 0x134400c4035800a04940124033a0c6000a018c003000207ac00640078a36001c053815b017e0c2422f9103023100b60028ae4805700144d640298042000c268800d287e128a010c2c70001007e7938002802747fc372400580060bf4000c0031e4e000c00c800122861ebc2688035000a1e5c04988a4800b000c8a180490d06000400f91c9064a0b24127807d009e4abc05c804c8003007c018822d00020014010803113e6006400187af003e159c116801319da0404015917f005100ae00080051c1e16342b5802b0051004e00f8567045a001401680010ace004a016c5670006007c26880350c0241cc314802d006616e41278003009213440d1900905924f341fd950908723faa01ac0030d062b3c0479009041d00ce00180490d06180421581ef1f6100b6001804908ca4c5c30093591f61004e0098021262e0fbc1f98e051c0203ac703402b800a45fc70640298ace4c5c000800507de0fcc014802b1c1e15ac706402b800200b42b5802b1af100b66bd802ba936182a014c1d7005215ac6158d2b046a220a014c1d71c6e38647148c2911de38bc96b8454803f00a418e80030032036c00f82c920ce02a402780a7026613443d740298006037c06d80d1000a1a0c0198021110600a42a2916c8043383410a823329163e246f0401f8006036c015801f005a00849bd916d00524b5a010c01f0056008409491748067000416d8031a286000a00fc01f005500b60658f2d1ea20a54410402b81b6037c29580051c1600ac18e916c8057000c0028e0b1e5a000414a8de501960d445da8f51184e187c11888828053001401f802c8043036c06f852b02d20014705829b1baa036c7968001052a37940658149004245b419380290566309a014c1a3000500867a89262800b000c188830506060b2400c811103f600142689393032e00849b38f00804300643cb90f524ed007e29189de8033000c1d782c92202000c1d78019003e00f470f401f80060ebc00f803d00060ebc00c8c20803f000c1d780190192038470d401da572000a00dc55124be15dc13586068033006400182c9009e00a400d94230f2e007432583c123220334358807d047500767eb940906e2495406e843709d1005e7a88d608023130402b400d800619d407880030cee19d430886630c56161476e80030cea198c32586770c0e0ffc2328fa08013012400140058f5e000e001801f002202d4084800905fe0f3400b4003803a00240018005020d000e0048005001a01cc01080030c66002408d803900e9008600480c4803b004400e80f70d42007c04e8009003603ca00ec0090022027428c8007003a006ca118ca900da48443288d5d0606093c56787c0802f002426d8040801f001c076400980de40240088029016a0274083800f0ca2005c00f80090f2e04c4001802b0042425c06a80f700621d34019816326e2016402a8087006900ce0088029016a000c0078131013a041c0188e8505f64082018c76301f641f2010c021000e3b02015cca91e023c4c0108006802f004401480b52012500a007c011001e00a404e8e1c801f004401480b52012500c00f80310052007c8048011013a02d4001800f0a6e0484015803300e600243198011061e1ea43d580170dea1b5408e818b02c647d41314033803e022a015d009003e022c0088029013a01cc04b80a0802f2c0406a401180ea005c008868700662bfc0008cbd09ae2cac0158c0c806732f40088c19023a05cc804805700e601d4067803308ea000c965848b0e821da47248095026100ce00880291832038c34385dd0412067c01d810f045204ec26b8b2b181a00ac0cd401780ae004409d82f700c2033c5e584d7022600dc07b86a10066351400b91f903e900de00882f70276044c26b80cf179640240c480a100e6007c03591d718ce022a019c4c11a26169200bc11f01150046002807300ea004402180c5006e05cc01986f70c6a031c00b80770036007c059401780e2005c086403780ae05cc0088043006618d43d1874d006e333c20180b101ee06e201bc073026205cc0198011008618d43b0870b018a00dc001820700e900dea16843300ea00dc7b94043803e046a008c057003e004401980430156019402f809700be002408d86350f561b5409a80510319010e08d863500e600e600487610e1604d47b94011803e026400880330072010c185804b00a900ce01980450ba601ca022c0a1008a000c2e8803300e50116022800f0b9a083403940458866134c93a8433003600a4a1188b90262123c02281391b81011621980c3019d01060f681351ae900f601e80c90106308a01ec0ef185100ce8048005822e00241068003000a00f4181808b018a0c3411e800f10aa17a40e1401d841a000c01e800f0b920014319811700120c140b1801d023a04d401986710dae061c0454033822e030200ec0050606091c00e83050152082c04d8007007a129c58187c701da4b9c9c2401d808200cc081801c8083031402b8005060608f408b8009041a000c01e800f0b9204540b180c110aa18cc943867b026a10f2019c005060608f41068003007a003c29b811700120114020830d00660232022c005060608f408a8163041a000c01e800f0b92016c0504041801202ac019c1670efe1d547af8032803b045c060820d000618cc08a8163022e002401e800f0b92) (ReplayFast.packedGroup 6 0x258c01d8f950169000600d8001005e001c01b80690052007c0118003010612ec01980151556249c2e48b74802b11d432180230c66001c001808309760c4c09b80d923163a244ba87b50f6e51bc29b873d0ef2189c16b93db21aa0b0c16280148037002401780070052007c0118003010612ec007805b009a006c2fd80a1047a16ac3bd873f27b634cc02c801d00c900de04184bb0021008e0038023005f00bc4414023801e002404184bb13e20154006c05716f9001e004800d00462dfc003800f173600b400f8029155200cc06c89728053002401e402391d2003600680218052220a006c009003e012c024800d0b2603d402280370982015a006c04b008201ac0068021004500360008049001a007c02980af011e440c010813d012a02d40b48cff029e3522006c01f00020a9411b8231001a04740ac805d1932359a025c009003e000402080490436012c02d813700aa164c046404b843600c48c58313006a1edc3de82370e0a1c4c169815306650126015800b8026002a020c01f05b500a6474804900a1000600080138976020c007801300521304441804911d100a60048013003e12ec0418b7d13be2dfc0208a98802700a4028400180120044027800100b6007c00b8055008604dc025802d000600e4035801b17ce2f5c2fd823301421f1c5ec40018032000405c800900262df400f80090026004400b8a9900e2462c0258a4d0f6a2dfc3bc80031702172486a94e312c602d40488f9480270024027801108ea015c00f80170066004c03089271d12462c29187b50e7a025c9ed808112950186004804f0022015c023801f002e00cc0298475061a077403f934f0aaa2fe2009c047003e018418680d903ba004c5054061924e01c448a4033803e017c019801d28c500ce02f8061013e00ca030c4750a46021474492c480bf11d405a85231c9a3a243da873d01224f6c5424057801211d400f8017154e01c406c8e8914b625c491580b4809f00bc008404b8022159c2c9821b18aa4394604402f80a200bc024c009003e239c44e80418b2600d2017c02f11d100f600f8016805f00244738009003e005c001889d014e23ac3229155047a0c0c05082a300350046015800b8012011c00f8883001e005c4f8899f13be222c189918b01b202ec3da88ff0a464f6405a898a80030064041807700e600bc01e800100160044200403d87fe0062017c08313e6002403b8073189e020c01e8883002e31448728c050ada30fc1e1802f028e222c5f1403d8032010401c8303007a002a020c07700e618ac0418063012601f4005401180da0102003c0070021011e0038172807f01b48f7403b80da3a7201bc007152100ce0198024806b00c410d831323160b543db8623283d00a600380570982016a007c00700ad003601087e2800f01b400380870031001e0039401000e00a4037800d0942003c0668046801f001c037800d0052128c7ae806d26820c5c2678f8a800f0064003802900da01bc006807509424d04251807306fe3e8406980dd014600fc085806f00da01d403980a30609001e003800f262e006403783fe800f001c01b938508c6119c01a80e5016e02cc06180311cd2397c0708c44806b01bc61d400780da3f640038034806f014c03694c8805301b4315803700e9005e03d804f00960064014803116fe17842ea85c70092018404994470076009404c80b3002e27ca024c03106260094024805700be026c722406180622dfc2f085d5004a01ac059805326f223a2027c5e90035012e01885e91552006e01c806d015a02c42c4854b0a92182c00d80a48063007c05585eb00622aaa020c35b008100c601882cb0bd6002402d80ab009e018402581370436164c01c808d813a346a018c0310bd617a404680ab13e902369f3870d0e0a3b9c30c821b06260b4c3748009011a02f409b88e6817b00245c38b31006614140ff40318bd602f4018830d018202ae2ea807b80da01ea018c5e90bd60b2c2b3806d0012178404680ab0cf200c45ce8b8100ae27d40f38b4511d614d40088616817b02f418982cb0bd619042f4806d017e178430482a5227e0cbc38687130e0a1dcc05589f504360b4c29284b30cf2141404681e5166902fe2f48633017e171c2ef85d5147a225c9fa80c1804a246a05fc06d0c0d02f600485eb0bd201b405e8a2114c902f603682cb0bd2178430482bd00f90006100800080d701ac000405d8fc601740a78237017902e60378056816f016c61c88d6816b027c04b403b812600ea002c00501f1000e0f08002816700140a540b1a8a6000a057c00522d902b609380028157000c002818e815300140c1407d800a01f2053c00502ad029600288988147001456740a1800a093a04ec0051769026e00289188133001484e4097a6ce000a04ac0051df9024e00291c8811f001488f408da3a2000a045d3150005021e78d800281073e7c00140779e2a000a03ac663000501ce326800280df1344001406d8d06000a032c005126d01860028aec80bf001449d405b800a2b5202cc005158501560028ae280a700140f64051800a22aa027c005116101360028ae6809700144d94049800a22ba022c00514e5010e0028a708083000c0028ebb01be0334232936e807f240c091403d807a014c200403d8006099c0248d5c807700147f14039800a007ca1140378006)) (q (ReplayFast.packedGroup 3 0xc02383f307ea007c00a8029027e006c00387a31d0a4b740048019000a000c09f8083017218d402384bb0c8611d45bb92f30f61001e002800306160c340128914800b0014009800700160084007801f006200742c98033006a2a62003c00b0042003c0098007003b00240064007800e00140098015001600840078047003e164c01a8927150a0dd403f40058012007c5cd8aa9003a0054002401d801227cc0238b9b003e02a40448a5d11d2003c009802900be2dfa00dc0190bc200fa00ac0011f12022a003c0670003003c00d8007005200dc00f80230006000454c8b81231601c42e487b5149a1de4a7185e121aa) (q (ReplayFast.packedGroup 2 0x10c015801300b60e7409b800707ea005400b80590b9e0dd49ed8c61004e34dc3a0802d0be61df486a804c800f0004001801f0086014402d8137073a004c0158083005a086c01c8d16800b01e40004003800a020c25d8011003200240028083017212ec001800d11cd000e00080190012001404180b90c6a) (ReplayFast.packedGroup 0 0x320004004801f001e0014001805100aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29648 : (runProg 6 (evenMask 217) (s29648,get4 s29648 0) p29648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h82 h84 h90 h93 h94 h104 h107 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4215,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z5188 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6811,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2877 u127 127),(R Z7733 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4756 u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z5449,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6968,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4915 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1487 93),Z5670,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2346 u125 125),Z7175,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3572⟩,⟨⟨Z663,(R Z5060 u84 84),Z663,Z663⟩,⟨Z1741,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1741,Z1741⟩,⟨Z2658,(R Z7469 u104 104),Z2658,Z2658⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,Z5242,Z943,Z943⟩,⟨Z1922,(R Z6841 u28 28),Z1922,Z1922⟩,⟨(R u57 Z2945 57),(R Z7753 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z286,(R Z4809 u76 76),Z286,Z286⟩,⟨(R u71 Z1174 71),Z5482,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u122 122),(R Z6998 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3372⟩,⟨⟨(R Z461 u26 26),Z4954,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u93 Z1590 93),Z5703,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2401,(R Z7246 u116 116),Z2401,Z2401⟩,Z3647⟩,⟨⟨Z696,(R Z5096 u84 84),Z696,Z696⟩,⟨Z1761,(R (R Z5843 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2686,Z7585,Z2686,Z2686⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4575,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5269,Z1046,Z1046⟩,⟨(R Z1972 u104 104),Z6866,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7780 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4851 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),Z5600,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2246,Z7049,Z2246,Z2246⟩,Z3430⟩,⟨⟨Z531,Z4992,Z531,Z531⟩,⟨Z1649,(R (R Z5732 u48 48) u112 112),Z1649,Z1649⟩,⟨(R u121 Z2538 121),Z7280,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3712⟩,⟨⟨(R u7 Z725 7),(R Z5133 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),Z6733,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2769 u125 125),Z7614,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4658 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1100,(R (R Z5296 u48 48) u112 112),Z1100,Z1100⟩,⟨(R u71 Z2019 71),Z6909,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3116,Z7827,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z333 71),(R Z4877 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1374,Z5630,Z1374,Z1374⟩,⟨Z2306,(R Z7133 u28 28),Z2306,Z2306⟩,Z3498⟩,⟨⟨(R Z572 u28 28),(R Z5021 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1695 65),Z5764,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u82 Z2596 82),Z7412,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3763⟩,⟨⟨Z779,(R (R Z5160 u84 84) u107 107),Z779,Z779⟩,⟨Z1832,(R Z6759 u104 104),Z1832,Z1832⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7688 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4231,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u90 (R u82 Z899 82) 90),Z5214,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1893,(R Z6816 u116 116),Z1893,Z1893⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7737 u28 28),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4771 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5459,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2157,Z6976,Z2157,Z2157⟩,Z3319⟩,⟨⟨(R u1 Z389 1),Z4922,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5676 u107 107),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u62 Z2356 62),Z7193,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3614⟩,⟨⟨Z676,(R Z5065 u84 84),Z676,Z676⟩,⟨Z1749,(R Z5807 u107 107),Z1749,Z1749⟩,⟨(R Z2662 u116 116),Z7475,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4523,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5249 u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,(R (R Z6846 u28 28) u116 116),Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z290,(R Z4830 u76 76),Z290,Z290⟩,⟨Z1187,(R (R Z5489 u48 48) u112 112),Z1187,Z1187⟩,⟨(R Z2188 u122 122),(R Z7017 u104 104),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3380⟩,⟨⟨(R u90 Z476 90),Z4960,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1608,Z5712,Z1608,Z1608⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z7255 u28 28) u116 116),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3670⟩,⟨⟨(R Z703 u94 94),(R Z5116 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R Z2740 u61 61),(R Z7591 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4602 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,Z5273,Z1056,Z1056⟩,⟨(R Z1976 u104 104),(R Z6874 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3034 57),(R Z7798 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4855 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5604,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2256,Z7071,Z2256,Z2256⟩,Z3441⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4997,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1653 u94 94),Z5738,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2547 121),(R Z7290 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3719⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5141 u48 48) u84 84) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1820,Z6739,Z1820,Z1820⟩,⟨(R u62 Z2777 62),Z7627,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨Z155,(R (R Z4667 u48 48) u112 112),Z155,Z155⟩,⟨Z1105,Z5303,Z1105,Z1105⟩,⟨(R Z2024 u104 104),Z6920,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7832 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1385,(R (R Z5636 u48 48) u112 112),Z1385,Z1385⟩,⟨(R Z2319 u61 61),Z7146,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3515⟩,⟨⟨(R u93 Z628 93),Z5030,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1703 65),(R (R Z5770 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z7440,Z2619,Z2619⟩,Z3780⟩,⟨⟨(R Z805 u76 76),(R Z5166 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1836,Z6780,Z1836,Z1836⟩,⟨Z2825,Z7697,Z2825,Z2825⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4347,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5220,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1902,(R Z6829 u28 28),Z1902,Z1902⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R Z7741 u28 28),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4776 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5467,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2163,Z6983,Z2163,Z2163⟩,Z3337⟩,⟨⟨(R u65 Z418 65),(R Z4928 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R (R Z5688 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u62 Z2368 62),(R Z7217 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3618⟩,⟨⟨Z680,(R Z5069 u84 84),Z680,Z680⟩,⟨Z1753,(R (R Z5819 u48 48) u112 112),Z1753,Z1753⟩,⟨Z2669,Z7483,Z2669,Z2669⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4531,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z5254,Z976,Z976⟩,⟨Z1940,(R Z6854 u116 116),Z1940,Z1940⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7762 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z294,(R Z4834 u76 76),Z294,Z294⟩,⟨(R Z1206 u56 56),Z5504,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2200,Z7031,Z2200,Z2200⟩,Z3386⟩,⟨⟨(R u90 Z486 90),Z4981,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5719 u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z7266,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3689⟩,⟨⟨(R u7 Z710 7),(R Z5122 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,Z6689,Z1790,Z1790⟩,⟨(R Z2745 u61 61),(R (R Z7595 u28 28) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4627,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1067 93),(R (R Z5285 u48 48) u112 112),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1987 7),Z6880,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7808 u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4862 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R Z5610 u48 48) u112 112),Z1358,Z1358⟩,⟨Z2282,(R Z7080 u116 116),Z2282,Z2282⟩,Z3451⟩,⟨⟨Z550,Z5008,Z550,Z550⟩,⟨(R Z1658 u94 94),Z5748,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2556,Z7303,Z2556,Z2556⟩,Z3737⟩,⟨⟨(R u71 Z748 71),(R Z5146 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,Z6745,Z1824,Z1824⟩,⟨(R u62 Z2790 62),Z7636,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4036 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4734 u76 76),Z163,Z163⟩,⟨Z1112,(R (R Z5436 u48 48) u112 112),Z1112,Z1112⟩,⟨(R (R Z2056 u48 48) u56 56),Z6928,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7844 u104 104) u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4904 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1390 u89 89),(R (R Z5656 u48 48) u112 112),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2328,Z7154,Z2328,Z2328⟩,Z3528⟩,⟨⟨(R u93 Z637 93),(R (R Z5036 u48 48) u112 112),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1724,Z5777,Z1724,Z1724⟩,⟨Z2634,(R Z7446 u28 28),Z2634,Z2634⟩,Z3786⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R (R Z5172 u48 48) u84 84) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1848,Z6786,Z1848,Z1848⟩,⟨(R Z2848 u56 56),(R Z7703 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R (R Z4161 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4443 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R Z5238 u107 107),Z924,Z924⟩,⟨Z1914,Z6836,Z1914,Z1914⟩,⟨(R u57 Z2937 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z268,(R Z4801 u76 76),Z268,Z268⟩,⟨(R u71 Z1167 71),(R (R (R Z5474 u48 48) u107 107) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,(R Z6993 u28 28),Z2173,Z2173⟩,Z3353⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1571 63),Z5694,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2391 126),Z7224,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3635⟩,⟨⟨Z687,(R Z5092 u84 84),Z687,Z687⟩,⟨Z1757,Z5828,Z1757,Z1757⟩,⟨Z2676,(R Z7568 u28 28),Z2676,Z2676⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4562 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R Z5261 u48 48) u112 112),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1955,Z6859,Z1955,Z1955⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7768 u28 28) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4844 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1217 120),Z5592,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2213,Z7040,Z2213,Z2213⟩,Z3422⟩,⟨⟨Z514,Z4985,Z514,Z514⟩,⟨Z1638,(R (R Z5725 u48 48) u112 112),Z1638,Z1638⟩,⟨(R u57 Z2518 57),(R Z7273 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩,⟨⟨(R u7 Z719 7),(R Z5128 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,Z6725,Z1797,Z1797⟩,⟨Z2761,(R Z7600 u104 104),Z2761,Z2761⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4652 u48 48) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1084,Z5290,Z1084,Z1084⟩,⟨(R u7 Z1996 7),Z6893,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7821 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4870 u76 76) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R Z5625 u48 48) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7105 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3470⟩,⟨⟨Z557,Z5015,Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z5759 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u18 18),(R Z7368 u116 116),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3753⟩,⟨⟨Z761,(R Z5152 u84 84),Z761,Z761⟩,⟨Z1828,Z6753,Z1828,Z1828⟩,⟨(R u126 Z2806 126),Z7667,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4095 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4741 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5443,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2095 57),Z6942,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z361 71),(R Z4911 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1424 90),(R (R Z5665 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2339,(R (R Z7165 u104 104) u116 116),Z2339,Z2339⟩,Z3545⟩,⟨⟨Z652,Z5042,Z652,Z652⟩,⟨Z1735,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1735,Z1735⟩,⟨Z2652,(R (R Z7451 u28 28) u116 116),Z2652,Z2652⟩,Z3803⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5178 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1866 u104 104),(R Z6791 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2857 120),Z7727,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4223,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5209,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z6813 u104 104),Z1871,Z1871⟩,⟨(R u120 Z2908 120),(R Z7734 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z194,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z194,Z194⟩,⟨(R u7 Z1139 7),Z5456,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z6969 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z368 71),(R Z4916 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5672 u107 107),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z7189,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3574⟩,⟨⟨Z666,(R Z5061 u84 84),Z666,Z666⟩,⟨Z1743,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1743,Z1743⟩,⟨Z2659,Z7470,Z2659,Z2659⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z5243,Z958,Z958⟩,⟨Z1923,(R (R Z6843 u28 28) u104 104),Z1923,Z1923⟩,⟨(R u57 Z2946 57),(R (R Z7754 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,(R Z4826 u76 76),Z287,Z287⟩,⟨(R u71 Z1175 71),Z5483,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u122 122),(R (R Z6999 u28 28) u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3373⟩,⟨⟨Z462,Z4956,Z462,Z462⟩,⟨(R u93 Z1591 93),Z5709,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 Z2413 63),(R Z7248 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3661⟩,⟨⟨(R Z699 u94 94),(R Z5098 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1762,(R (R Z5845 u48 48) u112 112),Z1762,Z1762⟩,⟨Z2719,(R Z7588 u28 28),Z2719,Z2719⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1051 93),(R (R Z5270 u48 48) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1973 u104 104),(R Z6867 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7789 u104 104) u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1250 57),(R (R Z5601 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2250,(R Z7051 u116 116),Z2250,Z2250⟩,Z3434⟩,⟨⟨(R Z540 u76 76),(R Z4993 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1650,(R (R Z5733 u48 48) u112 112),Z1650,Z1650⟩,⟨(R u121 Z2541 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨(R u71 Z733 71),(R Z5136 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),Z6735,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2770 u125 125),Z7615,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4659 u48 48) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u18 18),Z5298,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u71 Z2021 71),Z6911,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7828 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z334,(R Z4878 u76 76),Z334,Z334⟩,⟨Z1375,(R (R Z5632 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2310,(R (R Z7135 u28 28) u116 116),Z2310,Z2310⟩,Z3501⟩,⟨⟨Z599,(R (R (R Z5022 u48 48) u107 107) u112 112),Z599,Z599⟩,⟨(R u65 Z1698 65),Z5766,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u82 Z2605 82),(R Z7413 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3775⟩,⟨⟨(R Z780 u48 48),(R (R Z5161 u84 84) u107 107),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1833,Z6760,Z1833,Z1833⟩,⟨(R u126 Z2815 126),(R Z7693 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4331,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z5215 u48 48) u112 112),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1894,Z6817,Z1894,Z1894⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z7738 u28 28),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4772 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5460,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2159,Z6979,Z2159,Z2159⟩,Z3326⟩,⟨⟨(R u1 Z398 1),Z4925,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1515 62),(R (R Z5680 u48 48) u112 112),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2358 62),Z7198,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3615⟩,⟨⟨Z677,(R (R (R Z5066 u48 48) u84 84) u112 112),Z677,Z677⟩,⟨Z1750,(R Z5809 u107 107),Z1750,Z1750⟩,⟨(R Z2663 u116 116),Z7476,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4526 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R Z5251 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z6847 u28 28),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z291,(R (R (R Z4831 u48 48) u76 76) u112 112),Z291,Z291⟩,⟨Z1193,(R (R Z5490 u48 48) u112 112),Z1193,Z1193⟩,⟨Z2194,Z7019,Z2194,Z2194⟩,Z3382⟩,⟨⟨(R u90 Z483 90),Z4962,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1609,Z5715,Z1609,Z1609⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7256 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3672⟩,⟨⟨(R Z704 u94 94),(R Z5119 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1773,Z5858,Z1773,Z1773⟩,⟨(R Z2741 u61 61),(R (R Z7592 u28 28) u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3877⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4622 u48 48) u112 112),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u93 Z1058 93),(R Z5277 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1981 7),(R (R Z6876 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),Z7799,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4857 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨Z2257,(R Z7072 u28 28),Z2257,Z2257⟩,Z3443⟩,⟨⟨(R Z545 u107 107),(R (R Z5005 u48 48) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1654 u94 94),Z5739,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2548 121),(R Z7292 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨(R u71 Z742 71),(R Z5142 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,Z6741,Z1821,Z1821⟩,⟨(R u62 Z2780 62),(R Z7628 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z158,(R (R Z4668 u48 48) u112 112),Z158,Z158⟩,⟨Z1106,Z5308,Z1106,Z1106⟩,⟨(R Z2052 u48 48),(R Z6922 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u62 Z3191 62),Z7837,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4885 u48 48) u76 76) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,Z5638,Z1386,Z1386⟩,⟨(R Z2320 u61 61),(R Z7147 u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3517⟩,⟨⟨(R u93 Z631 93),Z5031,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1704 65),(R (R Z5772 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z7442 u116 116),Z2620,Z2620⟩,Z3782⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5167 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1837,Z6782,Z1837,Z1837⟩,⟨(R u63 Z2836 63),Z7698,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4350,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u82 Z913 82) u84 84),Z5235,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1903,Z6832,Z1903,Z1903⟩,⟨(R u57 Z2933 57),(R Z7742 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5469,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6986,Z2164,Z2164⟩,Z3341⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1560 63),(R (R Z5689 u48 48) u112 112),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2380 126),Z7218,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3619⟩,⟨⟨Z682,(R Z5071 u84 84),Z682,Z682⟩,⟨Z1754,(R (R Z5821 u48 48) u112 112),Z1754,Z1754⟩,⟨Z2670,(R Z7484 u116 116),Z2670,Z2670⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4539,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z977,Z5256,Z977,Z977⟩,⟨Z1942,Z6856,Z1942,Z1942⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7763 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z295,(R Z4838 u76 76),Z295,Z295⟩,⟨(R Z1207 u56 56),Z5588,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2207,(R Z7032 u116 116),Z2207,Z2207⟩,Z3388⟩,⟨⟨(R Z488 u76 76),(R Z4982 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5720 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,(R Z7267 u104 104),Z2507,Z2507⟩,Z3690⟩,⟨⟨(R u7 Z713 7),(R Z5123 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z6718,Z1791,Z1791⟩,⟨Z2755,(R Z7596 u28 28),Z2755,Z2755⟩,Z3881⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4649 u48 48) u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1072,Z5286,Z1072,Z1072⟩,⟨(R u7 Z1990 7),(R Z6881 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,(R (R Z7810 u104 104) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4864 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1362 u28 28),(R Z5617 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7096,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3452⟩,⟨⟨Z551,Z5010,Z551,Z551⟩,⟨Z1659,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1659,Z1659⟩,⟨Z2560,(R Z7322 u28 28),Z2560,Z2560⟩,Z3738⟩,⟨⟨(R u71 Z749 71),(R Z5149 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R Z6746 u116 116),Z1825,Z1825⟩,⟨(R u62 Z2792 62),(R (R Z7647 u28 28) u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4738 u76 76),Z164,Z164⟩,⟨(R u82 Z1114 82),Z5437,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2083,(R Z6936 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R Z7849 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4908 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1391 u89 89),Z5657,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2330,(R Z7156 u116 116),Z2330,Z2330⟩,Z3530⟩,⟨⟨(R u93 Z641 93),(R (R Z5037 u48 48) u112 112),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1726,Z5779,Z1726,Z1726⟩,⟨Z2635,(R (R Z7448 u28 28) u104 104),Z2635,Z2635⟩,Z3787⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5173 u48 48) u84 84) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1853,(R Z6788 u104 104),Z1853,Z1853⟩,⟨(R u120 Z2852 120),Z7712,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R (R Z4162 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4474,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z5239,Z926,Z926⟩,⟨Z1919,(R Z6837 u116 116),Z1919,Z1919⟩,⟨(R u57 Z2939 57),(R (R Z7749 u28 28) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z269,(R Z4805 u76 76),Z269,Z269⟩,⟨(R u71 Z1169 71),(R Z5475 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2175,(R Z6995 u28 28),Z2175,Z2175⟩,Z3355⟩,⟨⟨(R Z436 u89 89),Z4933,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u93 Z1580 93),Z5696,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2393 126),(R Z7225 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3642⟩,⟨⟨Z689,(R (R Z5093 u84 84) u107 107),Z689,Z689⟩,⟨Z1758,(R (R Z5838 u48 48) u112 112),Z1758,Z1758⟩,⟨Z2680,(R Z7578 u28 28),Z2680,Z2680⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4564 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z994 u18 18) u28 28),Z5262,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1957,(R Z6861 u116 116),Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z7774 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4845 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1223 120),Z5593,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2242,Z7042,Z2242,Z2242⟩,Z3425⟩,⟨⟨Z515,Z4986,Z515,Z515⟩,⟨Z1639,Z5726,Z1639,Z1639⟩,⟨(R u57 Z2521 57),Z7275,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3707⟩,⟨⟨(R u7 Z720 7),(R (R Z5129 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),(R Z6726 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,Z7601,Z2764,Z2764⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4654 u48 48) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1090,(R (R Z5292 u48 48) u112 112),Z1090,Z1090⟩,⟨(R u7 Z1997 7),Z6895,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7823 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4871 u76 76) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1366 u28 28),Z5626,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7119,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3471⟩,⟨⟨Z559,Z5016,Z559,Z559⟩,⟨(R u65 Z1689 65),(R (R Z5761 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u18 18),(R Z7378 u104 104),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3754⟩,⟨⟨Z764,(R Z5155 u84 84),Z764,Z764⟩,⟨Z1829,(R Z6754 u28 28),Z1829,Z1829⟩,⟨(R u126 Z2807 126),(R Z7668 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4096 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4742 u76 76) u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,Z5444,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6960,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z362 71),(R (R Z4912 u84 84) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,Z5666,Z1427,Z1427⟩,⟨(R Z2342 u125 125),Z7167,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3547⟩,⟨⟨Z653,Z5043,Z653,Z653⟩,⟨Z1738,(R Z5791 u107 107),Z1738,Z1738⟩,⟨Z2655,(R Z7452 u28 28),Z2655,Z2655⟩,Z3805⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5179 u84 84),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6806,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u120 Z2858 120),(R Z7728 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4226 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5210,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1879,Z6814,Z1879,Z1879⟩,⟨(R u120 Z2913 120),(R Z7735 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5457 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),(R Z6972 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z386 u104 104),(R Z4917 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R Z5673 u48 48) u107 107) u112 112),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2348,Z7191,Z2348,Z2348⟩,Z3575⟩,⟨⟨Z667,(R Z5062 u84 84),Z667,Z667⟩,⟨Z1744,(R Z5802 u107 107),Z1744,Z1744⟩,⟨(R Z2660 u116 116),Z7471,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,Z5245,Z961,Z961⟩,⟨Z1924,(R Z6844 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7755 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z288,(R Z4828 u76 76),Z288,Z288⟩,⟨Z1182,Z5484,Z1182,Z1182⟩,⟨(R Z2186 u122 122),Z7003,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3375⟩,⟨⟨(R u90 Z472 90),Z4958,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1604 u127 127),(R (R Z5710 u48 48) u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u63 Z2418 63),(R Z7253 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3663⟩,⟨⟨(R Z701 u94 94),(R Z5100 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1763,(R (R Z5848 u48 48) u112 112),Z1763,Z1763⟩,⟨Z2731,(R Z7589 u28 28),Z2731,Z2731⟩,Z3874⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1053,Z5271,Z1053,Z1053⟩,⟨(R Z1974 u104 104),Z6868,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7791,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4853 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1251 57),Z5602,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2251,Z7059,Z2251,Z2251⟩,Z3437⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4995 u48 48) u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1651,(R (R Z5734 u48 48) u112 112),Z1651,Z1651⟩,⟨(R u121 Z2542 121),Z7287,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨(R u71 Z736 71),(R Z5138 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,Z6737,Z1818,Z1818⟩,⟨(R Z2771 u125 125),(R Z7616 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4665 u48 48) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u18 18),Z5299,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2022 71),(R Z6912 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7830 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4879 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,(R (R Z5633 u48 48) u112 112),Z1376,Z1376⟩,⟨(R Z2316 u61 61),Z7141,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3505⟩,⟨⟨(R Z620 u29 29),(R Z5027 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1700 65),(R (R Z5768 u48 48) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7420,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3776⟩,⟨⟨Z787,(R (R Z5163 u84 84) u107 107),Z787,Z787⟩,⟨Z1834,Z6761,Z1834,Z1834⟩,⟨(R u126 Z2816 126),(R Z7694 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4342 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5216,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1899,(R Z6819 u28 28),Z1899,Z1899⟩,⟨(R u120 (R Z2928 u104 104) 120),(R (R Z7739 u28 28) u116 116),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4773 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2161,(R Z6980 u116 116),Z2161,Z2161⟩,Z3327⟩,⟨⟨(R u1 Z401 1),Z4926,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u62 Z1516 62),Z5685,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2365 62),(R Z7200 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3616⟩,⟨⟨Z678,(R Z5067 u84 84),Z678,Z678⟩,⟨Z1751,(R (R Z5817 u48 48) u112 112),Z1751,Z1751⟩,⟨(R Z2664 u116 116),(R Z7479 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4527 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z5252,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,Z6852,Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R (R Z7760 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,(R Z4832 u76 76),Z292,Z292⟩,⟨Z1199,(R (R Z5492 u48 48) u112 112),Z1199,Z1199⟩,⟨Z2196,(R Z7020 u116 116),Z2196,Z2196⟩,Z3384⟩,⟨⟨Z484,Z4979,Z484,Z484⟩,⟨Z1614,(R Z5717 u107 107),Z1614,Z1614⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z7261,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3675⟩,⟨⟨Z705,(R (R (R Z5120 u48 48) u84 84) u112 112),Z705,Z705⟩,⟨Z1787,(R Z6409 u28 28),Z1787,Z1787⟩,⟨(R Z2743 u61 61),(R Z7593 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4623 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1060 93),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1984 7),Z6878,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z7800,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4860 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,(R Z5608 u107 107),Z1352,Z1352⟩,⟨Z2258,Z7073,Z2258,Z2258⟩,Z3446⟩,⟨⟨Z547,Z5006,Z547,Z547⟩,⟨(R Z1655 u94 94),Z5741,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2550 121),Z7294,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩,⟨⟨(R u71 Z745 71),(R Z5143 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z6743 u104 104),Z1822,Z1822⟩,⟨(R u62 Z2781 62),(R Z7630 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z161,Z4679,Z161,Z161⟩,⟨(R u82 Z1108 82),Z5431,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z2053 u56 56),Z6923,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3192 62),(R Z7838 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1388 u89 89),Z5639,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R Z2321 u61 61),(R Z7150 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3519⟩,⟨⟨Z632,Z5032,Z632,Z632⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨Z2623,(R Z7444 u28 28),Z2623,Z2623⟩,Z3783⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z5168 u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1838,(R Z6783 u28 28),Z1838,Z1838⟩,⟨(R u63 Z2842 63),(R Z7700 u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4356,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5236,Z917,Z917⟩,⟨Z1905,Z6833,Z1905,Z1905⟩,⟨(R u57 Z2935 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z247,(R Z4778 u76 76),Z247,Z247⟩,⟨(R u71 Z1163 71),Z5471,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,(R Z6990 u116 116),Z2166,Z2166⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R (R Z4930 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1562 63),(R (R Z5691 u48 48) u112 112),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2382 126),Z7220,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3620⟩,⟨⟨Z683,(R Z5090 u84 84),Z683,Z683⟩,⟨Z1755,Z5823,Z1755,Z1755⟩,⟨Z2674,Z7485,Z2674,Z2674⟩,Z3860⟩⟩,⟨⟨⟨Z35,Z4548,Z35,Z35⟩,⟨Z980,Z5258,Z980,Z980⟩,⟨Z1949,Z6857,Z1949,Z1949⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7764 u28 28) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z296,(R (R Z4840 u76 76) u107 107),Z296,Z296⟩,⟨(R Z1208 u56 56),(R Z5589 u107 107),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2210,Z7035,Z2210,Z2210⟩,Z3390⟩,⟨⟨Z493,Z4983,Z493,Z493⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5721 u107 107),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z7268,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3691⟩,⟨⟨(R u7 Z714 7),(R Z5125 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1792,Z6720,Z1792,Z1792⟩,⟨Z2757,Z7597,Z2757,Z2757⟩,Z3882⟩⟩,⟨⟨⟨Z88,(R (R Z4650 u48 48) u112 112),Z88,Z88⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z6883 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3092 u64 64),Z7812,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4866 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5618 u48 48) u107 107) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7097 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3456⟩,⟨⟨Z553,(R Z5012 u107 107),Z553,Z553⟩,⟨(R u1 Z1663 1),(R Z5755 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,(R Z7356 u28 28),Z2572,Z2572⟩,Z3739⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1826,Z6749,Z1826,Z1826⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7649 u28 28),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z4083⟩⟩,⟨⟨⟨Z166,(R Z4739 u76 76),Z166,Z166⟩,⟨Z1118,Z5439,Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z6937,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3202 126),(R Z7851 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4909 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1393 u89 89),Z5658,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2334,(R Z7158 u104 104),Z2334,Z2334⟩,Z3531⟩,⟨⟨(R u93 Z644 93),(R (R Z5038 u48 48) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1729,Z5781,Z1729,Z1729⟩,⟨Z2637,(R Z7449 u28 28),Z2637,Z2637⟩,Z3789⟩,⟨⟨Z811,(R (R (R Z5174 u48 48) u84 84) u112 112),Z811,Z811⟩,⟨Z1859,Z6789,Z1859,Z1859⟩,⟨(R u120 Z2854 120),(R Z7713 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R (R (R Z4163 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4482,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R (R Z5240 u48 48) u112 112),Z938,Z938⟩,⟨Z1920,(R Z6839 u28 28),Z1920,Z1920⟩,⟨(R u57 Z2940 57),(R Z7750 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z270,(R (R (R Z4806 u48 48) u76 76) u112 112),Z270,Z270⟩,⟨(R u71 Z1171 71),(R Z5479 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R (R Z6996 u28 28) u104 104),Z2177,Z2177⟩,Z3357⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨(R u93 Z1581 93),Z5698,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2394 126),(R Z7238 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3644⟩,⟨⟨Z691,(R Z5094 u84 84),Z691,Z691⟩,⟨Z1759,(R (R Z5839 u48 48) u112 112),Z1759,Z1759⟩,⟨Z2681,Z7579,Z2681,Z2681⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4567,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5264,Z1023,Z1023⟩,⟨Z1969,(R Z6864 u104 104),Z1969,Z1969⟩,⟨(R u57 Z3021 57),Z7776,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4847 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1224 120),Z5594,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2244,(R Z7043 u28 28),Z2244,Z2244⟩,Z3427⟩,⟨⟨Z518,Z4987,Z518,Z518⟩,⟨Z1640,Z5727,Z1640,Z1640⟩,⟨(R u57 Z2522 57),(R Z7276 u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3708⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5131 u48 48) u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,(R Z6729 u116 116),Z1814,Z1814⟩,⟨(R Z2766 u125 125),(R Z7603 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4655 u48 48) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u18 18),(R (R Z5293 u48 48) u112 112),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2016 71),(R Z6896 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3104,(R (R Z7825 u104 104) u116 116),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4874 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,Z5627,Z1372,Z1372⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7126 u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3472⟩,⟨⟨Z561,Z5017,Z561,Z561⟩,⟨(R u65 Z1692 65),Z5762,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u18 18),(R Z7381 u116 116),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3756⟩,⟨⟨Z770,(R (R Z5157 u84 84) u107 107),Z770,Z770⟩,⟨Z1830,Z6755,Z1830,Z1830⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7671 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4099⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4743 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5447 u48 48) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z6961 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4913 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1433 90),Z5667,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2344 u125 125),(R Z7168 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3550⟩,⟨⟨Z654,Z5045,Z654,Z654⟩,⟨Z1739,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1739,Z1739⟩,⟨Z2656,Z7457,Z2656,Z2656⟩,Z3806⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5181 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1868 u116 116),(R Z6808 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2863,Z7729,Z2863,Z2863⟩,Z4207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4227 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z897 82),Z5211,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1885,Z6815,Z1885,Z1885⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R (R Z7736 u28 28) u104 104),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4764 u76 76) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5458,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6973,Z2136,Z2136⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z387,(R Z4919 u84 84),Z387,Z387⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5674 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u62 Z2354 62),(R Z7192 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3613⟩,⟨⟨Z675,(R (R Z5064 u84 84) u107 107),Z675,Z675⟩,⟨Z1746,(R Z5803 u107 107),Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R Z7472 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4519 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z5248,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,(R Z6845 u28 28),Z1925,Z1925⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7756 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z289,(R (R Z4829 u76 76) u107 107),Z289,Z289⟩,⟨Z1183,(R (R Z5488 u48 48) u112 112),Z1183,Z1183⟩,⟨(R Z2187 u122 122),(R Z7007 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3376⟩,⟨⟨Z473,(R (R Z4959 u48 48) u112 112),Z473,Z473⟩,⟨Z1606,Z5711,Z1606,Z1606⟩,⟨(R Z2423 u48 48),(R Z7254 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3665⟩,⟨⟨(R Z702 u94 94),(R Z5115 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1764,Z5853,Z1764,Z1764⟩,⟨Z2735,(R Z7590 u28 28),Z2735,Z2735⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4599 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1054 93),Z5272,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1975,(R Z6869 u104 104),Z1975,Z1975⟩,⟨(R u57 Z3033 57),(R Z7792 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4854 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5603,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2252,Z7064,Z2252,Z2252⟩,Z3439⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4996,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1652,(R (R Z5736 u48 48) u112 112),Z1652,Z1652⟩,⟨(R u121 Z2544 121),(R Z7288 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨(R u71 Z739 71),(R Z5140 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,(R Z6738 u28 28),Z1819,Z1819⟩,⟨Z2772,(R (R Z7625 u104 104) u116 116),Z2772,Z2772⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4666 u48 48) u112 112),Z141,Z141⟩,⟨(R u82 Z1103 82),Z5301,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2023 71),Z6913,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7831,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1377,(R (R Z5634 u48 48) u112 112),Z1377,Z1377⟩,⟨(R Z2318 u61 61),(R Z7143 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3512⟩,⟨⟨Z621,(R (R Z5029 u48 48) u112 112),Z621,Z621⟩,⟨(R u65 Z1701 65),(R (R Z5769 u48 48) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z7421 u116 116),Z2613,Z2613⟩,Z3778⟩,⟨⟨Z798,(R (R (R Z5165 u48 48) u84 84) u112 112),Z798,Z798⟩,⟨Z1835,(R Z6762 u116 116),Z1835,Z1835⟩,⟨(R u126 Z2818 126),(R (R Z7695 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4343 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z909 82),Z5218,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1900,Z6828,Z1900,Z1900⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z7740 u28 28),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5466 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2162,Z6981,Z2162,Z2162⟩,Z3333⟩,⟨⟨(R u65 Z415 65),Z4927,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1520 62),(R (R Z5687 u48 48) u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),Z7216,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3617⟩,⟨⟨Z679,(R Z5068 u84 84),Z679,Z679⟩,⟨Z1752,(R (R Z5818 u48 48) u112 112),Z1752,Z1752⟩,⟨Z2668,(R (R Z7481 u104 104) u116 116),Z2668,Z2668⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4528 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z5253,Z969,Z969⟩,⟨Z1939,Z6853,Z1939,Z1939⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z293,(R Z4833 u76 76),Z293,Z293⟩,⟨(R Z1205 u56 56),Z5495,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,(R Z7025 u116 116),Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u90 Z485 90),Z4980,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5718 u48 48) u107 107) u112 112),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7263 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3677⟩,⟨⟨(R u7 Z707 7),(R Z5121 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z6441 u116 116),Z1788,Z1788⟩,⟨(R Z2744 u61 61),(R Z7594 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4624 u48 48) u112 112),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u93 Z1064 93),(R Z5283 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1986 7),(R Z6879 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3059 121),(R Z7801 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1353,Z5609,Z1353,Z1353⟩,⟨Z2262,Z7078,Z2262,Z2262⟩,Z3449⟩,⟨⟨Z548,Z5007,Z548,Z548⟩,⟨(R Z1656 u94 94),Z5743,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2551 121),Z7298,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3735⟩,⟨⟨(R u71 Z746 71),(R Z5144 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z6744,Z1823,Z1823⟩,⟨(R u62 Z2789 62),Z7631,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z162,Z4716,Z162,Z162⟩,⟨(R u82 Z1109 82),Z5435,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6926,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u62 Z3193 62),(R Z7843 u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4890 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1389 u89 89),Z5641,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2325,(R Z7153 u104 104),Z2325,Z2325⟩,Z3524⟩,⟨⟨(R u93 Z635 93),Z5034,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1723,Z5775,Z1723,Z1723⟩,⟨Z2632,(R Z7445 u28 28),Z2632,Z2632⟩,Z3784⟩,⟨⟨(R Z808 u112 112),(R Z5170 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1846,Z6784,Z1846,Z1846⟩,⟨(R u63 Z2843 63),Z7701,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4442 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z919,Z5237,Z919,Z919⟩,⟨Z1911,Z6835,Z1911,Z1911⟩,⟨(R u57 Z2936 57),(R Z7744 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z267,(R Z4780 u76 76),Z267,Z267⟩,⟨(R u71 Z1165 71),(R Z5473 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2167,(R Z6992 u28 28),Z2167,Z2167⟩,Z3352⟩,⟨⟨(R u65 Z428 65),Z4931,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1563 63),Z5693,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2384 126),Z7223,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3633⟩,⟨⟨Z685,(R Z5091 u84 84),Z685,Z685⟩,⟨Z1756,Z5824,Z1756,Z1756⟩,⟨Z2675,(R Z7486 u116 116),Z2675,Z2675⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4559,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5260,Z989,Z989⟩,⟨Z1950,(R Z6858 u104 104),Z1950,Z1950⟩,⟨Z3018,(R (R Z7766 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z298,(R (R (R Z4842 u48 48) u76 76) u112 112),Z298,Z298⟩,⟨(R u120 Z1212 120),(R (R Z5591 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2212,Z7038,Z2212,Z2212⟩,Z3413⟩,⟨⟨Z503,(R (R Z4984 u48 48) u112 112),Z503,Z503⟩,⟨Z1637,(R Z5723 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z7271,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3692⟩,⟨⟨(R u7 Z716 7),(R Z5127 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,Z6723,Z1794,Z1794⟩,⟨Z2758,Z7598,Z2758,Z2758⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4651 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5288,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6892,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7813 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R Z5619 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7098,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3458⟩,⟨⟨Z555,(R (R Z5014 u48 48) u112 112),Z555,Z555⟩,⟨(R u1 Z1666 1),(R Z5757 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2581,(R (R Z7360 u28 28) u116 116),Z2581,Z2581⟩,Z3741⟩,⟨⟨Z758,(R Z5151 u84 84),Z758,Z758⟩,⟨Z1827,Z6751,Z1827,Z1827⟩,⟨(R u126 Z2803 126),(R (R Z7650 u28 28) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4091⟩⟩,⟨⟨⟨Z180,(R Z4740 u76 76),Z180,Z180⟩,⟨(R u82 Z1121 82),Z5441,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u57 Z2089 57),Z6940,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),(R Z7852 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4910 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1421 90),Z5659,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2336,(R Z7163 u104 104),Z2336,Z2336⟩,Z3534⟩,⟨⟨Z647,(R (R Z5040 u48 48) u112 112),Z647,Z647⟩,⟨Z1734,Z5784,Z1734,Z1734⟩,⟨Z2651,(R Z7450 u28 28),Z2651,Z2651⟩,Z3801⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6790,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u120 Z2855 120),(R Z7716 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R (R Z4164 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4486 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,Z5241,Z940,Z940⟩,⟨Z1921,(R Z6840 u28 28),Z1921,Z1921⟩,⟨(R u57 Z2941 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z271,(R Z4807 u76 76),Z271,Z271⟩,⟨(R u71 Z1172 71),(R (R Z5481 u48 48) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,(R Z6997 u28 28),Z2180,Z2180⟩,Z3359⟩,⟨⟨Z453,Z4953,Z453,Z453⟩,⟨(R u93 Z1582 93),Z5700,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2396 u112 112),Z7239,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3645⟩,⟨⟨Z693,(R (R (R Z5095 u48 48) u84 84) u112 112),Z693,Z693⟩,⟨Z1760,(R (R Z5841 u48 48) u112 112),Z1760,Z1760⟩,⟨Z2682,Z7584,Z2682,Z2682⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),Z5266,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1971 u104 104),Z6865,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7777 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4850 u76 76) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1228 120),Z5596,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2245,Z7044,Z2245,Z2245⟩,Z3428⟩,⟨⟨Z519,Z4989,Z519,Z519⟩,⟨Z1642,Z5728,Z1642,Z1642⟩,⟨(R u121 Z2535 121),(R Z7278 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨(R u7 Z723 7),(R Z5132 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),Z6731,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2767 u125 125),(R Z7613 u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z3947 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4657 u48 48) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u18 18),(R (R Z5294 u48 48) u112 112),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2018 71),Z6897,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,(R Z7826 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,Z5628,Z1373,Z1373⟩,⟨Z2295,(R Z7128 u28 28),Z2295,Z2295⟩,Z3475⟩,⟨⟨Z564,Z5019,Z564,Z564⟩,⟨(R u65 Z1694 65),Z5763,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u18 18),Z7392,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3757⟩,⟨⟨Z772,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z772,Z772⟩,⟨Z1831,Z6757,Z1831,Z1831⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7676 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z4102⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4744 u48 48) u76 76) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5448,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6962,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4914 u48 48) u84 84) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5668,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2345 u125 125),(R Z7170 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3551⟩,⟨⟨Z657,Z5047,Z657,Z657⟩,⟨Z1740,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1740,Z1740⟩,⟨Z2657,(R Z7459 u116 116),Z2657,Z2657⟩,Z3808⟩,⟨⟨(R u65 Z849 65),(R Z5185 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6810,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2864,(R Z7730 u116 116),Z2864,Z2864⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29648 ok29648)
