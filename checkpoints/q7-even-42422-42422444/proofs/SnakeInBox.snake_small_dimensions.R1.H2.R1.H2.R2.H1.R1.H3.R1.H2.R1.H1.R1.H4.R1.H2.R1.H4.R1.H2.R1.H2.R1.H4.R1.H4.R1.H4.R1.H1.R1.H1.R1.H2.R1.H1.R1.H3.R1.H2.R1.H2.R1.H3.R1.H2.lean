import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s31266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12482723851) (lf 57349) (lf 57349)) (node (lf 15772115115) (lf 8265060189303468556360) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472097415308) (lf 1044946174291296278) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1153054011597586608)) (node (node (lf 1302673) (lf 7822320292945868685340) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578662) (lf 9150593983432754987092) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 1071957877524906022) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 12282159251) (lf 131948912345128) (lf 12282159251) (lf 12282159251)) (node (lf 7084410014100092207262) (lf 1071964471708991556) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338137) (lf 1044943978355015748) (lf 6510338137) (lf 6510338137)) (lf 3260715)) (node (node (lf 6375596055) (lf 109963645616186) (lf 6375596055) (lf 6375596055)) (node (lf 98531217785703672605851654) (lf 1071957875780075532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136355549880520) (lf 3408225))) (node (node (node (lf 1597587) (lf 1008922873824018516) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 8634085142770878251080) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 828759098794573850) (lf 16040714439) (lf 16040714439)) (lf 991349)) (node (node (lf 3288473609) (lf 116558702215196) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 9150593984532266614870) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438565960) (lf 999900284157935664) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326217)) (node (node (lf 828750302433935496) (lf 7896071254737473241142) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 141300197744825) (lf 127555697967112) (lf 141300197744825) (lf 141300197744825)) (lf 7181492323) (lf 3244351)) (node (node (lf 10625612834976808796176) (lf 8634085135074296856634) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1646665) (lf 720657310145576980) (lf 1646665) (lf 1646665)) (lf 1062978719843958954) (lf 3260783))) (node (node (node (lf 1122313) (lf 1106020) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 9150539935839179931724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 828753601639006240) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 10134659219) (lf 918834384642424872) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 128657893703776) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 104465953390654) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 12550660251) (lf 7896161326730020814902) (lf 12550660251) (lf 12550660251)) (node (lf 5033746499) (lf 7010429357724455305228) (lf 5033746499) (lf 5033746499)) (lf 13208400238163494748198) (lf 3227975)) (node (node (lf 12953329809) (lf 8265060184905422045248) (lf 12953329809) (lf 12953329809)) (node (lf 110514207752328) (lf 8781343815899115896854) (lf 110514207752328) (lf 110514207752328)) (lf 62129856929895) (lf 3506553))) (node (node (node (lf 9887797112474236461066) (lf 7822239228152575868956) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174686353) (lf 126457528238156) (lf 16174686353) (lf 16174686353)) (node (lf 120960574963860) (lf 1044939577892519968) (lf 120960574963860) (lf 120960574963860)) (lf 1007677)) (node (node (lf 1220755) (lf 954875276826345512) (lf 1220755) (lf 1220755)) (node (lf 4094124061) (lf 9150666053121420951658) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 122058139484248) (lf 14832738461) (lf 14832738461)) (lf 3178785)) (node (node (lf 88521223348365) (lf 9150593966940080570422) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 828750301761896460) (lf 55531042086981) (lf 55531042086981)) (lf 135805189808295) (lf 3342673)) (node (node (lf 127005875364007) (lf 117660629778496) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246211) (lf 855785094336987158) (lf 15772246211) (lf 15772246211)) (lf 1080995317913600174) (lf 10469212171)))) (node (node (node (node (lf 548869) (lf 1080969471201902603) (lf 548869) (lf 548869)) (node (lf 11879669901) (lf 8265096218100487585864) (lf 11879669901) (lf 11879669901)) (node (lf 778319) (lf 1071984264730230806) (lf 778319) (lf 778319)) (lf 1007715)) (node (node (lf 1433735) (lf 8265060165114212745244) (lf 1433735) (lf 1433735)) (node (lf 105015777091751) (lf 1117009263874310228) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108003719927611542) (lf 828759099868315690) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3318163)) (node (node (lf 14429905047) (lf 15704342568) (lf 14429905047) (lf 14429905047)) (node (lf 864796144030826654) (lf 828744803935240200) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517664) (lf 1044946177512521798) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211569)) (node (node (lf 12819112095) (lf 918836585276473402) (lf 12819112095) (lf 12819112095)) (node (lf 118210990497987) (lf 7453376395475658784780) (lf 118210990497987) (lf 118210990497987)) (lf 61030076604459) (lf 3375461))) (node (node (node (lf 4630585349) (lf 14227767307) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 13422592072) (lf 7449468967) (lf 7449468967)) (node (lf 7583932489) (lf 882806692369694746) (lf 7583932489) (lf 7583932489)) (lf 8121147495)) (node (node (lf 401425) (lf 117658213859356) (lf 401425) (lf 401425)) (node (lf 9076653869361651826838) (lf 126458199326806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967087307) (lf 855780692129726512) (lf 14967087307) (lf 14967087307)) (lf 3260685)) (node (node (lf 101165808402568) (lf 7822320307239519846454) (lf 101165808402568) (lf 101165808402568)) (node (lf 106115288670369) (lf 882780299661443080) (lf 106115288670369) (lf 106115288670369)) (lf 128658297348290) (lf 3408193)) (node (node (lf 10625756967207516225552) (lf 126456320278586) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973286983) (lf 1044931880505704468) (lf 5973286983) (lf 5973286983)) (lf 7315742821) (lf 3408241))) (node (node (node (lf 9740205152082650513412) (lf 15704342539) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62126769446959) (lf 117661435084876) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 7305703374689027883040) (lf 14430134419) (lf 14430134419)) (lf 206716307144792)) (node (node (lf 10403111059) (lf 1053942375476805672) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 1053968763756265572) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241820749) (lf 891820490707484740) (lf 6241820749) (lf 6241820749)) (lf 3277079)) (node (node (lf 18143888236565) (lf 8634031089679745056822) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 666609716570521612) (lf 14161584323) (lf 14161584323)) (lf 135805726957799) (lf 3162443)) (node (node (lf 2886000675) (lf 112163071557696) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 8191075027137100775446) (lf 1663051) (lf 1663051)) (lf 13503521126143666798638) (lf 3375485))) (node (node (node (lf 13758603405) (lf 7379535384781250838556) (lf 13758603405) (lf 13758603405)) (node (lf 1499315) (lf 9150666036628746534988) (lf 1499315) (lf 1499315)) (node (lf 1761367) (lf 999887084515426336) (lf 1761367) (lf 1761367)) (lf 14020074998952721350716)) (node (node (lf 1286293) (lf 1117004865827602472) (lf 1286293) (lf 1286293)) (node (lf 35738356244527) (lf 666609718516678668) (lf 35738356244527) (lf 35738356244527)) (node (lf 12913153249393488019486) (lf 1071978769453793374) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3293473)) (node (node (lf 990879889489084556) (lf 12214632502) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112713432342723) (lf 828753600296828940) (lf 112713432342723) (lf 112713432342723)) (lf 9076843046387410583718) (lf 3490133)) (node (node (lf 1035927981531652230) (lf 9150593972437638709312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5167996941) (lf 999900282413105174) (lf 5167996941) (lf 5167996941)) (lf 7584210993) (lf 117656804573224)))) (node (node (node (node (lf 286731) (lf 1008916274136809483) (lf 286731) (lf 286731)) (node (lf 1941681) (lf 9150539933640156676168) (lf 1941681) (lf 1941681)) (node (lf 7449731147) (lf 7305631313796454940698) (lf 7449731147) (lf 7449731147)) (lf 111830139851395718072385586)) (node (node (lf 1695919) (lf 112160655638556) (lf 1695919) (lf 1695919)) (node (lf 135802102669479) (lf 126458065109076) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 1044943976610185258) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 10134659209) (lf 7527109351664846848054) (lf 10134659209) (lf 10134659209)) (node (lf 35738221944865) (lf 7305658325498614562824) (lf 35738221944865) (lf 35738221944865)) (node (lf 123709958095008) (lf 8781650087062056714310) (lf 123709958095008) (lf 123709958095008)) (lf 3424567)) (node (node (lf 14966579355) (lf 8265096210403906191418) (lf 14966579355) (lf 14966579355)) (node (lf 118211393151171) (lf 127552744783884) (lf 118211393151171) (lf 118211393151171)) (lf 131407546245323) (lf 3506533))) (node (node (node (lf 73735) (lf 1117010364392734806) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 131954818023496) (lf 12819243183) (lf 12819243183)) (node (lf 12396716463577138528272) (lf 7231979445490303877146) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 7986798647)) (node (node (lf 10805715081) (lf 9150593952646429409308) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 136353804124246) (lf 16711622839) (lf 16711622839)) (node (lf 14967005339) (lf 1044943977012838448) (lf 14967005339) (lf 14967005339)) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 109963377180726) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 869299194036617376) (lf 127552476348424) (lf 869299194036617376) (lf 869299194036617376)) (lf 1603345245797105732) (lf 3522881)) (node (node (lf 12953329823) (lf 136351925076026) (lf 12953329823) (lf 12953329823)) (node (lf 4899512329) (lf 1044939577087213588) (lf 4899512329) (lf 4899512329)) (lf 7315693645) (lf 3391859))) (node (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 11216124826914795094032) (lf 8855446073854818779212) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51132995625029) (lf 855785095008075808) (lf 51132995625029) (lf 51132995625029)) (lf 1153058410315186360)) (node (node (lf 14161240211) (lf 1116994970222805032) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 1117021358502264932) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810645) (lf 1071964475802632260) (lf 1810645) (lf 1810645)) (lf 3195163)) (node (node (lf 33537319477261) (lf 8265105215404137693238) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235342531) (lf 6493929530858903093260) (lf 15235342531) (lf 15235342531)) (lf 135805324288167) (lf 3375437)) (node (node (lf 56628003282983) (lf 8486457142587358347328) (lf 56628003282983) (lf 56628003282983)) (node (lf 12175328513094792527882) (lf 7010528442413815775254) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507192090831) (lf 3473789))) (node (node (node (lf 647185) (lf 9150422815860589019164) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 963886875201421396) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 828759099599880230) (lf 52232641470535) (lf 52232641470535)) (lf 17181802716)) (node (node (lf 1237015) (lf 1117009263874179112) (lf 1237015) (lf 1237015)) (node (lf 11732417495893935505438) (lf 882793496149786656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321431) (lf 8191237178713918963774) (lf 15101321431) (lf 15101321431)) (lf 3227943)) (node (node (lf 2214846491) (lf 131953610063926) (lf 2214846491) (lf 2214846491)) (node (lf 954875284611965122) (lf 7453250294686092181516) (lf 954875284611965122) (lf 954875284611965122)) (lf 132506789404873) (lf 3277145)) (node (node (lf 162730942472200) (lf 1080969471202197568) (lf 162730942472200) (lf 162730942472200)) (node (lf 130305886871749) (lf 7305766419586253045782) (lf 130305886871749) (lf 130305886871749)) (lf 132507192074417) (lf 327691)))) (node (node (node (node (lf 548899) (lf 13690830855) (lf 548899) (lf 548899)) (node (lf 3288719403) (lf 8634040106774604464200) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 828753601236353050) (lf 13893198023) (lf 13893198023)) (lf 1859795)) (node (node (lf 2214731789) (lf 8486457122796149047324) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 136353669906516) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332425) (lf 882806693846089776) (lf 53332287332425) (lf 53332287332425)) (lf 3211529)) (node (node (lf 12416376969) (lf 102266795671606) (lf 12416376969) (lf 12416376969)) (node (lf 1441187619047604256) (lf 882806691161735176) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 1071978764487606360) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 7010456383720266088468) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 129207851638955) (lf 3441003))) (node (node (node (lf 1122439) (lf 1117015861950873696) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 954875277900152908) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1044943975536443418) (lf 1728595) (lf 1728595)) (lf 16712130743)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (node (lf 1581241) (lf 15033204832) (lf 1581241) (lf 1581241)) (node (lf 122060556353690) (lf 1071953475720118320) (lf 122060556353690) (lf 122060556353690)) (lf 3326223)) (node (node (lf 102814874558611) (lf 918834386253217846) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027619828400288) (lf 6124985642184786214924) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 61029808136231) (lf 3227973)) (node (node (lf 15100813469) (lf 9150485886046581620800) (lf 15100813469) (lf 15100813469)) (node (lf 110514274869385) (lf 828747003898052630) (lf 110514274869385) (lf 110514274869385)) (lf 16175177933) (lf 3408249))) (node (node (node (lf 1155085) (lf 10469310492) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 1053954470105088076) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 127555698163744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007723)) (node (node (lf 10182981046450943836164) (lf 12885426216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104466155454618) (lf 16643981412) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305037) (lf 1071965575314260038) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 88521223397517) (lf 1008906378800791606) (lf 88521223397517) (lf 88521223397517)) (node (lf 1613893) (lf 828747003226963980) (lf 1613893) (lf 1613893)) (lf 127008828350631) (lf 3211601)) (node (node (lf 88858040197222780681601030) (lf 116561118134336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 7010555464011580047382) (lf 129206375243971) (lf 129206375243971)) (lf 131407411994799) (lf 9060024331))) (node (node (node (lf 647199) (lf 864776897073512476) (lf 647199) (lf 647199)) (node (lf 1515669) (lf 117661971955796) (lf 1515669) (lf 1515669)) (node (lf 118211661586583) (lf 909828290939273254) (lf 118211661586583) (lf 118211661586583)) (lf 17248952545)) (node (node (lf 10256777031044682629126) (lf 123152013983784) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691405471) (lf 107764488560708) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967038159) (lf 1044943977952362558) (lf 14967038159) (lf 14967038159)) (lf 3408169)) (node (node (lf 2080595991) (lf 8855301948771138011194) (lf 2080595991) (lf 2080595991)) (node (lf 116561924391109) (lf 909828289194442764) (lf 116561924391109) (lf 116561924391109)) (lf 136355549880550) (lf 3244383)) (node (node (lf 10994736881380318601226) (lf 128655746220096) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 990904631520952460) (lf 1044939577221431318) (lf 990904631520952460) (lf 990904631520952460)) (lf 9445818464107210014896) (lf 12214919222))))) (node (node (node (node (node (lf 90117) (lf 900825483422728199) (lf 90117) (lf 90117)) (node (lf 129205167055019) (lf 9150503904843137646664) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 999881586957287446) (lf 1695823) (lf 1695823)) (lf 1007735)) (node (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503578646) (lf 123159530176596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951430) (lf 855775194571587622) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195139)) (node (node (lf 14429642899) (lf 819240) (lf 14429642899) (lf 14429642899)) (node (lf 864796144299327662) (lf 5460866824533992112136) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690018337) (lf 8781541999571487998020) (lf 53332690018337) (lf 53332690018337)) (lf 3309867)) (node (node (lf 6375858207) (lf 7822338323837052616762) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 7231979437793722482700) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1925227) (lf 3440993))) (node (node (node (lf 13020315782) (lf 1035944471588290644) (lf 13020315782) (lf 13020315782)) (node (lf 4228243499) (lf 9150593976835685220424) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 7305703371390492999706) (lf 16040845519) (lf 16040845519)) (lf 958565)) (node (node (lf 139273) (lf 8265105201110486532124) (lf 139273) (lf 139273)) (node (lf 9076653869361651925158) (lf 123159664394326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900403601495457864) (lf 127555698294832) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3178765)) (node (node (lf 87970997764232) (lf 8265006136212335362102) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115691323553) (lf 1071957875511640072) (lf 106115691323553) (lf 106115691323553)) (lf 15772475619) (lf 3309887)) (node (node (lf 10625756950164884652048) (lf 123157785346106) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899528773) (lf 828753600833699860) (lf 4899528773) (lf 4899528773)) (lf 1071985919098699946) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 819211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450033) (lf 116561923440716) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 7453250305681208459296) (lf 14295916691) (lf 14295916691)) (lf 1693419988264583256)) (node (node (lf 10403094675) (lf 954863182198259752) (lf 10403094675) (lf 10403094675)) (node (lf 33539064422427) (lf 9150666047623862812768) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321749) (lf 999903583229689918) (lf 6510321749) (lf 6510321749)) (lf 3162391)) (node (node (lf 12550627475) (lf 8265096208204882935862) (lf 12550627475) (lf 12550627475)) (node (lf 6644359235) (lf 7231790286609372577804) (lf 6644359235) (lf 6644359235)) (lf 131407277777123) (lf 3260743)) (node (node (lf 15100813457) (lf 8633995066380284166208) (lf 15100813457) (lf 15100813457)) (node (lf 1044945627757707400) (lf 828750302432985110) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856929839) (lf 3539321))) (node (node (node (lf 10537279629) (lf 8264961085922410414108) (lf 10537279629) (lf 10537279629)) (node (lf 132504104607889) (lf 8855491109851092566092) (lf 132504104607889) (lf 132504104607889)) (node (lf 117112082825364) (lf 1044942876427452448) (lf 117112082825364) (lf 117112082825364)) (lf 893021)) (node (node (lf 14295408787) (lf 1008918473160097832) (lf 14295408787) (lf 14295408787)) (node (lf 4362575901) (lf 131957099724906) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 15570763864) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 121506840682645) (lf 123157516910646) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926090784102505085681668) (lf 7010483400919983849484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9076870068535266394310) (lf 3391829)) (node (node (lf 100067236438150) (lf 1008911876358930496) (lf 100067236438150) (lf 100067236438150)) (node (lf 1053955576194228418) (lf 891813891356016662) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1080995317645164718) (lf 109960223064104)))) (node (node (node (node (lf 155655) (lf 12886007872) (lf 155655) (lf 155655)) (node (lf 1400973) (lf 954873078876897352) (lf 1400973) (lf 1400973)) (node (lf 909391) (lf 6493974574551758274586) (lf 909391) (lf 909391)) (lf 1007699)) (node (node (lf 1695879) (lf 918820092602056732) (lf 1695879) (lf 1695879)) (node (lf 105015777091735) (lf 14227898452) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553853078) (lf 855785095679164458) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3350935)) (node (node (lf 118209782145171) (lf 16107044904) (lf 118209782145171) (lf 118209782145171)) (node (lf 860289795624386718) (lf 7305586267904576503816) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025212065) (lf 8781560015069509140550) (lf 123710025212065) (lf 123710025212065)) (lf 3244337)) (node (node (lf 14966595743) (lf 8486421110491804434490) (lf 14966595743) (lf 14966595743)) (node (lf 127007083520195) (lf 8781541968785162420236) (lf 127007083520195) (lf 127007083520195)) (lf 109412288176133265261609034) (lf 3391845))) (node (node (node (lf 1409392645) (lf 1008923973335646294) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 126457259802696) (lf 7449600047) (lf 7449600047)) (node (lf 7584096333) (lf 999900282681540634) (lf 7584096333) (lf 7584096333)) (lf 8121147479)) (node (node (lf 9731940489) (lf 1008892085149630492) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 128657222615126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967087259) (lf 1044942877501194288) (lf 14967087259) (lf 14967087259)) (lf 3293453)) (node (node (lf 101165808386184) (lf 7896107283534492270646) (lf 101165808386184) (lf 101165808386184)) (node (lf 141300197695665) (lf 1044942874816839688) (lf 141300197695665) (lf 141300197695665)) (lf 59930162520133) (lf 3440961)) (node (node (lf 10625756967207516209168) (lf 8855491099955487916090) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4899528713) (lf 855785094202769428) (lf 4899528713) (lf 4899528713)) (lf 7315742797) (lf 3457393))) (node (node (node (lf 9740205152083120300038) (lf 16107233392) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 35737416572945) (lf 1008918473428697164) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728707) (lf 792721501253402656) (lf 1728707) (lf 1728707)) (lf 141303956300009)) (node (node (lf 12013723795) (lf 1116992771199516712) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1080990361923141732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 909834889216999492) (lf 6241820701) (lf 6241820701)) (lf 3293463)) (node (node (lf 18143888236557) (lf 8855392018564662329398) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 8191020978444014092300) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 3195211)) (node (node (lf 1368103) (lf 7896161332227578953792) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 1044923084546768918) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13503521126143398363182) (lf 3391869))) (node (node (node (lf 112160656195725) (lf 837755299309240348) (lf 112160656195725) (lf 112160656195725)) (node (lf 1532083) (lf 131955086458956) (lf 1532083) (lf 1532083)) (node (lf 52232775721031) (lf 127554086961184) (lf 52232775721031) (lf 52232775721031)) (lf 2105581)) (node (node (lf 14295474325) (lf 13690830888) (lf 14295474325) (lf 14295474325)) (node (lf 35738356211759) (lf 666609718919331852) (lf 35738356211759) (lf 35738356211759)) (node (lf 1576312652513787934) (lf 130857454469230) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3326241)) (node (node (lf 990878240020267148) (lf 126456051843126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853827) (lf 7453232280287582666764) (lf 117111478853827) (lf 117111478853827)) (lf 9076870068535266164902) (lf 3178841)) (node (node (lf 26940786663433) (lf 123158187999296) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 127555698081814) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792662171696) (lf 123154362794024)))) (node (node (node (node (lf 548875) (lf 13422878792) (lf 548875) (lf 548875)) (node (lf 1941645) (lf 116561655005256) (lf 1941645) (lf 1941645)) (node (lf 6375989319) (lf 720660608680460314) (lf 6375989319) (lf 6375989319)) (lf 2023651)) (node (node (lf 927837191354318982) (lf 7896161312436369653788) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 135802102669463) (lf 128657088397396) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 909820589123387434) (lf 53332287348809) (lf 53332287348809)) (lf 3547567)) (node (node (lf 12416376981) (lf 7822257256844736544822) (lf 12416376981) (lf 12416376981)) (node (lf 1441187619047702576) (lf 747672310840082440) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564941984) (lf 1071984267951456326) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522871)) (node (node (lf 12819095703) (lf 954865382295502906) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 1071933684510818316) (lf 127008023044291) (lf 127008023044291)) (lf 131407411962059) (lf 3457383))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 136352864600136) (lf 16040468655) (lf 16040468655)) (node (lf 12396716473472877428752) (lf 8191210137324945391642) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 7986667575)) (node (node (lf 11879456905) (lf 123155772080156) (lf 11879456905) (lf 11879456905)) (node (lf 12953526455) (lf 1035951066443448416) (lf 12953526455) (lf 12953526455)) (node (lf 14966939803) (lf 8781541988576371720240) (lf 14966939803) (lf 14966939803)) (lf 3244303)) (node (node (lf 10404098780955983101962) (lf 7822338321638029361206) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1153027620231119024) (lf 5534689831825006821388) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1603345246266892356) (lf 3547567)) (node (node (lf 15100813471) (lf 7822320312737077985344) (lf 15100813471) (lf 15100813471)) (node (lf 48933166948361) (lf 891794095985967124) (lf 48933166948361) (lf 48933166948361)) (lf 16175177963) (lf 3506547))) (node (node (node (lf 221195) (lf 918820090991149084) (lf 221195) (lf 221195)) (node (lf 11216124835161333678096) (lf 9150593979034708475980) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51133264076869) (lf 891813892027105312) (lf 51133264076869) (lf 51133264076869)) (lf 140754200477880)) (node (node (lf 7748434236364146507923) (lf 12482723880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 15704342628) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810637) (lf 108863999901766) (lf 1810637) (lf 1810637)) (lf 3244315)) (node (node (lf 85837127663781805736280084) (lf 963870382527004726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161633475) (lf 828744804203675660) (lf 14161633475) (lf 14161633475)) (lf 128108608413863) (lf 3391821)) (node (node (lf 56628540153895) (lf 8634031095177303195712) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893214411) (lf 7453250300183650320406) (lf 13893214411) (lf 13893214411)) (lf 132507192090799) (lf 3506557))) (node (node (node (lf 253963) (lf 102265050841116) (lf 253963) (lf 253963)) (node (lf 12550824083) (lf 8634040113371674230868) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 855785095410728998) (lf 52232641372183) (lf 52232641372183)) (lf 17249018097)) (node (node (lf 30238650327059) (lf 14227767336) (lf 30238650327059) (lf 30238650327059)) (node (lf 11732417495893667069982) (lf 101166210785318) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321423) (lf 1044942878440718398) (lf 15101321423) (lf 15101321423)) (lf 3260711)) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (node (lf 112163609419970) (lf 7010555458514021908492) (lf 112163609419970) (lf 112163609419970)) (lf 136904835915977) (lf 3342681)) (node (node (lf 1400875) (lf 12885721152) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7453340372176197894166) (lf 112713566560397) (lf 112713566560397)) (lf 132507057856689) (lf 954863185621057590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13691314252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719399) (lf 9150548940839411433544) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 7305676349792728727578) (lf 14966972619) (lf 14966972619)) (lf 1859763)) (node (node (lf 3288473613) (lf 8634031075386093895708) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 1008923970986836054) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 891813893100847152) (lf 66526963769429) (lf 66526963769429)) (lf 3227913)) (node (node (lf 10805747849) (lf 7379562420672666271798) (lf 10805747849) (lf 10805747849)) (node (lf 1441187618913386528) (lf 891813890416492552) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6913040483) (lf 130857453863000) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 35736342749213) (lf 963872581550260282) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486466154191170060422) (lf 693635712381304852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071986469458690250) (lf 3457387))) (node (node (node (lf 1237127) (lf 15033491552) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 8486457149184428113996) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 8781541976481743814682) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 1543675923) (lf 128653330300956) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 8634112177562782056544) (lf 16711688377) (lf 16711688377)) (node (lf 122060556288154) (lf 882809992917844030) (lf 122060556288154) (lf 122060556288154)) (lf 3178773)) (node (node (lf 10537361555) (lf 8486421108292781178934) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 6272559594774731063308) (lf 1597507) (lf 1597507)) (lf 65427854647335) (lf 3342661)) (node (node (lf 106113677893777) (lf 109964048269376) (lf 106113677893777) (lf 106113677893777)) (node (lf 128106595147913) (lf 7010456384819777716246) (lf 128106595147913) (lf 128106595147913)) (lf 1974509) (lf 3424633))) (node (node (node (lf 9887580933094851559428) (lf 6863008536317934354460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132504104607919) (lf 1080976068271964236) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762974726246480931749908) (lf 1071957877122252832) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007675)) (node (node (lf 1243039678052057092) (lf 1008916274136809512) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 104466155389082) (lf 128658296356966) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101304989) (lf 111063023157322) (lf 15101304989) (lf 15101304989)) (lf 3391773)) (node (node (lf 121506840682651) (lf 8486511180285328752694) (lf 121506840682651) (lf 121506840682651)) (node (lf 46734412161093) (lf 7010456379322219577356) (lf 46734412161093) (lf 46734412161093)) (lf 135805726941383) (lf 3244369)) (node (node (lf 88859811084653856798556166) (lf 8265105220901695832128) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 7231916392896497319958) (lf 15772262603) (lf 15772262603)) (lf 1080995317913796814) (lf 819740903148535836))) (node (node (node (lf 647215) (lf 8855301932278463594524) (lf 647215) (lf 647215)) (node (lf 12349489300) (lf 1008922871475208276) (lf 12349489300) (lf 12349489300)) (node (lf 135804653068487) (lf 101166210547750) (lf 135804653068487) (lf 135804653068487)) (lf 17248952513)) (node (node (lf 10256777044238822162438) (lf 1035951066443415592) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115691372719) (lf 12348989528) (lf 106115691372719) (lf 106115691372719)) (node (lf 14967038111) (lf 999903577189843006) (lf 14967038111) (lf 14967038111)) (lf 3457321)) (node (node (lf 4228112411) (lf 9150449853951027707962) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 101164465717260) (lf 1630279) (lf 1630279)) (lf 131957033582792) (lf 3277151)) (node (node (lf 90068884532267569981440010) (lf 131954281152576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062962225558880396) (lf 8781505945485701529622) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1085498367919587504) (lf 12214255627))))) (node (node (node (node (node (lf 155653) (lf 1008911876090232839) (lf 155653) (lf 155653)) (node (lf 128655344124075) (lf 112163608428616) (lf 128655344124075) (lf 128655344124075)) (node (lf 647243) (lf 127553415872534) (lf 647243) (lf 647243)) (lf 974947)) (node (node (lf 1695889) (lf 7822338307344378200092) (lf 1695889) (lf 1695889)) (node (lf 101717107957927) (lf 1053958868151599188) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 891803991590617126) (lf 999917328870719638) (lf 999917328870719638)) (lf 3252619)) (node (node (lf 12282224791) (lf 15435874344) (lf 12282224791) (lf 12282224791)) (node (lf 864796144299327646) (lf 7305577260705321746440) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510338081) (lf 127556502880324) (lf 6510338081) (lf 6510338081)) (lf 3326251)) (node (node (lf 10805829787) (lf 7896125300132025040954) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 7305766414088694906892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 59930565173291) (lf 3490145))) (node (node (node (lf 872488965) (lf 1117009264881107028) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 123158724870216) (lf 7449468971) (lf 7449468971)) (node (lf 1071978770998051014) (lf 792718202718519322) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 958549)) (node (node (lf 3288604689) (lf 963856088875843612) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 1117010363385938006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987498056) (lf 1071957878195994672) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3195149)) (node (node (lf 101165808402580) (lf 864791190724673590) (lf 101165808402580) (lf 101165808402580)) (node (lf 141300197744817) (lf 855758701897170952) (lf 141300197744817) (lf 141300197744817)) (lf 15504007363) (lf 3350935)) (node (node (lf 10625756967207516225564) (lf 1080966172667314234) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 48933166964805) (lf 1044928581970771988) (lf 48933166964805) (lf 48933166964805)) (lf 1941613) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 15436144742) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622121) (lf 8265105227498765598796) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761491) (lf 828759099197227040) (lf 1761491) (lf 1761491)) (lf 206716307161204)) (node (node (lf 12013707411) (lf 1008906378532012072) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 131956428636256) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 127556101013566) (lf 6510321741) (lf 6510321741)) (lf 3211543)) (node (node (lf 837756402579759250) (lf 954863183272247350) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 13356277955) (lf 7305577262904345001996) (lf 13356277955) (lf 13356277955)) (lf 128108608643271) (lf 3293511)) (node (node (lf 15101075617) (lf 8855355995265201438784) (lf 15101075617) (lf 15101075617)) (node (lf 127556839325832) (lf 7010483406417541988374) (lf 127556839325832) (lf 127556839325832)) (lf 61030076833839) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 819740900799725596) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564880016) (lf 9150639015030982262860) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 990909030104334484) (lf 8781532972581023940640) (lf 990909030104334484) (lf 990909030104334484)) (lf 892989)) (node (node (lf 10537312403) (lf 112156897542184) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 130854232637528) (lf 53332690001951) (lf 53332690001951)) (lf 3244321)) (node (node (lf 121506840682637) (lf 1053942375477182518) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681079912863791333380) (lf 720652912099065868) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870068535266394278) (lf 3424597)) (node (node (lf 126455515504774) (lf 8486511185782886891584) (lf 126455515504774) (lf 126455515504774)) (node (lf 1679437) (lf 909828289865531414) (lf 1679437) (lf 1679437)) (lf 1076488969238724782) (lf 112159246352424)))) (node (node (node (node (lf 286727) (lf 12885426187) (lf 286727) (lf 286727)) (node (lf 1941675) (lf 8486457146985404858440) (lf 1941675) (lf 1941675)) (node (lf 5302214727) (lf 828750302701420570) (lf 5302214727) (lf 5302214727)) (lf 811091)) (node (node (lf 1433759) (lf 8486421093999130017820) (lf 1433759) (lf 1433759)) (node (lf 135802505339063) (lf 8634112170965712289876) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 855777393594843178) (lf 53332287348821) (lf 53332287348821)) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 16643981352) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581121) (lf 828750301493461000) (lf 1581121) (lf 1581121)) (node (lf 141302345490593) (lf 127556637098054) (lf 141302345490593) (lf 141302345490593)) (lf 3309873)) (node (node (lf 10671579287) (lf 8633995063081749282874) (lf 10671579287) (lf 10671579287)) (node (lf 118211393167559) (lf 8781559983183671934988) (lf 118211393167559) (lf 118211393167559)) (lf 109412288176133265261609002) (lf 3424613))) (node (node (node (lf 4630618117) (lf 1008923970718318603) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 128656283091016) (lf 11879702699) (lf 11879702699)) (node (lf 7584096329) (lf 127555698114586) (lf 7584096329) (lf 7584096329)) (lf 8121147447)) (node (node (lf 10805715085) (lf 8486511165991677591580) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 9150666042126304673878) (lf 12953526455) (lf 12953526455)) (node (lf 14832722075) (lf 891809489148756016) (lf 14832722075) (lf 14832722075)) (lf 3326221)) (node (node (lf 1269787) (lf 8265042165009354391606) (lf 1269787) (lf 1269787)) (node (lf 141300197695649) (lf 891787498916200456) (lf 141300197695649) (lf 141300197695649)) (lf 13134604257418382426180) (lf 3473729)) (node (node (lf 10805829789) (lf 128655343566906) (lf 10805829789) (lf 10805829789)) (node (lf 48933166964745) (lf 127555698065428) (lf 48933166964745) (lf 48933166964745)) (lf 7584194661) (lf 3482023))) (node (node (node (lf 13490069641) (lf 16107044875) (lf 13490069641) (lf 13490069641)) (node (lf 62126769446953) (lf 8486511192379956658252) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728659) (lf 8191147090228696973344) (lf 1728659) (lf 1728659)) (lf 141303956185273)) (node (node (lf 14161207443) (lf 12214255656) (lf 14161207443) (lf 14161207443)) (node (lf 94905178115550791936065562) (lf 15435874404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241755165) (lf 107764488273988) (lf 6241755165) (lf 6241755165)) (lf 3326231)) (node (node (lf 15944730714125) (lf 9150539923744552026166) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1044916486805815308) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3244363)) (node (node (lf 30239321546787) (lf 8265096213702441074752) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291179273090748661770) (lf 828753600967917590) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503516619794991923246) (lf 3416479))) (node (node (node (lf 253969) (lf 8633913981795782049820) (lf 253969) (lf 253969)) (node (lf 1466515) (lf 136353133035596) (lf 1466515) (lf 1466515)) (node (lf 52232775720983) (lf 8781650066171335786528) (lf 52232775720983) (lf 52232775720983)) (lf 2105565)) (node (node (lf 1745045) (lf 116554944118824) (lf 1745045) (lf 1745045)) (node (lf 34638576148527) (lf 882782501033508876) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 7305793463174249873470) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162407)) (node (node (lf 990879889489035404) (lf 8855491097756464660534) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 747674509863337996) (lf 117111747289283) (lf 117111747289283)) (lf 9076870067985174806694) (lf 3211609)) (node (node (lf 162730942472230) (lf 1035933474257403968) (lf 162730942472230) (lf 162730942472230)) (node (lf 5167947789) (lf 1071957876451164182) (lf 5167947789) (lf 5167947789)) (lf 132507192107241) (lf 131950455947304)))) (node (node (node (node (lf 286739) (lf 1053954470104891403) (lf 286739) (lf 286739)) (node (lf 129754184630412) (lf 8265105225299742343240) (lf 129754184630412) (lf 129754184630412)) (node (lf 7449731143) (lf 8191075029336124031002) (lf 7449731143) (lf 7449731143)) (lf 2023635)) (node (node (lf 1187857) (lf 8265096193911231774748) (lf 1187857) (lf 1187857)) (node (lf 105015642841255) (lf 9150666041026793046100) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769431) (lf 127554758049834) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 10805764233) (lf 8264979114614571089974) (lf 10805764233) (lf 10805764233)) (node (lf 1441187619047702560) (lf 828755799051681800) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 140752589668512) (lf 127556905533514) (lf 140752589668512) (lf 140752589668512)) (lf 3359035)) (node (node (lf 14966579351) (lf 8486457139288823463994) (lf 14966579351) (lf 14966579351)) (node (lf 127008023109831) (lf 6493929535256949604372) (lf 127008023109831) (lf 127008023109831)) (lf 131407411962027) (lf 3359083))) (node (node (node (lf 319495) (lf 14362001419) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 7896161338824648720460) (lf 11745452199) (lf 11745452199)) (node (lf 12396716473472877395984) (lf 891797394520850458) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 16712130791)) (node (node (lf 11879587985) (lf 1053928081826021404) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 1053965465221365856) (lf 136902151184567) (lf 136902151184567)) (node (lf 14161633435) (lf 999895880608448560) (lf 14161633435) (lf 14161633435)) (lf 3260687)) (node (node (lf 10404224882845061103626) (lf 7896125297933001785398) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1153027620231119008) (lf 5682263784414951669772) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1892455) (lf 3178821)) (node (node (lf 10805813393) (lf 7896107289032050409536) (lf 10805813393) (lf 10805813393)) (node (lf 5973286921) (lf 5903651740395191353366) (lf 5973286921) (lf 5973286921)) (lf 15906726093) (lf 3252619))) (node (node (node (lf 352267) (lf 954848888546983964) (lf 352267) (lf 352267)) (node (lf 91882494649641645491159056) (lf 123158993305676) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48933972254741) (lf 101165807894560) (lf 48933972254741) (lf 48933972254741)) (lf 136905708339384)) (node (node (lf 1220629) (lf 954868679756480552) (lf 1220629) (lf 1220629)) (node (lf 102816351084699) (lf 1117024657037197412) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810589) (lf 999907981276201030) (lf 1810589) (lf 1810589)) (lf 3277083)) (node (node (lf 85837127663781805736280076) (lf 8855401025763917086774) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235375299) (lf 8781325796003048243212) (lf 15235375299) (lf 15235375299)) (lf 131407143526599) (lf 3457357)) (node (node (lf 56628540137507) (lf 8855392024062220468288) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206509478091) (lf 1044928582104989718) (lf 129206509478091) (lf 129206509478091)) (lf 132507192058063) (lf 3539325))) (node (node (node (lf 385035) (lf 7379562406379015110684) (lf 385035) (lf 385035)) (node (lf 1515699) (lf 8855401042256591503444) (lf 1515699) (lf 1515699)) (node (lf 122609976631495) (lf 882806693175001126) (lf 122609976631495) (lf 122609976631495)) (lf 17249018081)) (node (node (lf 47832447049751) (lf 1008923970718318632) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691405495) (lf 101166210834470) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321375) (lf 891817185730150462) (lf 15101321375) (lf 15101321375)) (lf 3309863)) (node (node (lf 4228128799) (lf 7379562422871689527354) (lf 4228128799) (lf 4228128799)) (node (lf 116561655931074) (lf 855785093665898508) (lf 116561655931074) (lf 116561655931074)) (lf 136905372803273) (lf 3162463)) (node (node (lf 10994520702000933650442) (lf 126456722931776) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 855766398478565398) (lf 121509793849485) (lf 121509793849485)) (lf 141303419314353) (lf 963870384875814966)))) (node (node (node (node (lf 1204359) (lf 13690830859) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 8191120065332397817882) (lf 16040714443) (lf 16040714443)) (lf 1728691)) (node (node (lf 139277) (lf 8855392004271011168284) (lf 139277) (lf 139277)) (node (lf 135802505322663) (lf 8634085150467459645526) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 909828291610361904) (lf 66526426865737) (lf 66526426865737)) (lf 3260681)) (node (node (lf 12416360585) (lf 7527136373262611120182) (lf 12416360585) (lf 12416360585)) (node (lf 106115691389105) (lf 909828288926007304) (lf 106115691389105) (lf 106115691389105)) (lf 7181475939) (lf 3522875)) (node (node (lf 53330676293661) (lf 117660227125306) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486466157489772093574) (lf 828750302298767380) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1071986469458690218) (lf 3162479))) (node (node (node (lf 1368199) (lf 15033171979) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 8634031101774372962380) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 999883785980543002) (lf 14430150867) (lf 14430150867)) (lf 16577781943)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (node (lf 2039993) (lf 8855473106447699329120) (lf 2039993) (lf 2039993)) (node (lf 120960373571738) (lf 891817192172601406) (lf 120960373571738) (lf 120960373571738)) (lf 3195157)) (node (node (lf 12550643867) (lf 8855355989767643299894) (lf 12550643867) (lf 12550643867)) (node (lf 4765294659) (lf 6493920523659648335884) (lf 4765294659) (lf 4765294659)) (lf 13208400242012121219142) (lf 3162439)) (node (node (lf 123705863938193) (lf 7822338327135587500096) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595131529) (lf 8191048005539336503318) (lf 128106595131529) (lf 128106595131529)) (lf 1941709) (lf 3449251))) (node (node (node (lf 81000833945388945089052676) (lf 7084369465202851627036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460881) (lf 1117004865827799116) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400518164) (lf 855771896036704288) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1007725)) (node (node (lf 1243039678521843716) (lf 1117002666804314152) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 102816283967642) (lf 131956831289446) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832804045) (lf 127556906319946) (lf 14832804045) (lf 14832804045)) (lf 3490077)) (node (node (lf 86322065875085) (lf 8634085132875273601078) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 7453178237092054122508) (lf 55530505183301) (lf 55530505183301)) (lf 135805726941351) (lf 3260753)) (node (node (lf 88859811120685952419553286) (lf 8634040102376557953088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893198019) (lf 792716003695263766) (lf 13893198019) (lf 13893198019)) (lf 1080995317913796782) (lf 963856091224653852))) (node (node (node (lf 81605370723245044590002182) (lf 9150449837458353291292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 8634085149367948017748) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 999900283486847014) (lf 122609976533143) (lf 122609976533143)) (lf 17248821441)) (node (node (lf 10256777044239291965446) (lf 15033172008) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911309487) (lf 12349038680) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926440472734) (lf 127556100227134) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195179)) (node (node (lf 6375596059) (lf 105565599039546) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 999900281742016524) (lf 56630687899719) (lf 56630687899719)) (lf 136355080093896) (lf 3318163)) (node (node (lf 12550791339) (lf 136352327729216) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097464460) (lf 891795195497594902) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1153054011731837104) (lf 963872583899070522))))) (node (node (node (node (node (lf 286725) (lf 1008911876090232843) (lf 286725) (lf 286725)) (node (lf 1450155) (lf 7896161336625625464904) (lf 1450155) (lf 1450155)) (node (lf 647239) (lf 1071939182068957206) (lf 647239) (lf 647239)) (lf 974931)) (node (node (lf 1302663) (lf 7896125283639350624284) (lf 1302663) (lf 1302663)) (node (lf 101717107957911) (lf 1080980466318475348) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 127554489614374) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3285391)) (node (node (lf 14429708439) (lf 1080992560946429992) (lf 14429708439) (lf 14429708439)) (node (lf 864796144299262110) (lf 666607517547266056) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6510288929) (lf 1071964470836396100) (lf 6510288929) (lf 6510288929)) (lf 3178801)) (node (node (lf 10805829783) (lf 8265060181606887161914) (lf 10805829783) (lf 10805829783)) (node (lf 113812943986883) (lf 855760900920426508) (lf 113812943986883) (lf 113812943986883)) (lf 59930564976683) (lf 3514795))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 1117002666804543560) (lf 4228243495) (lf 4228243495)) (node (lf 6510190665) (lf 855785094605422618) (lf 6510190665) (lf 6510190665)) (lf 2023543)) (node (node (lf 270353) (lf 9150548916650155622428) (lf 270353) (lf 270353)) (node (lf 9076626847213796245654) (lf 14362116182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900407449987481672) (lf 7305766433879904206896) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244301)) (node (node (lf 101165137297544) (lf 105565330604086) (lf 101165137297544) (lf 101165137297544)) (node (lf 141300197744801) (lf 7305793433487435923464) (lf 141300197744801) (lf 141300197744801)) (lf 15772442819) (lf 3375425)) (node (node (lf 87046201075363972919820304) (lf 12483067962) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 828759098391920660) (lf 40136939708425) (lf 40136939708425)) (lf 7584194667) (lf 3342703))) (node (node (node (lf 79791760605864921497911300) (lf 15435874315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695688745) (lf 963882477154910284) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430134467) (lf 7231916398394055458848) (lf 14430134467) (lf 14430134467)) (lf 1693419988264583256)) (node (node (lf 14161191059) (lf 100062269456424) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 136354475212896) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321693) (lf 1071961177267748926) (lf 6510321693) (lf 6510321693)) (lf 3227927)) (node (node (lf 1286173) (lf 8486457137089800208438) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 7453151215494289850380) (lf 13624713411) (lf 13624713411)) (lf 128108608643239) (lf 3342663)) (node (node (lf 8265006124671624773776) (lf 9150503900445091135552) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127556839309448) (lf 720658409657204758) (lf 127556839309448) (lf 127556839309448)) (lf 110620845065368920025317422) (lf 3219847))) (node (node (node (lf 13758505101) (lf 100066027552796) (lf 13758505101) (lf 13758505101)) (node (lf 3959873587) (lf 128656551526476) (lf 3959873587) (lf 3959873587)) (node (lf 120960574849172) (lf 1044943975939096608) (lf 120960574849172) (lf 120960574849172)) (lf 761917)) (node (node (lf 117108525670547) (lf 1080976068271767592) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 136355548954736) (lf 35738356244535) (lf 35738356244535)) (node (lf 1576312652513853518) (lf 127558248497246) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3277089)) (node (node (lf 990879889489084564) (lf 1080963973644058678) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681115943860034904068) (lf 8781370831999322030092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 8781695141208057757862) (lf 3473749)) (node (node (lf 126456052375686) (lf 8634085138372831739968) (lf 126456052375686) (lf 126456052375686)) (node (lf 5167996997) (lf 101165136805910) (lf 5167996997) (lf 5167996997)) (lf 1974385) (lf 116557292929064)))) (node (node (node (node (lf 155659) (lf 1008916274136809479) (lf 155659) (lf 155659)) (node (lf 1450125) (lf 8634031099575349706824) (lf 1450125) (lf 1450125)) (node (lf 6375989323) (lf 7010483408616565243930) (lf 6375989323) (lf 6375989323)) (lf 811059)) (node (node (lf 1695903) (lf 8633995046589074866204) (lf 1695903) (lf 1695903)) (node (lf 101717107859607) (lf 8855473099850629562452) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 7453376411968333201450) (lf 48934106603593) (lf 48934106603593)) (lf 3482023)) (node (node (lf 10805764245) (lf 7084387493895012302902) (lf 10805764245) (lf 10805764245)) (node (lf 35738356162593) (lf 828753600028393480) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589668572) (lf 1071965570348023878) (lf 140752589668572) (lf 140752589668572)) (lf 3359031)) (node (node (lf 12819095707) (lf 112162668904506) (lf 12819095707) (lf 12819095707)) (node (lf 127008023060679) (lf 999876089399148556) (lf 127008023060679) (lf 127008023060679)) (lf 109412288167125515646877738) (lf 3457381))) (node (node (node (lf 4630683653) (lf 1035945571099918422) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 9150666034429723279432) (lf 11879702695) (lf 11879702695)) (node (lf 12396644405983100600336) (lf 1071957876719599642) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 7986798679)) (node (node (lf 11879456909) (lf 8634085118581622439964) (lf 11879456909) (lf 11879456909)) (node (lf 1515703) (lf 131955757547606) (lf 1515703) (lf 1515703)) (node (lf 14967005387) (lf 8191246178216592326704) (lf 14967005387) (lf 14967005387)) (lf 3162383)) (node (node (lf 32437539397651) (lf 9150485880549023481910) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197630113) (lf 1044943974328483848) (lf 141300197630113) (lf 141300197630113)) (lf 1603345246266892386) (lf 3506497)) (node (node (lf 123705863954589) (lf 131953878499386) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973286981) (lf 7305766418486741418004) (lf 5973286981) (lf 5973286981)) (lf 7584194637) (lf 3359091))) (node (node (node (lf 109960827576454) (lf 16644104312) (lf 109960827576454) (lf 109960827576454)) (node (lf 11215908654132681310224) (lf 8634085144969901506636) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1744981) (lf 8781442900588476366880) (lf 1744981) (lf 1744981)) (lf 140754200477928)) (node (node (lf 12013756563) (lf 102261292744744) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 1080992560946430052) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 127556503666756) (lf 1843421) (lf 1843421)) (lf 3162395)) (node (node (lf 18143888187405) (lf 116560447045686) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 8781316788803793485836) (lf 14161600707) (lf 14161600707)) (lf 135805324288199) (lf 3342667)) (node (node (lf 30239724216359) (lf 954868680830386240) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328513094859710474) (lf 1044926383081701398) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 385041) (lf 8855274910680699322396) (lf 385041) (lf 385041)) (node (lf 12550856883) (lf 8265105231896812109908) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 828755801064947750) (lf 48934106488855) (lf 48934106488855)) (lf 1941725)) (node (node (lf 14295474325) (lf 1053958868151468072) (lf 14295474325) (lf 14295474325)) (node (lf 96111964126363120197550110) (lf 882790197614903322) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1576312102153994270) (lf 882809986475393086) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3211559)) (node (node (lf 1302559) (lf 128655075131446) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 7305676342096147333132) (lf 117111747322053) (lf 117111747322053)) (lf 136905372803303) (lf 3227993)) (node (node (lf 162730472685576) (lf 1053947873035321408) (lf 162730472685576) (lf 162730472685576)) (node (lf 100344827939107644646129676) (lf 7231979443291280621590) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303419363561) (lf 1105960)))) (node (node (node (node (lf 548883) (lf 1117004866834595916) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 963880278131654728) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 8781370839695903424538) (lf 7449862223) (lf 7449862223)) (lf 2023603)) (node (node (lf 1140957193) (lf 954848889621086236) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 131955623329876) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426882121) (lf 855785096081817648) (lf 66526426882121) (lf 66526426882121)) (lf 3178761)) (node (node (lf 12416458903) (lf 837769592960401462) (lf 12416458903) (lf 12416458903)) (node (lf 11806208975238779502624) (lf 855785093397463048) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 140752589652128) (lf 127558247759960) (lf 140752589652128) (lf 140752589652128)) (lf 3391803)) (node (node (lf 14966841503) (lf 8634031091878768312378) (lf 14966841503) (lf 14966841503)) (node (lf 7896134315035445444742) (lf 8781325800401094754324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 131407411765419) (lf 3391851))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 8265096220299510841420) (lf 12819226795) (lf 12819226795)) (node (lf 12396716473472743178256) (lf 8191246166121964421146) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 16712130775)) (node (node (lf 792721505079361672) (lf 10469802012) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711622839) (lf 1117015860944076896) (lf 16711622839) (lf 16711622839)) (node (lf 122060556353738) (lf 127555160703024) (lf 122060556353738) (lf 122060556353738)) (lf 3293455)) (node (node (lf 10671595675) (lf 8265060179407863906358) (lf 10671595675) (lf 10671595675)) (node (lf 1153027620231053472) (lf 5903624713299868942348) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 56631493189671) (lf 3195205)) (node (node (lf 12953329821) (lf 8265042170506912530496) (lf 12953329821) (lf 12953329821)) (node (lf 128106595147973) (lf 6493947550754970746902) (lf 128106595147973) (lf 128106595147973)) (lf 1941739) (lf 3375481))) (node (node (node (lf 614411) (lf 1008892084880736284) (lf 614411) (lf 614411)) (node (lf 12953460911) (lf 1035940071327170636) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400632900) (lf 999900283084193824) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140754200363192)) (node (node (lf 1243008891726479364) (lf 963875879145439272) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 104466155454634) (lf 16107044964) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101305045) (lf 127556637884486) (lf 15101305045) (lf 15101305045)) (lf 3326235)) (node (node (lf 88521223397525) (lf 117659958689846) (lf 88521223397525) (lf 88521223397525)) (node (lf 8338874188302428700867) (lf 6272586616372495335436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407143526567) (lf 3178833)) (node (node (lf 56628540203047) (lf 9150539929242110165056) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980291) (lf 828759098526138390) (lf 13758980291) (lf 13758980291)) (lf 131407411994831) (lf 3383707))) (node (node (node (lf 385055) (lf 7822284264148849655836) (lf 385055) (lf 385055)) (node (lf 1466517) (lf 9150548947436481200212) (lf 1466517) (lf 1466517)) (node (lf 122609976631447) (lf 891813892429758502) (lf 122609976631447) (lf 122609976631447)) (lf 17249018049)) (node (node (lf 10256632915856606773254) (lf 14362001448) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405487) (lf 882802292242808880) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025162959) (lf 8191246185913173721150) (lf 123710025162959) (lf 123710025162959)) (lf 3326247)) (node (node (lf 6375612447) (lf 864793389747929146) (lf 6375612447) (lf 6375612447)) (node (lf 116561924366530) (lf 882806691430170636) (lf 116561924366530) (lf 116561924366530)) (lf 1117024664621465800) (lf 3211615)) (node (node (lf 10994736874783047434250) (lf 8855491103254022799424) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472097464516) (lf 8191210135125922136086) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1153054011731837160) (lf 1008906381149601846)))) (node (node (node (node (lf 1597575) (lf 963886877550231636) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 8486511190180933402696) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 8781415875692177211418) (lf 14966972615) (lf 14966972615)) (lf 135255098540210)) (node (node (lf 2214731785) (lf 9150539909450900865052) (lf 2214731785) (lf 2214731785)) (node (lf 135802505322647) (lf 8855446079352376918102) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 101166881636400) (lf 66526963769417) (lf 66526963769417)) (lf 3293449)) (node (node (lf 12416458889) (lf 7822284278442500816950) (lf 12416458889) (lf 12416458889)) (node (lf 106115691389089) (lf 101164197281800) (lf 106115691389089) (lf 106115691389089)) (lf 6778806307) (lf 3162431)) (node (node (lf 53330676293649) (lf 1008908577824047162) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486466157489704943750) (lf 7010483405318030360596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1071986469458493610) (lf 3244399))) (node (node (node (lf 1630343) (lf 819207) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 8855392030659290234956) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 127553684307994) (lf 1745107) (lf 1745107)) (lf 16577650871)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 126458870415456) (lf 16711688377) (lf 16711688377)) (node (lf 122059885199514) (lf 909831590682116158) (lf 122059885199514) (lf 122059885199514)) (lf 3227925)) (node (node (lf 10671579283) (lf 112162400469046) (lf 10671579283) (lf 10671579283)) (node (lf 5033730115) (lf 828743704692031500) (lf 5033730115) (lf 5033730115)) (lf 13208400242012121219110) (lf 3211591)) (node (node (lf 123708011454621) (lf 7896125303430559924288) (lf 123708011454621) (lf 123708011454621)) (node (lf 127556839325892) (lf 1044919786011836438) (lf 127556839325892) (lf 127556839325892)) (lf 1957999) (lf 3473785))) (node (node (node (lf 9887797105876965343236) (lf 7527091322972686172188) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16174817457) (lf 13691027532) (lf 16174817457) (lf 16174817457)) (node (lf 120960574963908) (lf 8191210140623480274976) (lf 120960574963908) (lf 120960574963908)) (lf 1007709)) (node (node (lf 10537312403) (lf 13422362664) (lf 10537312403) (lf 10537312403)) (node (lf 4362575931) (lf 136354877866086) (lf 4362575931) (lf 4362575931)) (node (lf 14832803997) (lf 1071967774337515594) (lf 14832803997) (lf 14832803997)) (lf 3522845)) (node (node (lf 121506572230797) (lf 8855446061760190873654) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042054213) (lf 693631314334793740) (lf 55531042054213) (lf 55531042054213)) (lf 131407143297191) (lf 3293521)) (node (node (lf 88859811120685952352403462) (lf 9150548936441364922432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772278987) (lf 1044931880639922198) (lf 15772278987) (lf 15772278987)) (lf 8855513644349823500462) (lf 10470088732))) (node (node (node (lf 1187975) (lf 105563585773596) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 8855446078252865290324) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 127555698212902) (lf 135804653068439) (lf 135804653068439)) (lf 1157561459784024256)) (node (node (lf 84023517546408279781031942) (lf 128649974808616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911309471) (lf 107760394633284) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 891820484265033796) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 4228112407) (lf 9150485882748046737466) (lf 4228112407) (lf 4228112407)) (node (lf 98530627489893313900199942) (lf 127555697999884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1117024664621465800) (lf 3342687)) (node (node (lf 15772016811) (lf 7822338331533634011208) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 1044943975268007958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1153054011731804336) (lf 1080966172666970123))))))
set_option maxRecDepth 524288 in
private def p31266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111425e47018b6e085236ac7010da91c8e3be87229cf319b41994be598f209fc5f2474f8e4a1d3a367c7c50d9d39de0c380929ceb04040694e73871e122237ec6fd03f539c611c85e4809f00e402746b58ae2013a03ec6b500f939be1dd804e8ddb1bb402f4e6d8166024a735c5e9086139a618781a09ccf17044854e6580aa37d2731c73d0d2d1a2e01880570d16391270ace15035139861a08e389baf375c03e4dad844236b23d7c4cd0f5d397e39f874b8f8e1d2a72ec22d01251abe018807d0d5e1f1434b8047000e36ba72dc261012537660188e5a8e8301f46ec80f88d6701f435786b30f8a1ed434b87411cb70114004837e9a6734cc21a4e59807a08bc0494e57876210ba72ac04b1ca737dc0d44e4d82f6014c7264e3d806238f2728c4ff086921d618788749c9f09fc37a4e4d817e09fc6fa4e4b810a0992724c02500bd3916202803106823912723c0311c8b0eac1c04e3f9c7e01f2721c7570861390611c82049c7f1acc34d80469c7b002402246b98d7201f271dc03101f138e62c483d09c6f14146984e358d361d6a719c2c512f938c6357807c9b5f36bc0ed4e2f81de11923d8c7cd0f621842716cda9009538ae15782a49c530c3c12a4de18a0a10d26ddc30d04c91bd60188de10efa1bd40ec8015000e36ea6f0c0310d3e1b2c6f04dd79bae07726dfc07d1b7e06a2713c6c70da51c0e3be87028e731ed439c47478e4a1d1a712c5f104c91bb6376807c8d631ac403e4d3180fa10d469886ae9c47009c018809f0292011435e80d69c43383418d4e1f8062025c02d80451c3b1a6c3534e03807a380a70dc231060d07d602a81f49c3307b470bc6fb0f7d1c5e3e687169c2b1b1c37247018f461c02709c2ad054938463b087250d59383e0e285169c1b1eec39546898d121d82705c235040938263228e078cd21ee43e687ca8df71eb437d41138226381608783348d231a443b44e03845e078a700c24d06251c9e36386fe8e2b1c543eb87268f771ef43dd46b78d6e01f26ffc0d504f51d8e3e687629bfb03a413d469586261a5438a4dfb831e0c2a35ec6bd0f8e1a626e3c1f70dfb01f46e386fc9bf3072429c81de8de31ed43784df78dca1a6e3da869a9b5700d40f58daa9beb00cc03e8dd901fd37ce3eb87149bbf1bf46ef82509b57009c02146a58f8e1a92693cdab04a11ebe30886691a4e1eba6f3c055006a07246f381f70dde37c63e386fc9baf375c3784dd3806a379a376c6af0f8a1a8a345c7470d1301f434586b88d031bb437a86810d121a5c3a28dd29bdf1acc03e4dd39ba6011a6f6c07d07021acc6f5c7b50e8137a637a877d0e89379e0e481da9bcb08dc1024de3817e1a1a6f0c043000a03da6eacdd500f9377e3e387089bbb08ec01e828903c5376e6ec807c8d0f1a1c03e46c78f6a1b1a6ecc6c71baf1ed435946878d0e1ad26eac6b704a61c36344870c9ba700241c046c38f8a1b0a6e8c0431b5301f46d486968d931e8c36a46878d0e1b2407b4db79b6e1bb26e7c17901ed373608d827a9b971f1437646d18f8e1b4239ec7c50e79372603e86d11b8f1f1c3584dc586460c1a6e1c6e10345370603e8dbf9b521b826dec6c90f461bca6ddc0f7008636e63618db78f8a1a5a6dac6e31b671f1c35e4db18d121bd23cbc7cd0f2d36be37a807d0d121ada342c6a70d0a1afc06b4dad839207626d5c07d0e0e36a63e286ae9b4f02046d2c0830615368e01e823b03c51eae01e823b03c91a3e2f583058d1e1eaa181c305011a0c0a389c36f09ba117a349c6930e25193e2b9864e8d231a443e047278e4e0c526d0c109054d367e31486429b3b06d40b64d739ae61c52346c7bb0d1a1cac1894d9b84d209ea6ccc1971b1a0c1a53fc63914fd0ad631c8677056a194a6b8c6731ae1365e33383149b2b042424446958d2a1c9a6c9c0e91b11364618a82831b1f1c9c387c7d70e1d363604884fc9b17065c1844d8984d6361e15e827a9b0b03ac0b34d83887a360626f80eb08c135fe22284d101da11826bec2b901da09ea6bdc4d30ce135e631b8d778cee35d615d86528ecb1ef43b24d738fae1eda6b8c56f0c9d098e2ba864e84b7098c12d80929adf00842944d6d8cd21f3c346878d0a5d35ae2da8d6989a60f6c1fb4d678f761ef43c14d6588fa11d40694d638cea195a38fc7c50e3d35861d48b2e9abf00fc1cc863b072d357600480050002101c1d4846f06fe03e46adc7431ab31e8c3644d57807e10646aac3990a9f15142a7861e9aa7022c0114d518b5a188c2998d4f8cd21e343de87ce890b18ec242803f08320e626a6c03f08320e5a6a5c4230125352626c83fc9a8f184c30c84869a8b19dc32b4d438c6a19526a0c40508651dd63e287749a7f01fc04381c69a7b02340e34d3b8b0215ec31a861e9a7300e4059804e9a6f00e41de804e9a6b02d419482649a671cf4698c7c50ead34be07080229a5b08cc2f1448b891618542424d2b8cd20c4c3e587cd0e5134a627086709a4f1f5c3e44d258c4219142978d238f721e2e3e6878a9a4316f468fc4d90ce12a7e33a8a7f856e194a4bcc6190c2a15a42b1823d03c521ee43d8a7f09222a7a43dc495093629d2323c6210c5a191a437c87b05be0b8c437487b90f60b844bc44438882110c0114d1d8cb6099c17382df059124ae68e892b093e254268ec495092e24b2321c6210c85) (ReplayFast.packedGroup 6 0x376e0b98ddb01f93de60c782d3046e0c027bbc2f504de0b5a7bac4e100d205b27b9c23106153dc62118d2c9edf146c2974f6d8876123422c4f6b857a37f27b4c4d70ce13d9e26b8f049ecb135c22f4f63888a12e27b0c0c302893d7e21f87129ebb08dc1844f5b887e117a7acc5b30ce13d5e21185e29eab0d341cc4f538f1a1e627a8c6730ce13d3e1a383709e9b1da43e74f4b8cea19c27a4c4d11e8f10fc2304f4587b63b82783c5a91e0d3a0e09e8e829e871d8c3c5852d0c1a115a7a0c4c906c20fba79fc3591ad53cf626980691e7704f40b54f398c7e0a9279bc43d08c53cd633e850e9e6719e428b479b8f661e6c2c74f31887a1182797c63f02120a92796c20105b93cae26983db096d3ca626a8f229e4f1b743e74f258c7e04242434f23827a12e2790c76508b13c7e11b83068f0719ec33847818f021e0c3b187bb08b2181c3214f0d898e3c3278ec49b08ae0d642004f1b887e12da72dc2591cb53c667068314837b06f40d780929e2f0ae419c4f1584021672703ce070c853c4e10082d69e230804787c26b05ad3c1e02b80551e0d3c3602980511e170b8c784c19d02a93c1e28e858e9e0b19f43384dfb846e0b4c6fd4f03806a1d146f58db11bde00440ed4f0180ae10443c34eff815a024a619c4d309792ef65de81791dfd2ef65de8bbb030230ca5dec17f02f6060c5de4eff82fa05ec5fb4efd8d4a1cfa77dc3811cc6011a77cc14f00b50bbe10e830f05dd3bde291859a9deb087418786b70e460bba779c4db02d90e9e01483a707022e36731804497132e3429c8b889de313e422284b69ddf063406481449ddb16f41ff4515810a020c74385230bc1144628a866d0a213aae02d8eab03453bae067826b02893ba66a28d63038d3b9e0598d369dcb05fc13f80f69dc70ddc26884609dc3111426784f1096d3a761a2847d1d393b7e04e802d07da017a76ec14501a212da76dc19709f9156e2aa855b0c3d14a6294861e9db30d441a7861e8dfb015411182c50df93b5e6db81da97cb2f9465f432b865619c276ac2c106153b4e20f839e9da30edc1cc4ecf88121e1a766c03b0326024a765c02507620fb40228ec99c3a0172763c5f50ce13b162da85a09d87064c118831d05160c0273bc03b1ced3b0613e83089d7f0be40494ebd8b7234a275dc1971a953ae621e87129d6f141c2174eb5867a0dfa759c5d101253ac6060810c9d5f14d41cc4ead83460174755c6a50dc53aa61a583749d4f13243344ea588463a1a6a5c23f1a953a8e35f86a69d4316cc2d04e9f876a141c0258df703453a7620f83969d37179c2bd4e9987da017274bc50703453a561db83969d2703e46de81de9d23020c04083069d1f0d141b84e8d876a012a745c47301fd370e3c38dc29c871e1c7214e8988aa0362743c23f0bc5389e71381329d0b0d141cf4e8384d60b72737c4690a6a0e7a730c69b008d395e21083450731395619e83809bbf08646ef81f69c9b16b43ce4e49847e0c1a723c345076e0dd271dc5b50ce138e66a7852c8d0b1a1402d4e318d36012a714c34506e9388e38181f69c3f19a439883149bf313640e3434b86960d2430f4de982fa1e1a154c23f06110a8615086170551379e6f483809bc300c472a46ed80a21bb26d7c0351b5d375e01a8dd69aab00fc6aa468b881a1a2a340c0370d01121624284869aaf0d346ab4d618146395a3ebc4091bc11f5610e8e288fa7015c71c47d180ae39823e6c2271c991f2e01b8df88f8f02f471147c580a2387a35ac0390d691ef601f8e6e8f6b05cc71d47ad880e391a3d3c0511c911e961108de68f470ed46b040478062011a021c031008501260188048808b00c4022404b8062012a2c7c6590b1d163632c858c8b1719642c545318c4614c2098c0530261076601a81d880bf014402f41f780aa07da099c053026504d60298134870300dc1c0405b80a2016a1e6c05707990dfe01b837e870b00dc1c24383806e0e0a0efc03503bd076e01a81da83bb00d40ee40ff806603fa07cc03301f103ee01980fa81fb00cc07e40f7806603da1e5c05707950f3e02b83ce80bb014402e406180a2018222ec62508b9116e312845a88b3189422c43d180ae0f42322c6210c890b2632d82c8859b196c16642cb8cb60b2a324c6210c91115e312845683f301540fc45338c4614ca296c6230a5914be311852e8e231ef4388478d8f7a1e323cec7cd0f951d4e3e687528db71f3436d476f8f6a1dba35fc7b50d7d1e1e3e28e308e931f143ce47338f8a1d22398c7330e611c76399871c8dbf1ccc36f47858f0e1e123b4c7870ed11b763c386dc8f371eb43cd47938f5a1e4a3aac7ad0ea91e3e3d6878e8f2b1f5c3ca47258e4a1e9a3bfc7250efd1dce39287728ec31c943b0473b8e4a1cea3bec77d0f491dee3d1877a8ee31e8c3b846e78f461b9a00dc7c700351cde3e387368cd31f5433447cf8fa619a23e5c7cb0cd11f263e486688f671f4433446838f9e19a2308c7b30c21006e341801a9b5b00d46d64dcf817e00cc6e742638ce6098a0f1c03d03c5079e01e81e683cb00f40f241e9807a07a21ccc03f0731043601d810c873700fc1cd439d807e0e721cbc03f072d35361a68d4c9cab141c1da8e549d03149c0114dab814236aa73fc5bd07ed07ee02981fa873f00fc1cf47218d8e1c820fdc1350daa07ea73ec4fd1cf7)) (q (ReplayFast.packedGroup 6 0x2d9456785b114c52d962d385ab0b52296a582cb0516ca304a83fc4d708c118be317862b15bd41f605a8510a09b0eac826507b8166099281ec20705b91e8e81e87a3166140f61d5903ca0f318fc23e82a69a9700e40558d4aa0ef0ed42838434a0eb02ac0355073887e12e2838c1911ec11bb604e840b0dd941be33d85fca0db0cfc1f383caa0d70b7418550698a964022833c28b1bf541962dd8264a0c7136c830c679208917760c983088bb7176c04885dc905716c429648218c52146c7fb8644903f20ac4108495103d20ae24d8491105541662d88d24a02714e480950578e660f2a82ac15900d51a363468648a0a705cc052874083eb07d43818fc0a09309f47bc4b5f863a0c22582c14f02922d7a41bc837075620dc1d483a1007220dc1d18b2920aa2c12817c6c701f13b1e01d81269d4706046fcc47301f120de582803b106e00e406a8126906f416482b803f1bf241247638b05106e415a6d5cf4906e120de81780bb004e0e8441b8dab0d3236cc751844f01b540be01f803b20c13b1e81790569bf337e41d08089007e414c826801f0b7a0dca6fccdf9074200fc00f8373076a0ec467f4df9865237e4763803f207937e6043807f09c237e2830c3b517f9416682c8b04a0bf00ec01c8122a0bb134c1fe505b829e416a00dc0550392006a82dc09900b90aae31f82aaa0b300e401d80d50245415e5828039007e0e8459683af164e415606a8f491d450366015809901b12cbe59783a31655414e2f98d3496330e8c58c50518f7e1922763c32b1d8e40fa344c689086540c681886b8a09f1a4432450478d9a40c63bf84ec976718ac3214b05a06209e45824b07814207ac10d87870e821a5c00280428fd311cc0f587e8960b00fc58283ab076a2eca582c03f00722c1c5825031807e411c1d59030a09b34041d98d0ca09707246d74dd38442374a824c3b51959411e01f803916360ea458f50458b7619c2821c6f103b541060b981a8a07f022403f8264906f00fc01e8837190940f61da8d0c960f0ea4583503b8e8637ac6ac8def001e03e281cc51d0b5214ba81bc6190c26122281ac51b0a5915ae1138e4e8acf15ac3098566a06713747985031876a334a06cc14f01b140be1d883b5007e33fa815c3db0b35376e13f82271bb5409e2de8069080138be26f8e2e9f770d041e54efb82f23eea751c01f06e935f6268867081b3017475180d899931fac58d482f8032001c77d47f7833204823f9c5bd1af51fb612f83388fd70eac1d88cc88fcf3bf402e47e3a04e1f8a3f2c43b08ad1f8e3f182bd19c11f8e01f803b00721fcc3f5902709161fa424684930fce1f8c1e283c10aea0dbc3f6842b0fc91fce81782bb0cee194c31a86171f9e40b46be902b105e1fdc24687f2a05f00ec01c82bd0252049c0748d3ea05b18e4158901ca05700f48138c7c9623093418d43a7867a0e9a41bc03f007a00e41d483b51621208e0458087007e00ec81284fc8fe7208c0e987f28fef1fdc0e98836a0531cdc1b1482f905e1fd40e987e8a04f022c043803f007613f431b9025888a122266accd50a7233a2811c4d5204304f40b3501f89aa19c280ec03d007609a4153501b8d3a1d0c1d58dd885df05d417750199b7203f2340c68103b536460bc817b1b21405e26a816ca02b0cf41d2837ea02708a40ed5011885e3986730875aa01f10141f3900d87960d8c39c874ca017354c1cc500988420e62803c55303c9401604280830bc9400e223835586aa187a800c07f1fff0d1c01145ff8442077a2fdc5fb0cd617fa778c4d307a63bc27fec0ab009d3fee78c86489ff3187c20e859306aa0f8a7fbc7b90f1614b27fac63f0c3d3fce22083729fe30abc6cd458b8b8214842c54fef8b7a01a410a4fed98de31e42c48c809daf3b5c0234feb97ae31c413f8c969c77136433e8e3a9fd307140924fe7838a0ce27f2c1c506693f8e3b484568c231da43084fe189c20ff23c0c7810a113f7e3168d249fbb19bc10a4e738c7639ca7edc4d71e613f662e5877d0d6d38263108e089f9714742974fc9887e12f22a1c5430c3d1a3e34787b2973f0a0c3498644822719b40894b639f92309a5adcb5b1f962e7c0a68b629faf19f47074b5b96b6303a349c6930f853f5669c83389fa71da43e086469c3b00940228e1d0f4d3f4634884589f9f18dc3294f219e421a0a7a6cf4d08ad3f3631086430f722e663c5879d0c1214ba5adcb99029e2d6a7e5c14902962d025b2c14d16c93f265ba814b18a13f1e11a81e49f8b36e407b4fc3845e07927e0c05504321ada7dfc349087a0dda768c3451da13ef629c83829f7702fc3a04fb987c6134c7b14fb780ae103c3c34fb5844e060c6f74fb38a0213b27d8c0b51f5f06240494fad816a062c0494fab88420e727d4cb7f00562eb27d3c5ad1edd3e9628e8d249f4714cc7d0cd230c893e7e223847b06a2187a7c9c03b1f253c8e2228f229f3b14742964f9b87d20f9c5a14f998bd60c143df4f97971a0dfa7cac4a50ee61a827c9c03f09153e4601283e900b93e3e39287049f1b1b24354805c826305e405f81309d1300bc7444f8b846e024a35ec3b308aa1af40224f8985a20c0a7c3c0bb017e2cd235ec6bd01b13e162858165038d1d0601987409f07149431e861e9f03021404185e09eff019c10a4f7d812207927bdc18d019204327aac4191ea9) (ReplayFast.packedGroup 6 0x430c24e849b136d47165198a9909322b1a8e1c49d093628928e0ccc1193e0c3c62a46b3806e1aca8dfc67f02cb059433851bd80d23f828ddc0c5018e187a8dcc18b09f943760da90dca36f06241834eed89c23bb28dac4d5096d46ce15b82a28dfb072437e51b180c605a28d7c44d097146b63158629155146ae11982649d7f0bdc75f51a980c6097410a401f803e00e401f83770781408626d81b901d240828d3d1a7093a124450c51a7941e125c53951a59366125c4e551a38c7615928d0c62b155d467e3168970a33b04f425e519b8bd21a228ccc08301020c228cbc345073546560dc8510a1fb16a426490fca327196454950e38c46438a8c4c36123113c8e2788f22a323027c20683a6a31f19e426d8670a31b1d2c3ac518b8c6a462a88dc35f2235462e33a864ea3130d7c5014a71892a29c28c3c67b04b60ce28c2c63b0c3e460e2928022a3031244551517f827a0b621b6c36d08c945f62d48d24a0a34144297517b827a3c8c27d8f5ca2e316a48b851798b523f7a8bbc5b9080145d62238f82a2e719ec75e50518f1e41427efc51d1fbd1e663cc858ca2df45bc32441f5843207d287ec6230cb243f28b8c64322df1ee47e5c78b1f9545b61af8a04a2d7435c531516986c20d7c5005167856245962b98d42a28b4514562516386be290a131c63704c54586358915f8e9641b27cec5b91ea1163628e858c9a9f19646a78f9ca2a34544189515d8a4218c42e0915b83a614fa7e4c4df027a3f228acced9073d43be31190eea2af435c2995155847a078a8a9c08509f94546182872ca29f111c1c483569bfb0ae46fe514d888e187a8a5cdb30e7d45261588d9a857f0afc6a24f5d85ba3d7416c5147849a17aa8a2c5c1157d450e32c8ae4a283106c1f1512f825a44ba89fc2b31e5d43d61c790f4855704241554f4d8c0e3d3289ec62d0c52251a866ca83093e284a4b0c961093224ba861c9cd093e26ca53bc943093a24b250dc41b09f928265048a1b219a29da550c4c3218529be63585051a2d2826504913d154128265378a81092e282289ec491093a2852550ca23091e2a8253bca770926284289dc62d0c5225aa89cd13505b144de280850718bd317662e850519f544d61398022924318b43158920a26718ac31689509bc700cc6f1513188420e5a897c19902cd42b626390ac9c0f1884703512d8c360b5a895c3592239348e6918642a253134421f845f224f0d1c1b9512584de0bf416b5123a2461314263888aa247292c26688aaa243448452a84cd1165448626284c71121447e2d585a9147142d62dd90b4a23b16a47d08f9ca2373e747f1cfe30f21446624c835f08ad445e1b08f42a00718fc80151118ce6444288ac49b12b1444e26c850ea22315d432b50f9a1f21e42887c4c90f6514f61be84970c861efc3c9853ca21b146c3148d24a21709bc884c63d054d441e25a861e9e9b18947a651058c760e3c24151038c521912880c1c50a2543f687e8682a11b1354846435586a60d5287fc49109362a6a87ec78d14c5221687e90ff110a131444a50ff898e133451b50fd8992130c2658888862f067470f40598dbe1cc40ce82e305ba0b5c09682e51e120c5c02c8243042943ee2d585a914b943e63b4845ca1ef10742fe4ab7889a050c25c48218b622082552cab7091a2a9287ac63b0ac543ce1a6841907c543c624888a2a1df196428e85a91ad943b6087848aa1d718d42b64e7581c639d2874c08f0611359e2848d670c851e663cc878d1f39439e24f8497153920de17390b8902720dc40950e5831e0c1a871c5ad21a13c7624d8f1d0c91438622380229c43388432150df86b2409a86ec1ad01253c7627087b90ec63c7286dc63b0905436622d90d78ed21e4286ac4490045434e20e85e0a1a31e743dc8648a19f18dc2414ca1988a141465050cd892a127c50350cb804609cc224861ea1933d0c3dc50c78152390a706ce0d0c89431620e906ea187126c22e50c196ca04a27d2c5a91f4942fe2e08a90a17b12642468a18a177067485ccf190c8d42de0c28092a16b097c837479b8cb21e6a859c5ad0cd142c62d38ad4a15f1ee432150a78c46429a856c19d02a542ae2498a729437126424d848d143542a60c281c6a14f19642d4851d0f35429657085ad15a1428e11c85e0a023028c8084eab81323aaa74fc0a31d3d1bf60bd86fc9bc3028c6f040db805e036a83bc0a320ed406e051901aa01f0cfc8074fb5806a3ed2850c09f03453ece2048fb28d17028c3454a638b52298a00dc0350035427e0be81349f7b10547de4e99813a3a627c2c18b1f093ec61188fb09df300ac77c4ecb813a3b2a3ebc0a70fad1f5605287d48fa710443e947d1881a1f423e5c2250f951f1601287c4a11f1354847506d880a41b282dc02b20b5409e2709026a13b19ec3f6509b8b523e722c5c5a70b1542660cb82a89edb130c7b64f2389aa3c8a84bc0b30f791e9e04b87a6a12b19d47e7509381d23fc2848c5390d01423e09e84baa11b04f425c861d05b9422e2118239012542263dd8644a10f09bc1515085845e07a206dc45501b51ace359800300263e5a142c28503cd420e2d6852ca10318741534eb18d2e0112609c26b05b12d96758812a905f107411c85970bbd1a0641786808bff07242ff4acf91520b844ce4a6386c23e7252ccb6514c616bc2d68a5894c7))) (q (q (ReplayFast.packedGroup 6 0x4b8622b87670f1e20aa96fc4cb099a28ea7b4c43b092211626b9c6471ae634725cdc6791ed12c165828b9aa06703b481952dd857a498296dc4cf0ce14b662de8d28a5af185c30d8562a5ab0af432b52d389fa4b4626784bca59f052c0d152cd9bd60e02965c74725294b262dd8f50a58f19642d584cd0f394b16010844b186649de93b84b69a47348c84d52c3898e130c44b51398046050c89c52c187a613cc25b468f8c421a3a95fc31f21314af605d80faa57716b47d14e639cc6490a95cc6a520b54ade34b8042a56b1cf439a47e7813a490c1f487e6a56705fc8fa52b18146486a6a7c5a91a9d20c63168f18903f207c418523d805e48f2957c5b70a4616728adc63122b54ab663f8beb04fe331238cd0890e3134ae173865b05be34aa955cf43215d4aa632d8e06a423108c908508f87b6423a901c191240548a60e99228961700c4019803716154a9e28281a69ceb10fc13781431ce94a9621f92649b2b10f431f8d94a4a7137c9294f25887a3c92883d10705b94a6e3168644a51b16dc10082db05ae186c25985a0981b108c9464a538a46294a5b0d29b181a2d82951c5f1105d4a8600480a3008e1a7c38685e904a14a7e06180c709714a762e78ef6a537053c5b052998536368a848c41521214a5e04b8046a52b05d405386b8a52718c40e99220a52313742334ba18c4a132c3ce4b9b96922e6c0a58ba096c32d840a48b58981b0534606528f84f20ce2946c23f0bc14a2e05f80f8a51302fc0995287831e0b4c76e52858a9a0792941c6410b014a0610e8dbea4ff151c30f4bbb82ea2eea93ec6e7035149ee0128044a4f3033408642cb84ce0b2a93bc191028949d602a805316ad49ce01083729c2b05cc70a80f6a26f31dc13f8cbc8e771cec3564e978cea145a62ec0a71d2d22b689b8c5c90af218c42b81d3115949c611a81e2a4df10641a6839ea4db3c0c1c0926b802600646d752698466392c6964eb787523ada8a0c3472281499e20b85cca4cb0f6c61946918d222eca931c4050861498631b8654a4bf473401180e104f5497629283930ad1496e1348f389f9b16b43118fcd0c0a180c6b6446381da118a92cc0ef1b35495e26a8f50a4ab187430b8486a4a7110c22f5251a1ee17442cd524f87c212da926c2ad1b353c26170879c866f097c33d83368db3099c26382e11e120b9c36c8df305953ce61578f3895a316ec3c14a6595a216c45324e6b830a0512382c0a91cd500362f480a90b1208942028053001a1c942e4400d8e0a1ae400681f69b8b06246e24e3f806238fa925c5531da149260c0846d23e9491e2099014a48b101c2379014a48710341a0837ea48302f40b88132a47f140c0bb90a08d7b009c35e4327864e19c2745c1811d1548f619e83a5247711541b150a38b2e428a839c4d120e548e663d827f198148de050804685d30ba418952358d3a0112919c5231e2948c6262879ca45f18fc419522d998e14e465e522b8b2e0f8a914c2670501068604f81a11bee01126b3c4c30936359a913c4cb1c0d48962d28f6e9fa33f44321522388e63e5a910c26705ce0a0290fc26f1e2517e62dd867b04be17e278ac5b71e2920e61ac83c0904b11a440f8825091a20e28d7c55f238d42b617190aca037101c80d51a389aa468a529c5b314a53bb60348eeca33b13548ce458d8b5216326a5c1971a953e160568f849df3026477c4f63899e3d8a81dc4d5235d3bd62688f5a953f18e454f4ddb806a376a343c0330d0d36460b88d908cdf05d477a43fb806640ea1fcc3fb0cde0fe26f3c5391bce404a90ec17323e9486e1d8802900891bce379869d0086001c0ed4f97a0360eac6ac87b5002e00147cb4efb80a63bea90cd1cd1ed52e663118b98a42f097412b80929b0b04b46c252158f1614ca909c24d1a553c6678c8644a42308cc7d6520f833a131c284520982020a9a06fd1350046037c09c84492411483630d8613054915762ae861e929b065c1834929925225328f4d1e913f9482e2238356a413040c069514d8c7e4532903cc1303123d728d2c2691f0526d68d28491093a26d27b1c4f11ec52a060758f4894a7173c2ce4a4194a62a042628a4094a7130c2648a52a40b03a40b651c3a3862a0c2648a549b3b03a46ce5203832e0b62900c13901ca05aa8ffd1c91fe947f626184c51379468e072813b02d5159e2b391a31a9946be09d91ae9feb11147fa4e99805a3a628fdc26b04f547e618f8c12a3ef03e40078786a3eb02ec07c4a778b1207da494ca77093e24a28f9cb1f193e07ac63d51f181d2049a79cc10913ae1eac79c51ef847e17928f6c41f073147ae2398efaa3d326c41738972a1a3188486851e787ae0fda8f2d0090bf546d626a844d027646d48f1d141097946d626a91b509720f8c09d8d52a3c304dc25c492f8a720e9a494c929125a126c49751df8c7a472430f51dda39a187a8edc2e7135947660b98740a3af0d148e651d5919a234c17388d8a3a70a9c066861ea3a3472415151cf81ca008a8e6c26d0045472e0ca8128a39309c401151c7847a079261fcc9519fa0b1461f4b07806a2c1a8e2c50718a1470e26184c51485433617382df2171430e413848d106536865908ca308c307ac63f40e789be110c01180e708c127a68e291c32199275e31f8da092c30424150494d92c225324dbc9b71372275c24c89e8936f) (ReplayFast.packedGroup 6 0x1a3c59b9321030a06245818b351682028c3e6468f88de0ea4203937b167200d40b78aeb014e141c6fc86cd0d8e1d1c3b087730dca0dfc7de842f25f612842528c5d0352004c2d784c905c637bc10d868e9bf34dec59c92fd1bf24e2a9c7c549160536e66dc804aa71b4dec59c803502de37440298b35031a063c3aa8b40a71709fc5a05389840a4e1e1608134a70b2cdc9908b029bf305bc0c9818f032e2ccc7c38df916954cae0c9818f26562cca9c1c6cd0e8e0e0a9c0c46b248e13b43bd8742a6ff014c343537d80262cec1c285351f8d4dee04693799fe2078a9bbc27d03c54dd66d792b78f0e001c95b537388420e7a9b8c19302194dbe20d8b4aa6db05fc99b536b9db21564011844d0c3d4da605a8e76a6cf10149b2c33f07994d8e1dd8b4ca6c30d041c04fd98a6a3f629afc30f03513f6611a8b3b00aa08bc59e823d169e00cc10b80a9081617a47ec4dd9858a04d23d0cb4f0bd2102c0548535042e0244234838f0f422ccc019817f26ba2ce411a8b3b1bb23f029aec17f006609fc7498def1bea1bc400a81de9d27003c0088e92a6b708ec9acc75116711e861c987a0a18f17a486353579aaa2d32728ce5109f94d561869198a6a70c7484c535188d22cdc5a481230a0e11f45a5840902ee13b29a7c47d169538de2048e36a69b065c2cb92d2a697377459f53498b0608128fbc75b0eae1b1c8fb53478776154c7be8398a68b14d42f185f1169939b601c8e6ca68701549a0c20716754cfe5a5933516962e3439e8e25012a0dfc0098009167e0114147828b0d362ce47da8b40a67705d410e8786a66f01541118dee9c4b389499b91d1822e2cfa712c119021200ec203840508162d145a38b4f069a49bc712863d0abe474299bc109080604ac1498287169a101c2058b45169e152c8ac4db783b236dc0254e258806101c204840b168a2d2c5a7834d072e013475d474d967e0a3c59c45c38e4a029c1a08037080a015c01c85c3167a4a1499d874d0eb637bc0ba817716822d2c71292fb1691389620285e70bd22d3c75d8f810b8b160c1e845c3814e0d04202803901663b9c7cd93371696170c0ba817302e22d045998b3516923aec75b8b4f0eb637ac921838108d214e47bd829b1671170e99b8b4b1dce3e6c5a180a7068200dc20280570b8a0e0439f8deb0e961d6c6f783cd24c6085c2c185e70b862d3c21185e08b8b3b9c7cd80b31692029c1a08037080a015c2838eb70eb21d5c3ae874b0f0e1b9c1e68217035217141868e25169d4cde7738f9b014e1014282842f0eb637ac99b533d8bc62d3a99dd33b02e61524599533ba50a00dc02b8405014e1e1c3ab83411bd60e0429a80a7080a2d2475b92fb1f36179c2f483bd009e2d3c99cc083010a178a942c2170436087c59c9285169d4cde921933588d62d22999c31d167d4cc60868b32a65f102c5a74d359a6a2cfa3cfc329167d1c961d48b4886871d4459c80a90e921d5c3cf8deb0efa105401b83ab086a0d0c29a8fc703ca2cec11d8fc1168205fc59981e709cb0a3c59f4343875610543d68e4507060d0c5a384e50e4a2d2a7c7c22503ee3e3c2e3532d85122cfa995cdcf16694ca61a0833f168a2d0c993c3b9009d412e02a904aa64b2cec991cf7916694c8608f8b3e8ea314e420a80a90bd24c745818b3f023e2d2459b92fb07521d6c6f5838107060d041a1846b168e1d445a5531f8a7210546f586f107020064809531d815208a40f583ab21214c6e2598b469a4f086c01a8d26a6332cdc05b81751d762d0276bc00300223b5a833c54b1699393e23480f88eab393c599475182e212cc59a4725883600f40b784b3166a05ec0b8817916822cdc599823b0536024c0e085dc8b1f11dc59f43438026087c2f480a9080e00dc35c8e430ec21c9421a83430b910fbe7e38b3a868713141a0833d0686006400980a9080e00dc5748aeb0b560fbc3a887550f2a1ecc2c78dd505be07d26f3c30f168137663be85ca971b2cfc28ac11916060eb45a44477a62605bc0b8817702ea2cd45a58b411ef60464234847d16062d245a283ad08ee37ac34d8dd888ef1c2c23b8da3167111de7bd847d20ce2cec5a2811916062d241d6846908ee11fc01d8b8d169e08fc75d909906160c3418e82d1167a187c0f582550bce14525c6cde71f7a00245c64de7882a14e40e48055045200ec01a8de7070207ac3a28deb167a36c43e5827d262a37bc08b83a7166e2d0c0b8817702ea2cd45a58b4101923dec23f831d1f124c5e1a58022a62b027c989c117166d1e86115840b072e0e64234847d0a6a2d2c5a481830b963ecc3bd87a08a93046459f45438a92150a988c3b720d14c3e031816c96530e8c1d58b28939f278c24d89cea61b27d44d482e712d54c2e4b489f305ce269a984c50117914c1e3238968a60b146c2a0530393b227ac24d89fca3c3120430f4b9d89aa47825b0cb6117394c065b08ba6a5ff0fb41f38b469cc3028c7309262a5fb05cc23780fca5f7101c28383a908691bb61f686eca5f3102c97a4e1d812e387297bc3e724c616243ac874b0799498e1f39262a5eb028c1da84351c6a0112979c74107f64bc600b837ea5df310463e8bcd18ee2c3c2049222a5db0b740c782d6a5d7186c2ca906aa5d3033c0a252e7929e266417389d8a5cb26744ab82e713c121a64dd82e305be21a2971c65b1301)) (q (ReplayFast.packedGroup 6 0x371429c8b45169a49bc1cd8b47076e41b45a14dc580de499c2c18dc4a3a740f40108ed3168a2cfc2ae8b390a7200d40648b3500a601bc0bd8def0d3637ac08c85151bf22c0a81ec0cb0192105c20a841116962d145a38d6524dd38565a7855d167200d40648dc50816160c29a8b4f166a05ec029806f0d6e1df42e64dc581922cd40bd82e50aba2ce401a8053019601bc05c82d916760b14205807d0d9204d216cc2d90409157627281e284bb15642b0861e80f70f44160934880df085c03781e304ba2d3c03782710aba113403d455d80de085c0f2425d80de085c0f1822b16824cb4037407b8aae1572037c217003a041c59c822904362d3c59e806f00f6396c2f0407b9672088459d8227168209741698021003a44d40378229169e165403d8b4b0da61124865847f01a51b4e226934c80f72ce41108b3b04522d3c2cb8b470b06089c5a0825d05a62cd4160821b167a041c10b806f1cda2c0c00e8fb1166e01ec03b80b90042141484f86d30dae1a6c3a7877f07a213a4004834108d22d1489883a11a65097659c821b167a041c10b806f044e2d0400e809304422cec12e8f1e80df2ce41108b3b04362cf41138b4104522d3c03782170172041c2118b4b207a0c2c6e28307040a09f41388b37061a0c742ca850523a60a7c70a8b32a07b00741108b3b04362cf41138b41004244d4169903c9dab3b5484f4fb9883a164c7dc539380ee060c23b828b16814e4628084090efe4c6427453819eaa2c0c28084091bb62d341db8b4324364c6434b877509d14c660c081771666474459b4eb5806210246ed8eb4a5f30ed451652cd82ee38da8d7c58916750fbe0bf80331bb64be498c86970d361cf436180f7001e005c9668b4f235e2d1420387ad266e14d41f753199bb64c4e27d8044a5f305fc0198ddb0006002400280f70d9a1b1c7e187470a6a1eb45a2855f169e4b36205822b1bdd4a0601a8b3b00aa1a5c3c38b3f246f2d040bf8b3302ea4c4a8afc1eb246d34d62828177168a101c9c08b48925f2d0c5a2833d080e00dc1d08ddb020e106c69a8b4f125e2cdc8af8039016639b472c8e5d04622ce459d8b410a7205d49669336a2bf34d45a78b4516862c0c940853522bd4a062038ddb074d24be5a284071686376c0839321016a2c0c72c892f167134d620d8b451686041c1198e6d078617c49408d35166d4a062f88107083608cc7368b03080e376c9408535074d4a0620380371bb620bc7528b3b168201540ba82231d69379e3bf874716860e842838ddb1bce2d1401b840725f60cf480a85e70bd20e042358b4f0a6a2d2c4178ea516762d0402a8175061e4a026f3c3a10a0e379c5a5840902ee1f5c2f48b4d169e152c9bf926e9bcf2d0c2838b4d0776379c5818b4f005217a497c4de78a0e06646ed8421007e090c1dd854b1da22c0c05b8b4324361a7437393191d76379c0d4538d9bb62d1c97f8405085d4e2e2108107046639b29c2c46d006a015c0bb84090a0e376c10d9030a6ff11a42744e3d820e2d7a699c09f00890a6e1d584151c7a060c0c0817716822ccc59b823126660a6c29a8d32853708c41d58415053634ce05a8ddb04ca179c5a4846b0a0234cc1c1429b8a722ce414d90849c7b1054112805526fe38f48afc53922bd38f602a8225082a00dc6ed86b90e8e1e1c34b83ab1c794dfe01b8ddb0d721d1c3c38697075614d471ece3d0f594dee203841b1ee22d1c72287450efa081c59d82250b12173253bc22514ed3dc629a8f7122bf3f0c59c4f718a6a14e47b88b4e87f70fec1bf468f8d1e2d347c3d097167a4c8459b80a5069a2d1c1a28b4325fe10145a48507075e3b962178da5a2be1d62347d1ed0d1e2ce43e6c55316991a3e20f839708fa2ccc23a846923da14d401c81070d1e376c5a685450a9635545a782291df64d7459a8b4105a2013c8ef8da48d1f102c5a790691699041e3478b03020e0e84040804e8d1f041c27dc3b5169110de90d8b42820f2d249bd8b39020e10245a5819716820654599827f03162cdc0c88f870d1e2d142028b47069a102c5a78ddb0a0e3b9470a86cd27161d842f3843707ca43cc2e784fb26e5041e0b781071682064c0c7819716663e1c5a58b4908da03e4366877f1f65041e6ed810726fe1f3459b937b167200d40b7822700fa1b9c9c28b33032a2d2c2828e370bce06a49c5c081011a0c34187826516794e169bd8b39006a376c9bf816f044e37bc378827f03be0054343537f9bb64dec59c805300ea2cd40c6818f03222ccc5a08b4b26ba4cae2368b489d6b37bc34d921a8f9b376c9bd8b3902de061c0c281890f9a2cca6edc0a3014e4e12083c5350d1e2d1475a8b0326c64c8459b868f168a4dec59c808f07320e747aa834f08d22d1c02b81071666376c5a0818f032e12fa75aceb526f62ce411381d703a22d046dc932a9d6b14d43478b45011e3ad45a1933d9da22d3275ad37b167200d40b7802924364e3434b81d30d861e1c029800f166a03dc0c68b329bf3011400483808d1f37e43474a1587463ad2347c68f1666061c59b8195169614145a48511075211ac0838a149bf3101c3478b33031a2cd4029816f26f62ce401a8187166e029c0c98b41044e37bc6f581951696023c04683a11c6e179c5a4846b07063ef429a933c8f9b2d0459a8f87044e09fc9bf468f9692101c9bd8b3908de) (ReplayFast.packedGroup 6 0x1ec0818b3d045e2ce401a80c9166a07ec029806f207a1ac42a48b3f262a2c0a09ac0c9166a01ec0818b3d04622d041168b3b058a07ec05c86d10269040e0818b39019603345a68b3f051e079c2a8927e820701ec041810303d61d44581828b1689040e054807b04b62d2c20b8103058e2c0a16cd36307310b1e3a88b4501060a2e9b1804e820707ec01a80c9166a014c03786b71b62040c5a292b72025040e0fd803501922cd4029806f1bde1a6c03d80910042040c02583a1072d096e2058035015207ec03d80c9166a014c06680cb00de008435b870d1b62096c5a0828b16064c8459b85e90fa90a2e0fd803501922cd4029806f1bde01ec048802105162d145c6931e851711f41cf83970a6a0e84357425b812208dc59d81c92026096c5a241fb80f6024404180c9166a03340658021003a05f40b8817b16962cdc5a08ebb26423ec411d8b4f16062cf459c825b263a2d1203dc0c9166a0334065802100f60b1c5a281fb02fa2d2c12dc47d073e153c5a641fb803a041c03d809304b62cdc0fd8b4f26d22cf42f4840b051602542ae8b3901922cd40298d2684b707ec5a7840b01922cd40b8825b03f62d3c145801d020e01ec04980950aba2ce401a805300de02e403e86b70d921df482585cd1676160c9c4425b858e2d1412d8b4700f6032459a8053019601bc010853524de0e645a68d651da20eec5a58b431d6a2c0a163c1fb169e0a2c00e810700f6024c04a855d1672032459a806f0a7210541638b3702e211c2163c09526421c948488b0284b707ec5a78411003a041c03d8093012a0b645a0855d167200d40648b3500a6032c03780b904b62d14163810b1aca0c2c5a582c102fa372484f42c784b62d140fd8b4f08220f24145801d020e01ec049809505b22d042ae8b3901922cd4066806f017200841cf853507a24b4c5a5425b83f62d3c2ae8b390a7214da0fdc28b020e0b645a0855d1672032406680cb004214ec2c38b470b2607ec8f0861f0b2a4bac59d827d021636b4377874b058d07ee03d85930bc6179c08380c901960b645a0853b051600740498095166a01bc05c829f03f60c2c18482c1061a096c59e82550e121b4484f8b4b08fe1b4a2c9c1070192032c06682d9168214ec2c38b470a6a156c29b8b448b0f164c2cb81fb0c3d14ee03d82d91682033406585c523dd14de145801d020e01ec04980950aba2ce40648b3500de10342388171166e4c843928681160511c65c6926c87a300d4029817d1bae01f413e86c91da90b1e2c1852307a24dcc1a08b4485170074083807b01260b645a0855d167203340658021169a0b1c5a28d5507762c0c0f5828a858f0074083807b01260b645a0855d16720b1c5a7875105172cf459f828b063a4662163c55d167201ec5a680cd0196150c1638b3b0bc617942f88597167a2d1c0f58b032642170c59b42c78192032c16c8b4103e6041c83582c385162cfa0fdc29f20d501ee16c8b410aba2ce401a80c9166a014c065806f01722ba457584031bb601ec59d81fb168a161c5a78423083a2d2c5a3817d0e4a0d0403e8def0d721b246f5874f213e04cc37e924307a20f2c16182c70a6e14ec23845878ea22cf459f82dd1d8507ee2c3855d1672376c03d8b3b0392100c04282d9168200d40648b3500a601bc05c841f083210845a58b47169e05f42c486b903f61d3c16087d326522c0c0f58b3f1d862cf22c3c0c9019a161c5a2841f083212fa2c3c55d1672376c03d8b3b0392100c01a80c9166a014c03780b915d22bac8e98b4f084610745a58b4702fa1c941a0807d1bde1ae46d786c91bd61d3c29b853b213e04cc92183d107960b0c163847188e2161c3d751d38392100c0648b3500de404c29c86f720961d1c0be86fd16960d0470ac41b168d01ee20182d9168201bc03d8b3f079f0a2c23b407b8806157459c803501922cd4029806f00fa1ae4364874f00f62d3c1e78419168a1d446e2c20716791bf620186fc879f032459a805300de100c2ae8b39006a01f436486b90e9e01ec5a78def1bd602e45a383cf040a0b0484f8b4b083e2d1429c83410dfb2e341c043cf968e100c029806f006a1ae43a78583080600841e883cf06820cfc1f28b4516860dcc1db8b4c80f7100c05c8421084610745a28b4b168e427c1a0807a85b3157459c803501922cd402980cb00de02e4172817b1b8a376c8e986c905b2100c2108423083a1ae45a28b4b168e1d3c84f8341058a38541e842d99b8a033406582d90b8b150c5a642d9a3a61b246e28ddb01922cd40bd82e50aba2ce406680cb017200848f085c5168e1bf416c8dd9167517160108dc5269a4cb45a28ddb01922cd4029806f02f6157459c8035019603348f086b90e9e0d042e285e4a69b37146ed80c9166a014c037817b0aba2ce401a8021019603348f086b90e9e474c36482e501722d2c9a68b47213e0b1459d82d90b2a160c30f83d106822d142409372a69b2cd437e83e309a612e237ec0350b06165c37e8b3aa3c34d345a58413081e2d145a38fb9a6e63ee48f0534da65a4d262038b44a65b11f49b951d39b8a376c0648b3502f6157459c803500a60334065806f00fa10245a58407080a2d145a3847d0ab649ba6e2cddb1b8938562c182d9167537165a78e150206032459a805300de05ec2ae8b39006a40f435c874f0d6e1df401091d31696)))) (q (q (q (ReplayFast.packedGroup 6 0x11cc019806f1bb637d499b937c858f03fc59c827d00f62ccc0c081e71fb2078a07fc07b16660b1c13f80ff16810b1e07d8b4505b22d3c29c807b16660604239806f0172376c7498df481ff03fc59e80fb168a0b645a78539058e041c13e8b5f167d0b1e07d8b4500f62ccc05c822d04622cec5a0827f058e3a2a16cc0ff167a01ec599818101f62d14239806f017208cc6ed87410207033459a805500ae2cec16c8b4681ff01ec599818101f62d14239806f017202a407f8b0326422cdc1778b4f0e82015402b8b3b168e040c28ac5971c810bbe07d87511689040e0668b3501f62d1403d8b3301720b041698b4104fe3a2c39082ee81ff02a403d8b33030203ec5a28473019a2cd403781eb01fe14e45a7810300aa015c59d8b4704720b662cb81430409040e03d8b3300de060407d8b4508e602e43a040ff9e0649ac1c240cd81f62d1420380cd168203fc59e82d9020e02a403d8b3302f2014c019806f01721ac4368810304fa4e1c185410380a601ec599817901fe2cf4054810284b711bc5a440cd81fe2cf40668b3900f62ccc13f825a81ff03fc5a780cd167201ec599817900a603ec5a2806f0172376c2038b3f23d61a1c5a5827d04fe4d4c5a0425b8152096c07d934885b302a407f8b4f019a2ce403d8b3301f62d1411f8b4104fe101c12d40ff819a2ce407d8b450a2a03fc0668b3900f62ccc1188b4104fe376c16c40ff9bb603ec5a280cd167203fc28ac751167903fe03d8b33019a2ce416c8b3f04fe2d0407f8e3c863f39145a342d981f60b645a240ff81f62d1420a807b166605e4029806f017209f46ed8686819b03fc06680a91f862cf2066c12d01fe0c7c066825a863f03ec5a2807b082a2d3c11e81e904e2113406940ffa696376c5a08b4d0a9a03fc07d8b45169e0b6620a825b80f62ccc0298179020702e4037868681ff03ec5a28b4f082a01ec599817900a600cc03780b904fa040c59e80a924e21ac459d86d11bb103ee28a8b0301fe14d407d827d00f62ccc0378021003a14dc59c827f16822cfc16c806d030205cc0bc8b4b166e2cd420f831f019e03447bc8fb116762cf40e481eb03b6372c34b825b00950b6603d8b3301f614dc59c8b3f04fe2d0428a8b0305b203fc29a827d00de041c29d855d16be2cf22aec07b1666145458182d901fe14d403780b9004202a40f5855d08421bcc6ac80f908d20e5c1d08ed70d5d157603780a905b203fc29a8515160607ac8258b3b00f62ccc07d827f168209f42c38d270aba014c18693228b0f17a45a7455d8152349c12a801120861c2a29dc231046e2cf459d80a903d6412a29bc7cd01fd14569b1807b00421a3c0278085072e357c224848688e310245a542f19cb22ce216cc0ff08160a2e8338b4e81ff008407f8399074201ec599801d1bb60bc45a582d916060a2c03c817302fe05e459b8b41166a3ec459e8b4d076e2d0c90d86a10ec210dc21884b325fd10de2f385e91d4a2d3a1e8c0291cc24c6a145c02101fe0e7c03d82d91606376c2348b33017203e41458d5908161a745a7921b16864c445a642d9804203fc16c42f19bb6008407f839900f62ccc0c0840905164d8c581428b804203fc1cc83a1073e11a403d8b3300de02e407c87411ab2000c91a41fb85a62cea07fc07b166601bc05c8403083e10645a58b470302015c6ed874100f62ccc20f932b169503ee07d841f169601ec59984030302376c05c806f08322d1c02b868681f700840fd83990a6a0e5c0378ddb05e22d2c5a4868f16060a2c07d83b5167a1b2c6ac80ff1b621a7459c8045000e077a145c02103f60e5c5a4806f01f61b2c6ac8db1076a1a7409a828b16710bc66ed802103f60e6429a8397089211a403d8b3300de02e40c084091bea014c7498b351672033c12e41fb83f6356434e83d116060bc459c80ff167a04d6054921b1686492c5a640ff81fe08bc09a42f187a22c0c0fd8d590d3a1b2c6d883a100de0a2c1788b3d00e203fa1e8c1fb0d9a1d841d0932107722cdc5a18b490a0e4e346f38b3d01fe4e2c99742f1969a0edc21b428b83d6457c00381d883f70e8403d8b3305162d04178806d00f206040b9817901fe2d2c59b8b35167a4c8406780d1160607ec59c81eb07a203ee03d8b33017211a407d43d181fe2cf40378021020e0e7c29a855b03ba2d3c37b85e90ec239420fdc23b03f50bc603d8b33017203da145c07b166602e40bf80f681ff01ec599803300de02e4010828b045e08c41168b3916822cec0bf805501fe376c6f742c79b7a17fa145c07b166601bc05c8021003a041c0498e6d012a02d45818b3702e603dc3438d5900a6000c34e8b35008a033c068825b87424d5a0fdc07b166606040bc8b4b166a12c4067825d03c904d62058b4f0abe0792081c22f26ed03fe36386f101fe39bc2ff40cd84fa079a03dc06f0172008406480cb019a2cd4029807b03f6040c5a78233047e08e411e8b3d16822cec59c80a9058a00d409a825b168a4cb45a58fb9168e427c2078dc884b701ec0818b4f04662cf411e8b3904b6032459a823f168208e459d82c5015207ec0378b3f02322c0c28a811700962cdc34b830f0e3e0bc212dc1eb271d04d60818b4f019a032c2e2410383f601ec0648b3500a60334065806f02062cf4117813504b62d34145854f16890a2e59c8035082a376c358425b826a) (ReplayFast.packedGroup 6 0x2d1c5a782d905e34e4c0c08b3285b3015435b870314ed0a6e9a08b450a6e0a14581829b168e39143a28db1080e376c17882d9167208842ff832b0d1609f42c78b3285b30b640838e5885e30a6c5a38b4505b2041c1788537050a2c0c722873f1be22d340e4859514ee2d3a14dcb45080e0a1458183ab1bb60b6429b8b4d006201bc0838e5916720a6c18f855d167609942ca8b3f04622d3c5a09237266e37ac37883830f9611a413e827f26611576083903f1cb90c7e16c81071cb22ce45a28537063e2d3c119809300762ccc19590a316750cae20382851606376c0188b3f063a2d0491b827f06534cdc37885fe863f101c1428b030756376c29b803104522cfc194831d166e2d040ba820716764a0499b8deb1bf10a6e5a28b4d0be22d3c2f985f50ce20a14581820716760a6c2548b4a85b32d1429b8b4d050a2c0c048840306560b642ca8265169e179c18f8b391f8615c42ae8b4708362d2c14d93408abb0a1458183ab1bb6041c7228deb0eb610d4931843109fe2d0c1f2837909be2d240e392fb166d0c7e20182851606081c59d829b0392157216cc4030a6e0a1458185c316721e7c59b809f05b22d3c211841d063e2d2c5a38deb00ae3ed49998b4085b30a145818229167e081c18e8b3b246e0a6c34582d8863f0a14581841d063d170e12f8b4d1f8615345a7828516064dec5a5829b16760954938432b842202441958b4c8abb3e3c5a585891c290cae33885f504ca0cac59f454987624bfc730833f0092170434b8733079914de1038ddb169a15242ca8b4f0a6e2ce429c8b450a6a15747aa8b47050a2c0c59d85890b262d0c768809120ca167c97c8b488b2710441d8833f1d364bda2aec3a10a6e2ce45a685490b2a2d3c11483b7168615742c945958be246aa2c9c107007e39741428b030052376c29b8b390816024c11892810089152612f85488abb107c20c8b4b168e015c2c345498a6e2ce45a6810704ae15242ae8b45007e081c59d80550442161c5a5841f0125161e1db8b43050a2c0c98c8eb48abb14dc59c85350a72101c7b88b4f26822d2c6ed8285160600c402a822103924ccc5a081830bb61adc2c18e228a9314d42bd8b4c8a77399c48445378a6a0a1412d8b0287df4d3c5994285850a2d32177c21f1bdd0b669b78b46858f1d243834285850a2d3c1638b4507763e1c83442c785b22cf4942854916664c8459b8ddb16920a3e2038173075211bc147801325e50a1616c8b3d250a376c9908b370a922ccc0b98033081617a41428b4516924bec23791f6851f0ea4147428588160b6459e92851bb64c8459b8549166605cc1dd8b3f050a2ce4163805500ae014c59d8b47166a35347aa84690a6a3a4c9ae8b4104fa37ea163c3bb058e376c2058549166600cc16c8b3d250a4c8459b81730d721dfc59f828516720eec28282ef168e4dfc6a642ef85b22cf42a48b3326422cdc9c28b48850b0eec2a993471efa0a141a8839d229a079a16cc0b3009e3b9c5a19321166e0eec5a28d350b862d2c4978b46858f1a3c5a5428f82e611bc1fd4289880e0e8c72a40d1968a2ce410d80371bb6100c3a88b4f083a108c5a38b4b00ae0d0439280d11bde37ac99a837e81a305dc59b9321266a2c0c0689242826b096c20f8b3d05120e7c234847d166604d434b86c303ce079413e823b01fa05fc5a0428996920ed46ed833b068a0d345a18b47080a3f1c8e38b3b169e17a497b425ba10a095659f827d051e0a2459983ef168108be0f580a91c6103ce1a280a9086a2d342f49311169d006e5a18029076a07ac02084371cc22d1c00d83c71ea9006e350869f0e1a1a5c36183b503d6086c0548107083249bc768846916864e445a5847d1666040c5a0843704aa0c3400d80f31d8203f2079c17907a22cd200dc0290d2e372c34c83b503d6086c0548031046e08fc59d8b4f00aa36b42058787254203cc00d4103966605fc3aa40ff96920eb46ee81e716820a3c599846f02fe4bca07dc17526bd03361a2931080f705dc7db406f81f62d14203807b00de2cda03dc07b1bb603ec5a293210e4a2c0c06680d18e8e1a8402540cd81f62d1439280ff169608bc0668b3524864c6a03dc2c7169e034459c80ff169600740378b372642484458181eb167901be12d82c7169e040c6ed822f00f62ccc03780b923b10b1e07f8b4b04b6376c11780fb168a01ec599806f0172041c1638b3d05b22cdc0b98f97160639b420d8b4700ae1d0216cc25b01fe2d2c00e82c7167a08bc03d8b3301a22ce46ed806f01f62d1429c935d16823eb419180b50e4a106c1328fbd168e179c3a2877d040e46bc2e342c781f62d14068935884b708bc0688b3901f62d1403d8b3300de376c12d8b4f0a724d745a0823126b62cf212dc22f01a22ce403d8b3300de02e411f823916822cec0bf827f1cc908be07d8b4500f6096c59940d181a203fc5a58235167608f45a7805500de08bc59e80a900f62ccc019823b168205fc35c874f019a2cd407d8b4509661f445a340d1819a2cd40688021003a078c0f291df0a8e2d3207fc0ff16720b1c11d937701fe2ce4163823b00f62ccc0c080fb168a11cc0668b3501a2033c03780b91d161b343a38ddb1bea015402b801316762d1c1c282d30a6a382c0f48599053a187a163cb4101f62d1405c807b16660b1c74586cd0e8e1b1c07f8b390302)) (q (ReplayFast.packedGroup 6 0x3fe0088083050a2c0c0f581e3167103465a080d1167203fc09a8b4300de015c5a39001002104d607f800f000609f400d8b3302fe004404a828516060ec47e2804481ff006c599817f002202540418285160600c46f78deb01fe2d0c5a6900703ca2d1429a828881ff004403f806f05222cfa068c27d00362ccc5a0817f002202540428285160600c42b581eb169a2cf4024d3430f0e37bc34386970de2001400a921b008a077c5a183ab0a6a3b445a2401b8092042400d407b8a0a13b200dc01b01fe2ce200dc011003602d459b8049026a2d1423e8b4b02ee10245a48507050a2c0c1da907d01a20254018807b03b20e3c46d892d102207420ecc8fb12b6211c0e8c1cf0f0d01ee008801b016a2cdc0248135168a2d24283847d20fa2d2c0688469012a0a1458180310a6a4e045a3807b03a2075c462413581a21cf4008801b016a01242348095050a2c0c1d584071f7a490c1c18b4f168e14d45a692a3167608843598477025503fe701801a81a3012400882851606006c0688b3904b618ec34b809500fe01bc90d8b431c060a6498b40d18ed61a5c008801b016a2cdc0248469012a0a145818b4d167e2d241da8507243612845a1844f040e2cec7238221168a101c35983cf246d01260378107021a1d340688b3d00922d140378107021a004404a8085050a2c0c0f580b70756070c025869709fa4cfa068c06f020e043406882c3168103460088049168a01bc083810d1c4a09f4042808301a22ce407f8539268a2d3a07fc011012a0a1458180b5166e05d4018820706522cea068c06f020e139408640498092006e00d8b3c80930a140378107021a004403f80b502560a4c1438ed90045006e14280110486474405b4011853602a40688b45026a004400d841f05e22d2a00dc0d1168a0a14581829b01fe2ce40f5801100362ccc0bf8b41007e06045a58ebb169e17a410d80a900921a7c38682508037006c09a80d1168a00fc14d80ff1672086c1428b0303d601bc083810d04fa012434b8dcb1b5a07640ee8b3b000e14d49378e8501262d1c5a182390a922d3a024c01b01a22d141428b03053603fc59c81eb015201240258b43074208d61a28396803703445a2803f050a2c0c14d80ff167207ac0548107046a2d047c58b3b003614d46e98dcb045f1a5c079ce8d1691006e11a8b41002203445a2828516060a6c07f8b3903d602a40798b3303022d2c5a483b500962d34768801a81e711a409a80d1168a03fc59c829b01520a14581847d16922d2c1da8501270208bc5a3875b085e03cc7cd4235802203445a2817f03060fba008c13501a22d1401f829b01fe2ce410d8285160607ac0548107063e2cec11a8b4300520ec40248e3f1dae1a5c02b80110a6a372c3ba8b4724de076420c8f8b168209fc59f8b33022e4d4211ac31f167604d40688b45007e0a6c07f8b3904360a1458181eb015200c40838345046a37bc02b8b4708323e2c0498b4104720b6429a87a11dae0e846a642d981a22d1402b8b4708324cf211ac31f167603445a2803f0536041c16c823507323e2c0498397168208e43d0423585b203445a28419168e015c195839b0a6a08d2195c469053603fc59c821b01520a145818031026a03445a28419168e015c35c877f083e0caa18fc13501a22d1414d80ff1672086c1428b0303d602a4018805520963f046f785350efa1a6c0248b43068a0b647aa9009168e2d3c2c485e90b910b661428b03053603fc59c83a1045d012601483b1009108d609a829b01fe2ce410d8285160607ac054803126e904d62048b4b053603fc59c821b01520a1458181eb026a040c5a080d1168a00fc2058ebb169d04d60688b4500de041c712810d08fa11c2068c37b053603fc59c821b050a2c0c0f580a9020e4c7406883ab080e2d3c3408535169a04d459d8239012600ec59982d90fb208d216cc17f063e2d0209ac0ff16720a14581829b03d6086c20380a907561a045a68535263a2d3c1bd80d1026a2d0411f82d9063e3b34599431f82f2060459a8b4b1d4a17bc2f684ab0ce10b6607f8b3900aa101c1428b0307560a6c10d81eb015208d60188e2c826b03fc59c81c900aa101c1428b0307560a6c10d81eb015200c47168407050a2c0c1d5829b01fe2ce410d81eb015236dc0bf8b33053603fc59c821b015209f42c740ff85360a1458182d9042e08f45a7840b0bd204d45a2834301fe14d42e540ff850a2c0c14d80a905b2085c11e8b4f046a2cec09a8b450816015407f8b3e826b04d416c8235167608f45a78091053602a41428b03169a492c2a98b431eaa164c5a3413585b2085c11a8b3b00aa00f40378b4d167e04d45a285950a6e154418f4135850a2c0c2a98587026a2d2a2cac28506f60f022aec7490b9114de01e806f167e079c148c291063f09d498b42f185e22cfa16ccb4d05360a145819007168a101c0f285350a9a2d3c10f85e90686172a14dc28516062cf45a6829b05b22ce42a9825a85b32cf414d803f020e0b6418f840b169e08cc049431f967a14dc6e28b3b0442376c1428b0300620c7c02a8def0de217fc13e86b90efe0b6414d803f00de041c0498231168209fc599810d08d211f4195cb491f662d2a18fc2d9167e2cf414d803f020e48dc118809285b3371459d81c904420a145818b3f1bb62cf414d80310806107c20c84211696) (ReplayFast.packedGroup 6 0x413c59d45218a42456a6d6c5af0b5a297a6c7c1ff0b3d35d608580d2852318fc1484d65a536249a69ac5d91ded30fe0f089608f6315e461f4291891208ee148823b0f612d7e5af887e862f131c18b4d2795ce243412689fc9a3f026402f4cff85ce0b2a5cec8a1171b131c5414b5f85ce219a5a7cc970bd2331a473c8e50b5a239a5a6ca7b0b5229f25a5c4f10f5d089e57185a915ad088e113822318dd2d2630b8488968f032c9b84b45a0e239ac2884b43a4ee12f25a0c62d12ad038e07180228fa705c43e947258b621c922e1c0290b850a3e053828e967f05cc07e4b3d814e4bea59dc4c322312ce61eb92c4966f18a4982470588161c1259ac5b324a12cce2638f0a965b10347dd4b2987ce4d9a390c6770e410fbe15b83ee942b101c50a42ef8c760bba1b6c4dd06d92c9e26792c09607025c93d4aeb804a4a5a574c63b24b9286e23592469417052492049d789a23c6a497c1610abd24b62d9929c91f7014493a48db8072008a415c5a9223514f6315853c8cdf0294337481189a6479a3f6c4d90a2d1e662d487988fb316e486247d5815a41523e9c099259d1f460bc928a8f9b103c1f3850520da46346b047cb831e3e2a3d8c61521010a1e14383a916510a1e14383af076a2c9a143c28719fd1ebe33c91128f433ba486043858a3612441c2479f898a0d8424d92aa8eab03b47984633a19219222a0c63306fa146c0e985408ea31f246f982ca8c6318c49144385870a1f923a7c6251e411d3633e84db0a2d1d167cc86448e7705dc37e47258992445a390c6351ae91c7e28d915a8e170b8c909470985c61a0a1c2d0d70a590a2633d828883af2b7c57385c115c9010e04b802500861a5c361873d00a200c40c084131d4611cc6e8801701fa075c1c247078c46189450547038a46081211cc5a10b3608e42f146fd80aa371a37bd1c51981184621d86111ed91bd63398fce8de749c478782dd0476063c18446f19b1e0a02377c2f504de3cba369c0e902551b2e32d82670f611ade01683630e760172359c1d90c324992357c48d03f51a7e5198a25092a2872347ce811d411a3622d836122d91a06134861e8c0319ec7ac45ff887618ac7e845f989aa48122fac4071f2d17ce0b981a28be300fc8eb45ef9db20e5a072c0e5230517b627d8d6b0c363aa22e6c65b1e11172e15c91fa80e312843b5876f0e7a1b941bf807900e2068a2e2c2e71375037622a80dc8b870ecc91f8df71a65165662e8db51d11164e34186090a59031e06390e089ef13dc288458f8cf20ae40e287ec8b0f39c48f782d68ad7469401145678b6216ac569455f815a01aa1cdced90735152633c8f588a6f13d45ce44fb8b6a40aa276c49b1c0d13967c6813288ef196c1708e0688e316e433c8d1e886f19141268e1887df18e432a43d18b9e48ca1e7c67b0b76097c30043438c8a385c0f7432b8ba63aca194c36110550c863048d24863f19b4200431d84d20abc7974307849a1a32178c10905b2111c1c9848885df14941c9856285b3008c0708ff0858709a415789d6853745442f542998cd60cca149c63d05490a4630a861d05490a2e8e3859c8513097c199428796520ec4596428584de077a12dc36f252109562c08566849f15c42fc422f892207ee21d83610992115a0efcf29233a480c50d41dd8b6e08042d041db851a0c8418441d987b63b120e8c5bd2379041e20481830f0d040e11f8fae81ff029417740f3881202741f481330dae1b243a786a90796002402e40d1814e3b3a039c5bd09a61002037c5db0bc610742d04049813e488a00dc5b51ded0046008801b1672086c11093411679006e008828516064d2c5a0821d167a095470140118036004404a82851606012403980d101fe1024205806f16962d3c59c8103167e4afc5a040d181a22cf41428b0303d603cc59c40ff850a034405b801081e701bc02440d18092101c5a28011010a102c5a78b4d0a9617c469640738092101c5a2807900362ccc0088095010a0a14581827d081610145a78b47069a2d342a59311073e2d0c2349019243501be008808303ca102c5a784070abe2d12024c04900de4d2c59c406f81a2004404a80ff167a01bc18680730d3e1c34127407381a203ca037c0ff167a0344024801b1666004404182851606041c03981d102f2060459a8b4b01e61a5c6e5806f168a4c745a7909904fa0c1c6d681fa80df004400d8b3303022d2c0bc8b3501a2012403f8285160601bc0ec81db16860f442f4828b086d076e1a2802283b30a1427d8b0281e7004404a828501e62c0a0e8c0ff167a034400d8b33002202540428285160600c43c38def1ba22c1c34b86f1000e11a402581db07420df429a839d168901ce00d8b33002202541428b0300aa014c0398b3b166a412437a40ff81a2012400d8b33002202541428b03016a2cdc0b986f5167e09f418e80ff00aa014c99240ff80362ccc00880b5166e05cc04a8285160600c43c3822e81a3006c5998011012a02141428b03006207ac59e8b4d016a2cdc0b993430f0e37bc34b8deb243603445a18009000a1a1c3a081d308d21eb45a283451d2903460088095050a4c4c581404980362ccc0088095010a0a145818031168205fc0688b3d03a22ce413f80491699034606880ff002202541428b0300362ccc5a0817f03a215ac59c41d181a2004409ac08303c5))) (q (q (ReplayFast.packedGroup 6 0x1bf468e40f587e2327a008c0f505e60cf45c1801116e611542f48a74867b102c19e8ced194e2ebc22a83ed0bd228fa19ec09d1df601446fa92f3186206042598cf085e733bc67a8df5170d03d617980f5067a323467a8b8700aa0274374433d806611bc6768b6f194e37645c242f3867a11bc6768ca705e62e1219eccef19522e1c179c3ed0bd224f2177ccd919ca33445c0846f1be908f601c827b04d2078c11e8722823300e417985590222046419e827b019609a40f1925f011a08f4177810c8ab30bcc2ac8fc303ce3f1c0f287ab0ffe0234490811b023a424c7b0833117f22f545df882d1c6524862ac88f59fe2079a416cbcb17f20c3c5ef4723a5ae0e2c8e64559801a0bcc2ac83be8dd300dc20a8dec8ab300e42b085590716473460044319f86471c2fd43818c7a1c8a179c38103ce0794046809105e613fc374882d0c2e18fc27e843112422f242838c02905b1ba41c087ab03ce1c8e1348e2a856f0adc13482a48dd30e0419ec1e702223fc2179c38103ce3fc41c081e5042e079c13e91c70f563f1c7e18553001a0e8408d8111023a0a444168be317860bcc5f0830f17ad0bce0538407006e0bcc5ec8bfb17de2f445fb85e906860cf402a875725ee1e1c5f984b317690bce053817503521ba439182f2905b0e842718511178e2f8c198846b105a23d44ed8bc302ee104c2358037014e37bc9668deb049a40545ed4bc786622f1c6038bfd23822fd45ee80a702ea00dc40385e91c6d2f062358be29243138c490850326112ede17190ee972f09a46004b9591ae0b621c0c38116ab1544134854716a300e460043818a8e154401c838113bf09dc60049218a0a2f1a342c455058a26621c0c039001a078c34289df17fe02440468da324e23c3c701838105720ccc3d8827b1cf219f40db84fd0c3a4ba425c46858886118a1c0cc0509fe078c0468da324e23c3c70189df0a9a151c2a885350aa60e8401c84cf12422e9430f91dd04ea4ba419d8b3920ea0e045a88bd9176e37dc5ca438187022e5c5aa868517810e06054840b06861d6c6f5838117c5301601c89df03c602342a3804d0aa224840e3812504ea300630f8ba5889a2e925ffce73088e43525d8c1b909b6059a490ce0313be15342a38573009a1ad42a880391762047c21881b90c3a39cc5eb8bed12422f9a5d8c4d5024a059c13a813b0c3e2e96225802293bf151c2b985510aa6003401c81152532044408c8ff123f609ec9388e0303c6187406591cd0f620234231810d2416120c4ef8ba509522ea62598166974b084c408907496c333942f48c9e93bf023480b8fdd042a4ba4335851713be2d7c5d58c27192e1a145ba49dfa6022c145ad8b61061e4c0a46bc353234900361de800c8fff1eac7e38f0e8ac718f42b1852505b11ec615c83308863047c6e640f788621d6c363803301ee390c38a87fe87e3326c2378bd68707101c20584051a150a761478cb28527350c1f781e6801b003446b800d1fe21ec414983a10772003414e838303ce0fc41dc92d704f525e66518ceb19c624862f4822087e3079c29a81e3042e368c2038037023e04645e58c0117f2015c9659360852700341a388d7052649c40f181e701224abc1f183f307e2085246bc23d26f11ec61498e0287072ffc08c8cd68687102c2f48434853b00341dc83a1053a0a4c9388e031b46079c1a18c67023e335a1a1c5350066101c3d888d708de0e0c6f58921174a2ea41a18bb092434acc630811f1989235e635811f19c51ec620386cd0d8e1d1c3d8846f07051ec60198cb7192a33f41a1c0a926d90a761dc8293014e05cc01992711c06078c6d18217047a248414e8d0d192a33f468d840700aa0c3c2f48dd4853b029c0b980330a0e0a3c6488cf91a260154187840b1b824102149cff1001b038401c8c2506860fbc08e80391ffe34d44bc8173006609f41dc86170c7a0a741498fc703ca471c04682170bf6008c1b48f0f01d241d47b088fb1242003446b8407051e1ec4337400d9a263244684800d187124864908cb092f3044413c8bea868734d408d83b90742072c020803924e2380c0f18da303ce04444bc8217047a047419891651ce60d0c6048bff17f230145ef8bd50816029c2f4803702ea0154698434399ae235c490834308de338a490c28f196d235e1478cfc86870c3c46b89df12420d0a69ac11b023a3162612c277262d0a4e7e181110525303e69a823895871e3c2984aad838602da43dc65b1361088643d8ac3155a123454a41c9839208840fb4bc5851e30925ddcdb901f12ed65da817902e605fc6074bb5976a05c40bd8bc4976b2eec5da4df7829a2d7a380c2010e01107620e922a8aa70eec2a9804f010607926faca151dfa3b7a6f4c0531bd1379e23687d09bbb063c16892e896bf2d7c4394ddb9cf20ce40e08102980b141c6024dd987da374a5e7c033006a2f3a09ac135009d121e22284868aef15dc6714dd78a4e0f842d14dd38816431a6e8c303226a3d72342c02b013602f40a686849b974ba404384d3167247326e4c3691021371e6ad87d09b8b015410c8dee96df01540288b6e9b7b2cb472f92429b6f42b42638f269b6b13241b090f906512fc6235846d17e11bc637883149b63188c2d685cc9a9f188c6a74d958b5a1c2238ac2e70e2a33fa21ec43d08be3654792834523d936be058804e9677) (ReplayFast.packedGroup 6 0xec01c81990ad101fe03f87ef1016093442541238aa2213a03fc7f90ac6113c043807f007e00ec01c801f07820d642b086850245158606a856108e220ea2b1c5510ac6022401d8039102e15a4043807f0d0b11c40e3456984f2048a2b1c3e5089e007a2b0c49b1fa62a822abc5b10f3d0e0e248869109960e0a2a8c2bd0111119616f8cfe8113022441382ef81da0a4a044c089109e0bbc41d880b007a00ec01c82930252035407481990aae15842488bb30aa22f9c63d87b904fe1d8c23287da8ac300ec01f8561091620ca2b0c4f11065155e01c803b0252066414980d5101600f4150901d05ca48bc2a8c49117661ee43e187630e62365c7b442ef8ac20bbc24d84ff0ac6424c80e86271ace00fc69f8c5300762f0c239856885df126c27f880b0aa215842b182ef0fea155c32187c30e6215a407491fb0ffa0b7c17383148ad3202c01f803d007600e469f87dd1786314c6208b0d05c61fa471045638936130c01f803b09160a4c27180d50f0115860cc8559807600e4094412181d204822a8c49b098600ec01c8bb308761ee43b1845901aa1fdc21d84c309362ecc3dc876308b21f9401780d508d213fc043807f007600e42ab855125621a646d98121038e051c76580d7017602f45a981591771155e1778d668aa705dc0d14551807e00ec01c8b0908e62c6a28fd23917cd119e135917e88cb132c7b44089a05a022440944318c6a194a044c089086215d403f82651016021c01e803b0612212c3fc87ef049a3faa218d261010e01fc01d803923e21e821fdc5a91f950e0e24887e487030a645fa42db84023cb416d861b04de065c1548f1485df18ac31687f4856f186c30b856922aa4b5a149c0391d8d0a460768f4884774134597413589be119a08ec2e724521a4c881404999ce335c2098cd718b22fac0248b208233162464e40f59412338a007cb7f029e3162006c00d009e04d404181e5001e18f401c82691db20b62009cd0507463432007c00d009e003c04181e50aae04d431e8039172d003e01c800d009e020c0f281350ac6151c31e8b96801b00e40078293001a085c2a881e4801b003c149800d01ea1eaa008c0bf08e60e02006c11901e200341778fc6801b0a4c00780390aa20a4c2a9811900220604007811b001a0e847e181e703ca471c13e808d0476102408e8473002603f405480a70d9a312c2328c46823b04740548558823b10240c080330a3e30ec2188c11183617a402a8e3680230a4c2a9800f0232003415b83e5002215847e181e71f8e07943d5811c847703a43424013a5e6004c1fd411d823a03c4148823b012202342df811b0d0e01b40b9817f176a0e0c2598c5e8d0f047408d86870152029c6224687823a046c0788291012202341d080e9081609f428f803320ea1a1447d84310f0e17a43ab843509fe13f460a8c3d167a30da342cf0f1ec1158600780f505251536028805716b9147e0298de280230adc1f282930aa6003c08d8119001a00442a680e920ea147c2b0828f1a0e0fb45c945619a060fb45c5451f98ca0fb45b340118526154c007811d02360464078800d1f8600440f342b7856e0a4c00780390aa2079a15bc2b70ac20a4c2a9800f023a046c08c80f1001a00e42a880119f8e07943d591c7011a024411d829100223394054827d023a0e0c28f84b318da0a3c688451f815203c45da851f0d0a101c66c468580661a1c6f780bf0d8e30ec97e8c168a3f01540298c1e87070474078920d04fa00e41ab8383004602e40618bb525a21a1c27e851e8aa315442a389de8023004465c456185263f0c5aa8e028ab3029c62442b7801e0a4c15b80f584ee03d21c0d38301f10ade2df82930aa6003c08e811b023203c41d08fc303ce3f1c0f287ab011a024414882b70b7603840748f0f0bfa051433c8bb509fa147c0198dd30701147e02a805318390ade08c80f103ce1eac28f8639056d147e2bc82928863308c5e28c0a870332bc65a828f18990a4e08c800f023a0a4c1c08fc3238e079400681e701e203b407482771e72038404687ff028a10c41df926f04764b444bc4431870210c2232c74714350fc662b8b7d029630aa1c0c00f001a038401c802307160efa110c63f091240dc30e8220801f003c47a433d8c46189454442f38c562d02177c38124e10a7620283e9085e384402f423d89ae119a07bc44308c9003e01c800d01ee003c13a83bf0ac24daa110d14d23fd03de007827501eb151c2a88b5080230a74627400f847a09ec30e91fb0a9a151c2a98535023203c400683a1007201348b286b5024a3fc49388e0303c6368c957808d0122085c7398463239a0cec1ab8011042a003c0e281b709fa4ba483a8bbd07ca0bbc07b80f504422d845574221844217a46448c99174e1a1461042ef85de11bc110846d195e17a468842ef80660bcc2398c3d1a320bbc65a42f3986a343c65682ef80a6374a14cc29908e611b467a429999ee11bc67d400f842e0234078812523f603dc0cc829925d241d407a83e5001d03de5d58cc119762d3c65e846f08aa29d207accd9194a33946178407015211bc77d400f82fe03c4019840b25ca03d42f480a91ba621bc029800f01ee202214cc1b9237d00468fd80f10066169414c85bd04260bbc008817f2616102c97280f50bd202a457391a10c8a34943dc851d0a3e1c5c4fb89ab12da)) (q (ReplayFast.packedGroup 6 0x48623fbc01124bd037e00880de8feb004486e47ef80223ffa3f4c0111d7d039e00880e68fc700448e647df802247223eec011230d1f6e00891348f4300447d6479f80223e2a3c0c0111cb51d3e0088efe837b00440de474780223aea392c0111a5d024e00880928047004401144438022110a378d0df21351a3614d8f148d0b3b7425d46618c5610ec70386430f721d8c365852b0fc9114628e8d2308a21b2a32fc66706c20fc430286071fc6420a2f6c0e91ee916662dc8d7a896b09a42f7443d89920d842ab86050c0e4b821f8c725215d0e160e986f0865f06e474b43258c5a3822043c011010e196451683e125c60cbc1c24087a5c60e1432c8a2d010e0c9494689d6810f4b8c09e8883010e0c942688659145a16cc3c189bb0cc20b941698b9b1ea2294c5128a33033a20c4498843d0d3e3fea1c2d2e318261964516832509a241cc97180870b661e0c1c282dd0c3609bc84c859c870b41cc0cb84d1087e12f41ef85b30f06080c1678599070a3fd418443858a923b6a192c659145a021c1f883db125a28ac2698a290b6635ac1ac83851ea228cc4f48324870b1964516808707e235ac1ac83db125a28ac2698a13145216cc32f865d1e8a28741c285ec890b0044932814307b61a121f8ca131452196451680870b66197c32e8a0506f20d841f88747090a111450e868d096a24b451583851ea228ca3a3c659145a4b8c34684ad0e47080489681dc8d1b304c9714485942628141b08659145a4b8c94692e3010e196451685b30f0626ec79484b9110605042428a25033a2bc40e380ad016a1c02242c659145a152404343f187e24b8c32c8a2d010e121430c84b505a63a82242c61d0cb228b479692e287e3284c5148a0506c20de432f860b0c120fc444184850e46133c2558a250e8e2bbc19487910ed21a34357814d029228745768af11af23e12391c659145a021c2d985491ea21d1a242ca13145228141b08659145a121439183e1095a004432c8a2d25c644d4796474793d21d1a391c0110cb228b404392e3097e050c342c2d30d1d121632c8a2d010e16cc97184b905a615247a88a53146627a41928a2a87e3284c5148a050cb228b404385b30c06495c8c78a330aae2892043d2e30cb228b4043928d07e2134432c868514590fc69718659145a12141f88723010e4a32391c659145a134c342d2e3156e15a22f6cf4b1465121624280870cb228b494692e2890b19645168a29090a3cac22583751ad512165098685140a180c3048a331f420ca2043c659145a4b8c24285ed087e021c343c5f705a64992043c08707e117b62428197010e196451692e307e2134c1ed85f705a612f473e8615084617b22fbc5b507b607642cf85231d49121604392e30cb228b41f8845f9e56423c30c85f687e328943438a30810f121432c8a2d25c6133c3918087087e117c1f883471f9212f46ee82d30696375c31a8ea4810f1c8c2428675146219645168a13153e0484502808714520de41b0874e810f133c33a84ff010d1d3e0cb909906122c0411885e915ed1d1e5148a13140a0de41b08afe8e47133c24286750a1d1a1632c8a2d099e16dc7a544858d0a121414889e8890b12143428a3309e2287424886fd8522284a242c685090a27a46bf869e890b19645168485142610fc4eb8f2b225112163428a330cb228b42278491143a11147a28ee1140a0f84242851114520de408b836115f11a1e2158a048d0b28cc518865f0cc23f3451445f789a60f6c0ec9287097515a60088ba5249e008a2acc26b027a3cb21f8c01106e64994197c14300450c9632e86091fee367a177c61f053700447404293849a0a6a090c5b51af5022e0088ba51e51021e7078a2480ff120431e839e809300448e7403f8cf217da008c07f00220aec0088569107601fc01f86770e420a4c14880d50092209c42288411eda146c6da876710361e3c9128d7a809301fc0088d79106500fe008868710761f8c2718f930522430a01ec43b0e9d00ee15c867d1fc9004600887ee8073334c63d853919c9007e30e8b488023204c03f82b905de0044269801e803b10ec36540118d0a0bbc01c803d00fe004400e832d065e156434386fd23e5007633885bd003d004603f82b90e4615640908747010e1a1c04584fd10761e040f58ca1010e1a1c045807f09fa19ec41d83a1007600741078325040e3c3c0a28bb5009215e429a803f002214145e1403f810e00740a283f10fbd004601d803d054200fc3fc913704fe309c2098010809300fc01d803900911d1e03f87470ce11e0601e8c41013e00fc01d803925dd1d1e10883388e471a1c2ac86fd007201fc15c8b1e8dfb209440f4559807e00ec245868709c620ec03f82b9104615643138199109e359c41346e981aa4932090c07f0572048235ac5b70b391a4e2dc878283570b847e641a5835601b40d2469189821732343c5690d0b0ae403f412180fe00ec01c81b7024115a603f803b007207140944563899e15222b0c40706fd15462db8670811318a42a8407f81120abc03f45518b4e17043a2407f80fe204a14cc29917ed01fe04482791e92209c2a887f900fe213c01f803b007218b42b08199037220ec261849b1ace190c27187b909161d8c1e083590fca20ca2b0c0e920bd048e2228e7280ff1fe4091807f0fbe202c31682e30ac2383418d45618112) (q (ReplayFast.packedGroup 6 0x131c44d4bf9892e127453c4bf79582130c5494bf59516130c55c4bf3928a130c4ac4bef86d62d3a4f1c2f31c1125de31086831c121e34302862b0c5a14b44a9487989823d6a284d02303321424271808a90d721e443582e312ed22ae45582e313c521e616f82e110f12f8e0948bd726e12f7e22284f122092f1e33e87ed838a1fb24a8c4d30b7a10041fb806707a61fa44054943978e25444a14bc7893612544a0488d978e4b7c4464bdd97ba226c264888e97bb132c2668a3c97b72514248895297b318ac316895297af04ac06081288553063c1544b759e1e4bb418440f3997e330c61380f316e92546248895096032c0424d918097ab16c451e414182822f5425d861d24052f560a084bc97a316ec57c4bcb8e4a47ea5e4c9930992262251cc49b1325222e4458a3893af43fc4eb4a399472225a5e3d2df11312f16548849b157d251e4ad849b128d2efe6ee818f17733d8413d4bb5927e13244a74bb394be13245454baf975e24dc264894292bb25742618948975f13142618932974f27ac26189d8974b258c24d894e974301243f1827a97272e4c26384cd126d2e6e5cd88a1099222425cdc4cb099a290a445c4cb0992222a2ccc67b0b312e5e0d88128972b0be47874b9390be131443148fba58623ec53d4b8f9ce22be25c5c0ad04291d5626b8754970f289c7a44b8581863d725c1c99f098a2622305c60b08ad2e0626584c311652df615c87f696f3133c5a1413f906604fc6194b779ae627ca5b9c8230ac91f7615c82f90fd207043ee4b6f818248325b3c06707f905b63fa816c96bb196456d4b558cb22b8a5a7c443169d2d4632c8908969f038c83f4b49893612445224b41971e30f40a58c6885173f1c1454b2f90b20b8c46c4b098cb62662580ca83092a29e257fd0f111292be6035821495ef186c30982a70f560a92578c085011e071a577cd6f23752236264888c81cf0dac0734aed8b6248c251cc4cd14712a86839841b144d29d608782a094e309a47094a27887e13445a180c309792846040915293ef10fc30f49df8ace297a4ebca7114f50bfe17e82ff012526ae15182a705fa3b324bfc345226125e627e8191097925d6024816c92db148c7fa493d81aa3fc2490c4cf0a2d246e13892088ad720cc2b548fba586132c455486985c62e8241bc447103d1bf61f081dc8a570a445098a3111f61ee43c581fb126218b4514852b0dfa0ae48fd8725257640e42928361145a07741ec8a048dfb28c45148fa7145514ae2958931010e28a45188883137616b4171832509961bf2378c26b1e5a04e4346452b859207ea23bc3610a650b2609e826b08ce022c0cb8f5c83f703dc5194121899e3c1207bc93102420b2407b898112360a444418a290c5a19ec50984cb03f627a423b85a50b6235ec50244f78a561b2a0fdca13145207ec2488a1d038a1a7c1bc8a0506c21bc40e2803b057213dc3ee818f185107ee0fd82e5007507ee509862d03f642ba165c4f1090d07ee38b876305961bc450e81fb08e22812164c29105911c1e09692648d3f19e43f642c992621a7c07b886905922602378c12d1ec51a7e07b88690b8a0484498869f110626ec85d8a248d3f24c42e286790c5a21a44c08a291426220c4dd84cb217211dc0cc85b10fda281207bc291024203dc34f8a29142627a4512867b087a4b64502469f8e9a03da323c3e10b3503de2e2812112621bc44c089bb01ee191c6c1869e8c8f0b7c26f8647106e1ee40cc87171b0a0b2a378c9310b8a04843168087130228a450989bb05be1bc44f48a250c8e20dc26187b90332381c38b85b105962814096806909c205a2378c4db0cf20b7c0438f59145a16a419284c91d7a281207bc67901ed144e33f8d2882430a4409044518cfa3f9a090ca3302421bc42898981142627a424884cf08a2248450e4513810e28a44988a311426220c31685ad244d048626a8121036e03a415c816d1ffa04aa090c12113021bc4228c9310593284c4dd89e9092223ec50e87b91ec61c5c289412193021bc438382c9145228c42d680871262284c31683f10c86381c50287b90986289433e812108a228b2164c9810de217145148931142626ec31682670c8e0fc43dc87c3140a1c5c39882c9062607cc1218fee8de31bc448d49218cfa13c488046f18de225fc16f89b9144e284449081b701d23dd42c083792312333a490c2df057226e2378c98105be1bc44dd874d13d11bc63338665145224c45188a130cbe18b450286430f721e2c7a186f106b235ac516491b93020b84441474d837e1d3247dc6450c5a24c22ebc5d70bb2024a2e2c8fb123623ec2e2897491f7260417389308f2b131c7044789855e23ea2c6c7890f2a163247dc0ed1b35034e069802291eb020c69e486f90de0fa41f38b7690df332c1f68b78909f03bc09a8ff320fd212e07791fa8a2704b467f40f789be360407581b90a2612c40b34011802203da422c0112115210600890b684430044110483b80223002419c011174920b60088b94904f00446ed40e38022038a412c0111ba11f2e00887ca8d1f004434742f180220bc216cc01105b1031e00880c6904700448c1481f80224612072c01101c9206e00891dc8ad700442b5432b80220caa40bc011262d040e0088102902700448ef480b802244e2404c01121951ffe00892528ffb004490b47f98022) (ReplayFast.packedGroup 6 0x1e2c81986ca89df016412585bd0c82125c28944ed9ffa2c3a125c01d00b22d2c00e80591872222431686450f861cc43e087850f721b6c234889709da19942d488b71572126c786819d241e0c5418d8183120620fc175824b081201f43bd84ee89db225c31686450f72196443488a509da22ca452d1791541225e81988970b522a2a44bd0330cb2225c1718b8d0649225e81988a0911318b432287b90e2e13840348401169e03a4622816a906f2764265887e8b17132c87744539dd62ee2200d0df22390226278919480b318b422986450f721e2c00e84010cb21d544448a5900b2022419282e30b162a84531889081131d545cd40599112100400e87550c5a114c32287b90f1603a45d886cb0112225c02c40898c5a19143dc8717025a11943c5898f04d604e481c80df106e022244bca631e46300a365d0391515162e171889688a7114c200801d0c5a222432289c90f721e2c36587bf0f261e5c77084f1088a0f2487990db0b16235453189ec911330a420046cb93aa27c453189c488a710043aa801c8803100400e865908a61b2c6bf8885064a16a42d58a4b0936447a365c4530802007431686cb05c619143dc878b114a23ec44a888914c622aa47dc2e30936225e8bc8896914b03b479b8359223a2a82365c62d114a03b479b8359223a27ca229c01d0802360c47d862d0c8a1ee43c586cb133e114c02c8a4a933f40e453d46cb89361b2a47dc8fb05be18b432287b90f1600744e78a37133e40e4525499f94c616144cf4a379b063e9453d49cf8802126c316801d1b06266e7d28a8a91f7100400e8d83114b45e44e744018802007432c862d114a35fc4428e070b522c72452c401186a0b8c61888b6880300746c18401114a18b48b88a5e8d97196488f86ca914b196431685ab00b20c94262917114f5100661a862d22e21002044c8e514b60934044458584d645ea200c2df0592269a02cc6590b561324192401d9872007402c840105221612229c6590b5244742298e088b0b16142d489928b0b125c31686450f7219642c28e0911f612444348453223a229247dcfdf1515161617188a1092222a224bc1b90bd9100631684011f4a275a200c62d01da096c948912b092d016600e862d187219143dc878b11f6296402c8291146e0b8c20084910b0a221a02cc059109e007431686450f721e2c81c89939516124455348fb985201622c2ca631149016600e862d1f4a0a444eb401d80b20a44316801d0b0a132c8b888b68b0b18b48b88a8a803b016400e88fb08e216142d485a715ad161631686450f7219642c248fb80b2007431686450f7219646148a590b0b38241fd8aa080b300740dc80e91eea30e431686450f721c5c00e81b901d2136c0b3812d08ca0a4402c858522e22f222c2cc390c5a19143dc8717003a06e407484db02ce04b4232805913260a4432c858511f638224c9c5a90b56262247dcc0307e2301a2c2c62d0cb2447c6028e0880b3408400ec291187200745c180590b0a18b447d45858c5a19143dc865922f221ac70489930b0a266c4528c471535161621d89a70c5a18842c2499393262d34623889680b318b402c88fba2e223ea200c2e311410166135862d22e22a2c553862d0c8a1ee43b187e506b22ae42de862d0c8a1f0c45b805909a6082c2004bef84160fe25c1cc3905220074074862d1eea45c40cc90cd169e16f44c9899f17de266a5a7c06909c2291e9008c1e8d97470c19245859ae61614365401d803a0a4461c8a47110a19645a78b1d06492d3e17188b6948f0a4400e88850c5a30e432c85a91c120b8c5ff401d852218b461c86450f721c5c32c862101d22d3c0ef8c31170611948668d73025a06640b384c1064a308c2d58585003a291a5c1c659170630ac4c44b4f83be30e416f862d22e2269a0efc26b1066077a220c0ed20fe11045a7484f81da08f44274c4985ce3802623c19d219931160968465134d30f60a18022963b16ac52f4a378cb22e6c1924a35946e125451a4b15963a2c8c2c48b1497df10ec6084a17814601124e8c4c51305125e24b8a9b093e285a24bc497145123564ea89d122ba235211ecbef047930ee2598510987318b432287b907f627ca608c069182130de21f91e320e530d64f98c318c5a45c2617cd4f12d130ae2d583249853133c830490791fe16b44834bd597aa2a12612c57919c5308e32c911f13260b7c1924c2183d6325a60fd0270fde074260dcc1b08c9307601088368113295c0448a5a90b70b8c16f885a98370524866452b8c8214aa07bc64101ed10f624d843c868702a41a1411d8c520472190c603064101ee204807a95ff029c57f490f814e243a2fac09f0be90cbe26d832e982f135479d4b3989a62ce260ac02123691536029854c867b188419e42cf859e37925a3c297168d0db6220836c9823130c78e42f18c760bc22c9c6230b25197620292f680b3131c02c44ed898613b206ec02f01b90c8632e83209817029499d40d182ee034203dc17700f52bfe2038eb6921f05dc95343a3999e0e8c66b489395fe126c24a889290bb243c170885c9813265c16f89d2980f0b7c4c74c0585be2662601c9f305be269a600c2e305be21b25ffc89107e22282550c8b705c627ca513ca2707c6023c7b08aa092bf2fbc7b2494b92be130c4a54bf997f228742488a1297fb111440f4bfb94fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135e1da83a91635125e68d85e9196d12562398cd888832c841d58cd68803038c13d43fb87f610045198401153211042478ab088ef30342884441953222fc265844110562b62220c43b1561100615c8451153e34e419243fb849628cc563842d15cd0db61a784be866b0ae4675428399921fac58c415193f20a0c0a88ae5066a0ae46bb8617056a0714228803b0462081c74b85110956065c835433595820a446bc8a93091a2aaa0a8cae5057219dc6bc82bf22ca29fc32985db0c2e079c672827b18f608a4070803502a20714228803b064a31541079371077a2dec5f38ccd005a05cc3764151857219dc329861704f629fc0f38c7b1af20a4419a815111750cd615c86770ca6185c13d8a7f066a33040878be704fe25ba0a8c0df03ce31ec1b680d50bb62b8c0a8845908762aaa0a8cb610ece1bec3b48afb15fa090c191820f18aa2f8c5bd804102a207c448387ce86db252447781d315190a0e14189f8845f0a4415c86771af235dc15a861704f608bc19282cb85962864507848d14410c9615c81c517c600ea165c2cb217a123c54e42cba15629f2141cae504970ae46a287210af508be08d8fd4826b18fc08482ca822f10fc61b8347097902267c18823102500764e0836113990046008801d12dd004600e8011022e0a4409a808903bf253c2658866826b00744b481170a3a198c1174117803a045c8778968822f0074008811703be04d424b8282826b092c09a894e8497092c141c92704b70b8c433424b924e0b7c791891883bf00740ef89690cb216a44f141df83be004400e824b124a0b8c24b88648497199428e822f85e634920efc1170cb2007411781df21a238244bb8bdb0c5624d41b0894083bf004400e81df124a0b8c16f88652042245a0efc01d05e614741178d24826b30bc4b48361127d045e2208011803a004408b8135174a40cc076825b125504d6148866322de2fca08bc1df022e007432c813504a216a41254135822e007432c813483bf045c008801d0cb240cc076825b125604d686885a912d1045e008801d0c820a4409a8251128624a40ef849b12460b8c16f8863122a03a47ba8fa523f6045c3148123128d077e48f82e305be218448980e91eea3e948fd8117024644f209ac6490f721e2c09a903912b104d632487b90f1604d40ef892705c60fec43241df8b7a03a460886070802249416f8f3d122d04d681c8944802300740088baf15022e4a097c85b10b9004632c801d045e00448688ba5003a004432c822f01da278c79b8359185d0046008801d052204bc171886310be219421e8860825f248c48e8925087a247a008c011003a03a4117865921a22e946c1813506b225da008c01d025e0b7c00882830b0a077c141c913122a245c21e891084a344544a2401181d2137c00883591b060074179911d12d104be48e812f1249092e5d290d0845f16a42d58938825f248c21e8a81123d037e5fd84c3099622ba069c6450f721eec3c58592803b08bc069801d01be092c22088bb15262b4c26582e308e218b432287b915c616b45cc40d3845e037c00e824b04a23004069832508ee18b432287c30e621edc38787b90ec61c5c1b68a7d1342099c17384651a3a488414183151b2204bc0e481490dfe3da4817436d833a476c4184325980218b432287b70e1e1ee438b8621116a226c457886d0936130c32d826705ce119468e92210cc20a0c6c880bf03921c9c07c40d38c5a19143db870f0f721c5c32080ed2066096c0fd90e711760c941b689a10fc6099c1738465050604b4078844301a50c960ce90cd13590946125801d045e037c19288bb04a211de26584c714f9094656082e30c5a19143e187310f721b6c0ce8f0d063620c417282eb182604b40a98b33005609442f3824d11fe241c5cc425187ca026c02f86ab0e1a1a8c32287bf0df609445498d67020e00d401881ee864b08bc26e80ed1e8d08be117801d14cd08be2b3801d14ce08bc00e80df0c5a19143dc829108ee0b8c5ee83250c121e2c5698329152511de3c5888f116a226c11ec5b108ed08be00e89c313de16c4117823d0eaa274c1b0862d1f4508f6117801d138627bc31689dd0d96135c076801120fe08f47f9422f803a270c4f785b10c5a279c2ab89d3045e27740768f3706b23e8a231d2150f7108be00e862d13ce155c4e985b1092a190c075c7b90f1614cc221835908c5037e00e862d049619143dc871701d2037c270806902d604b42328f3d1359037e00e8a6701be007407585af20c62b8a075c62d0c8a037c00e884f15261ee43c5847715a5037e00e8a6701d6360c00e862d0c8a1ee43c580df156a29f42d8836110e5037e00e80df0b622b4a06fc4c501d6360c00e862d0c8a1ee43c5822f09362a148c98e0901be3022117c4c501d6007431685091b0618b432287b90f162a1406f899718124aa206fcd8304d63dbc06f8c1d151903ae00e8a670c5a19143dc876301d600744448a9d045e2ad2444c62d0a13155c56940eb8c5a19143e08785003a03ac53e8a3d14e62f54262849501d214244cb8c090cb63822439c533156903ae26f80eb003a299c2b3801106b218b432287b90f1614cc56946cb93a613be24883f0849700744fc405985c60b7c439401d89de092c3168c390c8a1ee400e8fa500b2169c11340598cb221a445b401d80b2007431686450f72) (ReplayFast.packedGroup 6 0x2e72359c4650d6634720e4c171017e04cc36a81c88fd713244c847dd92fa0b8443f47a38b9e148c87a46b383e604b4359475592fa099c493472786c243641944721a40612ac7ae455b8ab63bda386d1cb21811b6e76c8d5322b103ce5de8be1184e02fc079466188960f8425e45f1812243a22eac593098645145fb45678c2a184c1ab44f989f2159c56a459d934627ac17389628b272a5c85f8a928027004c1d783a91a0115fe1f08356870f0d341c382388acf16b42d88a688667008419945578cda194a27cc5af0b5a297226bc44312bd12d63118d6c8903008426883e116850fe659c80228747294424d8a3e8723081c25a433387c22de2191ca7506610afe1ec8ec4856f106c2cf41518c46189454340df8b822b32039c2f91825010e03980430cfa0542021c2b900e6010c06f800d0585037e15b80df00e50ade0398043061a159c7fe858105220544335866d1a7200346d7804f042a0cc42c98dfb0fee09ac8fd81110b3a0adc7cf8e29057e0ebc66742b7804202140408581091639f480083a284773b6424440738c1201cc15c845100e608ec191867d124108ee01d8073808635e4039804304430bc492d407384421664039411982323fb2039c23b052201cc15b857f0572079c6d08e2906650ade11d82b9056e010c11d83930e490cce36d866080e708ec15c8073056f47ec13d85f10b020cca039c221052208ec0398f55041e38a41fc407385220884021863b041e09dc7548072847708842cc82b7047615fc15c855684770a4415b857f04420e441ba823b0b390e462bf81e705720e446d084410cc10e4610785bd01c220443f7905c856f08842cc804305720adc27c827a856f160415b40c7818e038440f42218442010c92d8043044209a492691750e4908860218d7904420a4438683910baa0ae48fd827b0be215fc199439189ae1c34110829104ee175407082b90086402c76c83910ffa12045cb45d586f21752386c0430522135c11082b90b02380c574870d179607ea386c3790fd5135e15c870d04420a448fd858106f2135a386c22105221c8415c857f03ce368438688de8e43010c27cc0e104ee2ff21cac393056d08860218d7904be0882199c6db03f5097631d88230ad9088633d82b900860ccc12e924d04d2042417d822084bb0ae412e867b06720ccc0e08189061608dc5e8425d8cf60ce419980430fba47ec087825d072a10842be85fa84bb13e424542218c7e0a9c11080c7200e3b6412e91e48e1b1e8c74786da8bab15f411d852b0ba91b6e3aa83af076a2caa120c24101251b4e01083748cc314ac46e4043808603a415c86610086493413d8d3904da06dc19886cba6e20492330c0430c130ae40db86d28bab28bc501842b1445010e14880428b3b14ac519424b84962c3a2b7c7ab1f860cca2abd1fb088207ea200c7e30801135e26e81fa8227333c1f68b7e8087010c06f811282a30ae42ab41138086054408982b90e410afe68b8a6f172232dc6438c6b02ee1024028821b006a08ba0a8c151008503d6529857c808703d41e7804301ea0afc12f857d0b66173c83742bf857219ec2d982bf038206c4329861306561674103906e857f0ae484e424b875631da07ac24b057e03d402182b904023c3c7bb8be280df01bc2ce443184d61bb2192c677086103d607a824b057f0afc36540f58572092c15f80f504960afc021812b17ae081c2db8257064a12d61fd8d2d00de149c6a943258b6e0fec13b83250ab602243d181fa892f16dc09043fb853616721a9c3530a85092e1258580864b148c2db872506a61682081c20b05b9037e15c867b0aad010e15c804301be07040d88ee90db5037e15c909d01bd010e15c80df0cf6155c021832501be19ec15c833903820ccc081857d0baa42d2192c25f01bd08be04c8dbe80870c941178042864b037c021825f0649046608c81eb16290466644811919490c9633d82b9066635dc30b8d870672070430986150ade16ec392810321ee0c940f990b50b7e3eac1ab83590f32135c514404381be35dc30b8d870c26185415c867b14fe1f3c2b7825f213a16ec144872503620704087810321ee0c9410590b51f5621141ab837907ca010c5898b6d07f63872021cb1f16f62f9c66991f3008633821fdcb1307563212192c7f315f1040e08190b48597330c5f4827f18f9037e06f82b9059634e422842cb81be0fec1658325022634e402787270106021457085e1092d0c9606f81518b02044e15c856681bf044c15c824b07f61604365812b01aa037c33e8d2106f205448d38ae482a31d5451640df8bb6160406f82cb1a36075c8d686430f721d8c516875506b2117454941138572092c2c086cb025204ac0a8832517c61c34089820f04221c94330860882a314d415c83fb0b021b2c095827717ae0c3431e882d096a3aa441591a702a120ae5988c6b1a1a34548c88d048fd70ae426e47cf9c06368c19947559a0a0ec4598472785721904390cd3901eb114407a470d85722f8c3d846ed8c7a20ea36dc1c501e91b2e0e28a090572338a1fdc3fb0d57133c7eb43fb85720fec941864101e918265048b910c12341434c86a51dbd19861bc834707f918265048d0525622cc22c9c083010202cc18587b08b0b3b646a985ee896b09a425a8ed91aa5159e33b85579b5e3f52284c09f0351137659083b1199d)) (q (ReplayFast.packedGroup 6 0x1640978011059a06e40328510870f07fc7f740658b6a0f6c27984f51a9201940498c0f0c320a6c09d926485df1ff42cd42cd825e00442da80590c82144a097c12f0cf6226c02c412f80b21d3414882cd025e0e8c886804300b22c045e282ef057237f4304852317420e541de8386825f04bc32487b90f160b3402c891520a214cc28c8359070d04be16686490f721e2c81c812e8717135481d8568870f16dc02182b91742094c2bf42ef825e3f7c5d242cd80b2096e07481b71ee9095632f860a84a70e2c1c3423988860bba0d5d0d303a104be48b8a6681d7096c5304059835608e402c801104d604ba02cc2550c8206ac07580590cfe1fca02cc1ab002208e4291825501d613ec0ec8f450b7e07cc17986450f721efc38b8305079e016435988d304a626ba02cc71700b227ec43f897d0eaa36c41668837025a4a921e7c971124e2334129c5ad228d08e607581ab04aa44ec32287b90f1600442da8253047109560d5801101d60f6c496913b0c8a1ee438b876304aa117c7af8d6b06b20b1c0f688a716022e043f288ab08b909560d5801101d60f6c49682c703da03dc89d86450f7e1e4c3dc8717035600440758255079e1acc4ce89a90a82234a1e7c25501ee44ec32287bf0f2606ac4fa81ab11b215044f0425581ee44ec32287b90f16255c4b5851b0356004407583db0b6a14f42df82530b3507b61ed84d30b6a11147788e7b1e5606441fe806701260cac6c741df8a3614f209fc20116e9006e2da84d3058e0f6c59c801b004604fc5b385d6835703ac02181ed0c0e18b489d82f310ce3ae40ef894f178e2e9432487b90ec6116406a82b923f6251c48c81ab233d07b67d282910c8a1efc3c987b9082a010c07581ed1582242445d896f15262fdc24d825515c616b46d88f43135a0d642144255a16a0f3c2df85710e3e2b6a0f6c0eb090a199433381ed0c8a1ee43118255120e3cfc95d44858c8a1ee420a81ed090a1c5c3c580eb0b5a25c42de82c707b6094c4d785a104ce07cc16688330e0d07b633d825f216a07b43004485864238245c088a10f2a2a0a22fc4d90a9110a602185bd085110de15c8288885337244a84415978e03aa163c3db03ba1c8c30c848484ab080478885f708bd094e28c8d6b06b214c20f6c5d1104d03ae075825503da004452a893f112227240ce82e310620b941738f11131d07b607581ed0cca094c49f8fdf14cd094e0f68665221a03ac4488a6105c2148c4c7820103df09ac0ee82dd07c230f20f6c255092e03ac2d48a670b5a16a4021830d01d623ac49f89150c5a093c3228a610f7e074c28d86fb0f2614fc0f681ef166e087c05084150b920b1c129412f840248cc2ec8b7481d7190412a8429002210dc2db80eb0cfe35f202cc0590fb903ae21482550b6210dc442812f01d619124a1c9f505c622e2442c5b1092f4484408443784aa10a42d888851022125c3028436892f16c432287b90f1614cc1b0894c8853095421482910b6210dc30286450f721e2c2998361152e10ac541442984aa10a424b8745928e010a24bc5b1221a44ec4a18ada886f16c482c90510c5a2e92214c0430c02093c26885b1221a096e55f843d1521093e2e7824e84ab10a40088c2904b616dc1908641139224fc44888eb14d6245431682e3049a382421b910d1a4a1d145cd81cb14c214642df84d704aa3bda214c42904b624fc3168d250a3a125c53344298b1e245212dc6ab185216c412d84d70a560d74299878f0f7e1914214919e84b716c45cd8811129a0d84299878f0f7e19146b2862d04b5253645082e313b104be008862d22760f44097489991320b844ca494986c248524a3c571079d250e28e905892830d8422d48af8c421ca439588af0f39180e2d8836101a7188406986050c0638e20eac1d51bbd0e8e2d885ad0745182e1b0860a890310fc240493984d6372a3d1c5710f450afe29382be92570b8c6db4687814e4b3232ec33f0cb91216242868708bd24a624d8b3a9243030c5a24917958210f454949158b6216b4535491185660bd41444907917a17344d749018c5a253a228c2b908a123fe2db82011e2a4bb42eb806e90230c8440848fb86c20d7450948ef843e466a473c04d15590a7604e829c822f13440a181168c17188430587b90c86180c7a6460b8ec6182a46ecb871e923bd41a38a2691ab0acc22848b585ee41aa459c1d31521171632d88d284730f6c27d84d303ba08e4211808f0d090df697285c506fa4c32458c12b024e061c08648af8c064222305c60b0f39191e2eb86469157255c4f088a918362672453c99913b22a44479811d129d229633c92da9023204470448878b9a221a01fc5b30b9e15c401f45458a8a40da1e2c11b0789227e7aa90090b3d0c5e171831690730f54049479990721e622c6c58d2071226e07481b705720ce410790168e2b0b7c38a488fa1f62992436c86d111e240244bc62d04ce2e7a447c5af11cd22262dd82590bf9209e15c882690fb2a94544487383e635ca438c5b1147d21b62d888e690cb22c444f848d114d216e42d887d05c225ea431d0a50b5242c2430d0d71ed9217e1aa83fe909f08fc427485d8c4638e242dc2e305be21c22bfc8330afd213e872894d09711a3e01183e10d1d191e14d8647004520b65558491152520ae4f0849113b1204630284b48ffb108c11c46d59702) (ReplayFast.packedGroup 6 0x10d41a183e50bce31fc640835318de37143968deb0e210d4e20e8353105d1cb60568c4101562c3c2ea872b801234ca388c5d5015e31c41a18c810812025421a85e701562c3c3d6853526711b560568c4101562c3c2ea80950eb637ac35c80af18e202ac5878085043e08646408c6f0b2e019c1f1833b0a2a1eb429a8586850331f436a828118f20d343888b69015e31c410f8219190231bc033841c8e2331f420485d50e221a9c356869b0ec21a2463880b306091c4663e86d5050231e41a68711161e02cc0588c711882087c10c8c8118de10741f2905b09a62e8c94f80228e2301dc1b2c40906ca1a5c275c77509d50e660a58c1886cb1754581428188121754388875b0eb21a6c39c874b0d4a0a0463880af01660c145b442818baa087c10c8c8106ca2da41f4906d18ea03343958b0f01620e641408c40873302141a283b900460e646af855523751cae2308aea86cb02ac5878c7f190217540668c7500520f9c19f8b290b1a0d92388c5d5012a10bc1f483e716d231d40578c71043e1a5236acc7d0812011c5b480ab015e02b46388689161e31042ea80950d7300c43ad87570d36034400180448d13175404a84350686179c6408c7f0a964ce2023cc7d081202540288047179a00cc0c086b90efe13a4302c46d18f5011e63e84090baa025404280830c0a31040589369161e31c40128689008e404435083ed0ec231d41a186959902033463f4689961e009463885d5012a118458186990d421a943b0805f06860fb464080cd18e9193658780250baa0a72302c05118fa10242ea860508d2193406880010d120a7463c468980622c3c0268d4c8c9b175404a86970eae10bc1f683e918ea31e46a683b924f62c3a302cc7d02ee01442048095206206642ea8031161e0134288880e8bab02141d08c7b076a0ebc1d48b0f18ea31dc63f80b3015602c41a280cd18e22da462083971902141c234821f0c9a31f430281771aaa175423c80331799193663d83b5161e02cc63883a918ee31fc1d78c75019a320410f840b074202c4620850701562da402885e9012a3a745e6803302e61a246e183e90c1f130c63c460598f60ebc63a83b5161e0ea463b83450fbe1f6c0588c410a0e02cc288852d0662167463945d58812014404a90308a5b020404187db0fbe0c2a167c597059e12bc2a190048987052c2598c18860b2c0c5874281a0b62e8a050c7570dc2028428381a9049a41da0e4c2e70d2a1aca0b6c279192d01261eb804881cb039436a825b23850396140830502da039452086d5028e199c0088baf0b0618b432287b90f6e1c5c38782db0fd60b9c44b8d1d08ca48840e4883085b704f410082da860b1b5403491a3183d0a0684986d4839704ec226926481cb23ec07241ab8c7246ca072cbf501ca06ac26188fc835723cc072c0e50356130c54b41ab958a039607286d52386241c16492d90cc6199c5d3824d122e06ac48f859d1c021ca4395872d0f161c44182852d0bd61464302860f0baa0a0431a81d103960f5c3268564923f1b54331866709864b9c70087290f1614b428e8bf681cb1b548e18907129625445f980e5123e130c49149519186130c46240e58daa470c483824d122e03944ae491787b60742483c069234618e413482b1102e2e841eb8eec81cb1b548e186630a3a14b43c587a90bd61754072894f0986258a296d0df0a5905b68fe816d13811fae48387eb130d241e26189d081cb18e48a4826901c919363268ba08357241c11981aa920f39047f748fb89824b22409c833102523b61da901081e72d8c07942db85b64232081c26b0272040c90048d38c4a19a2455c1fd0429229e0a1868e9143382c92682ad040e379419142f585ea3ddc92682ad1f8e081c19146f1827e3c4c11f86f0892b33a424a8bec9127330c65e846b198122161358b748aff09ac2bf487f8cf2133c28743818d362c0a14cc29907012196235886490cf3ea466e829d16fd21961d28a1b0e861dc425245f99a9617e2425c6e30da24a222bbca090aed20de0a58b7e8fff08047bb47fd808600423eec6750ca51e5615e884a8eab18d42bd471f943a18bc5158a29145a28cc28d917c8e0f18746c346fd9126219230fcb5304fe2da2067c61f019e1fba37dc09f00951a160608816863f19ac18f46819952320c0f58b248c331864849865f825e004230cc619087e148c31e86808c33186452985cf040e17ea30cc065125a15c4894460b88ea3552304cf2d0c360772303c625221d17de6d285e48137026c6e245e5880a0f9c6b044138d861cf4239841325e23a8a2ecc08d0bb10a665f882988bb3020413245d78122392a2e4c6751a4115fe16b823116e915be311862511d915a605a82648a7f020477543cf97162be2138c271079d14f629386fc89f719ec4a3856e89eb3814150438b8086105492d42ef8b6e0f84177838a892f188c57640e581ca20ea242c6390ce6194a22fc4d30d090f662da825307b20d5a22ec8fb22c5076679584fb03b249945088191108911262da8f2b07b60bba221cb4914691056084812287fb0da415f83d917dd0f3e2248d7484ab16b426482548747235c4964395865642d2166c08d011e17920b6c4c91399039e07387fe80cb0164034806509c204bc00881d107aa0f64166825902d90b360e883d907aa01a42708fef03fe05b6024816c80cb))) (q (q (ReplayFast.packedGroup 6 0x5c460c82d11b4d06ee283809526aa06a20bdc09b1882141c17284690baa02545798af502e605ec36686c71ab21d843b986e50d3a41dc21784a10352317437d85af09921c2a0bdc09b188205cc23480610baa025459f87b50fa209f40028c191f120c3403e409b88d201842ea80850102020c3a78b6916061a5c361809b179a1f4460c8ddd05a206ec872409b80c20a5c0e09198800711a4030861b0c2e18742ea8085010631cc0018b690136310405887a1161e31c410e80fd02f605fc60c8bcd08fa31dc58186970e7a490c0678c7881fb2c3c01880510baa02543c3868681f709dc5d1409b98e6066404d8b0f01660cc463d809b161e02cc638830f043a05d40018b690baa141c028822f100a239c401409b82ea000c5b4805108d201842ea80950062009463d850700fa34cc34b869d0d861e1c373822305d61f4c85080fd1832051c5e682d51ddd000e2ea8095015602bc0568b0f18e23104187817518f6378403e8003014101f62838e531a6501862ea809500c231ec03e8b0f01362da405780ad18e2310428382c518ea03ec230829f083a34cc639869d061e05d493e44618816101c2028c8118ee31e423a847b07e63fe220ec0fb01362da41628c7518f601f458780ad1882141c0578c7100c2175404a829f1a664bd435085e70bd21d846408c7f085e3a941f28fbf0a850a7e07d8469058a31d404d8b69015a310403e8b0f00c200140138ba3053e320420e8c770bea2f3423f8684883b03ec23482c518ea026c5b480ad188202bc03e8b0f00c2175404a847d019a2f346d0817317750a7e0028009000603ec2348c7b01362da40568c410a0e02bc63880610baa087c1a190530eb62f346f5847d06fe31da07dc2c518ea31ec03e8b0f01362da40568c410a0e02bc63880310baa020420e8c77080e03ec640821f0bd20d0c14792f50eae2f34001802718162d945d18c7301820a7c40b40fb883a31dc203809b16d231ec03e8b0f015a31040578c7100c2175404280fb1a661bec0018461014231cc76d84a9099e3cca050c03102ea302c05040fb883a31dc203809b16d231ec03e8b0f015a310428380af18e2025434e86a10dce1d8483b8c7f0bce12a407d8c728953021474388330a8510761628c75010a0d141cb83c3876e31fa162cc7b00fa2c3c04d8b69015a310428380af18e201842ea835901fe4ac434e86a10dce1d841a185e5190231e41a6868900f21424186830f18e6466483c8d4d1da6152c1e3409b813601f410ccb0f03f3175470e41a7880a31e204dc08500c2020c0d38c410f4231c403e8b0f0baa0f941f483ed18f231d48a0858301363204205821f0bd22c0c2ae869681370f9403083e918f20fb463a84b3183245042c184af0952021404181a718821e84638807d161e175420e859118de0864162809b03f10b1616082c518e60c9c42741a780fa2c3c0128c7b00c217542838d330d321a7435086a50dce1d843e98c19034e0fa418241a78baa025402e842f080a183a03ecc7b00c2175404a80ab01622da4620850700fa31d41f681a709860e9e63c84051dc9069e0558b6900fa31d41f68c7b0162310428385d5012a3a6435486ad0dce1d84217807918b901f603e8c7700c202141a283b9072e182c63f407d81562da402880b1188202cc6388c7b00c202541d383e918f212cc60c814b02e201f45058133174602fc1c0407d880e00dc28386d70d921b3c3b0807d0dc22cf412481a6874f101c0588c4101562da463d80610baa2bfc3ad87591bd61d2c352905b17460b3c004837f073311bc1c0c11117990b3e0558b6901620b3c620436587d20d4e60c8305896631e2167c09500ba2cb430740ff815a31040578c7101562c3c63b8407006e175404a8085010600a418283a7008a14d434b86a10d361ccc3b080ff0bce17a46408ea50bbe31cc2c18175266e2ca4637859718f103fe0568c41015e31c420380370baa02549318c79096630640298171181603fc6e28c7319020b3c637430581560d6405785d50786368446f406198fa0184140c50118f507de82b86a280c331f41408c770d162da40308c41016200643268c78803302c458783050812175404a8019085e1d6435287a6803302d463880b1161e10242ea808507ca0fb420e8c7518de0d1c1f185830032026e1c086fe803308641a3803703ee00643f7844d06a6026c0be8181183203245e643539bd60dfc2398ee305a7043c5e6406180a200dc20485d5012a05dc03080d11bde1d5c36a842f161e0f941f483ed18f231d463f83bd224d0186182840906ca2c3c0598c71043a08646398c6f06a61d643a586a500c231e41a083e90795018604a841d0a2a0b4c1cc8060883b0f941f6841d068e31d21a9c5d5012a10bc21a83e507d2179c63f835318f10d960bb8364860b32041828c71016a31040bb80b306ca2c3a36ac5d507011a1e34b8b02860b014401b85d5043e17a41a186870eb6310434d80b106091a2e1408c77006e31f42ea80af015a31c462086d518f2015c3458c81043e17a4343468b98fa31e402b80ad188205dc0578c7101562c3c01b85d5041631bc10c868b0d0e14d42f393388dab02b46208177015e31c401b84090baa025436a86970d421a6c39e87611b8a1c44217834318de0cec1f2841d19011b560568c4102ee02bc63880370812175404a86d5085e) (ReplayFast.packedGroup 6 0x2c0c025850916d20914140407b98f601341d081bb18fa1404204822f188201ec5e68111161e4ac42e186a1028e1d8407f8d6080f71024280846d00f6029c3bd877f0eba1bac21781a10be508be0dd8c7d0433102463d8501021e2f34236818109d2046c3bc8b0f0d364ac20e3c11b161d06ee0dd8c41023606ec620810f179a2c3c95886970d861ccc1178c190fa211a406541bb86b201340dd8bcd032a04441e0841f08fa13f20ddcc7b0a0e029c02683a1038e03fc0dd8c1909660e9a0ddc04d03762c3c13b846902f6086213bc27718f6141c3e98b69014e41040e380ff009a06ec58783a1053a1d6c217840b1902352c14b429d84ee31ec28387d316d2029c8208deb248a31dc20f8edb052f31cc1878281841e31c213bc04d03762c3c63d86e51bd6491410ccc7703eb0eec63f41c782e631ec0a38c5d0dc61a9474c8b6902ba212c60c41bb81e2066402081288343051c07f417b9b8e2852083c0a70a0a104c37085f281ff00041f2806b07da2da205ac21704920994638409b8b0231fa026c0ed009a27a463d404d809a31d4000809b016a013c065cb0f25621a5c399906d18f2106c8dc91cb09f902d604d864118f6013463a800108d23f3c33b83af016a2c3c95886970d3a1cf43618771142a129463b850708fa31045e6818b0fa2071c0ab8c18813719040008c7d013618dc06580fd809e2c3a065cc7b18fa11a40268c7500520ecc0658c41021e121a065c5031f2a34ca04dc64118f6013463a80cb01363102065c11b021e2c3c5e683b308da287204dc04d18ea140c4328c771a9a31e404d87cd161d026e0268c7502222f3423683af143901360268c7b01fa31dc1d48a1d08de2f340878c410a0e2892026c46901fa31dc63d80b5161e01341f2901b1ab203fc62080010196026a07fc407075a2bfc3ad8deb0d361cac1bf404d81fa31dc1d680ed00020dc41a38c79009a490c5b48743125e01ac0ae86e71882051c60c817118b903f60768e2881f7013c09440cb82ae010c85440c588d211b41cb841f18f901de95886a10ec21a743b884a10bca11a403b40b58002013a057c111161d02b60878c4081572c0c34e86a10dce1d84055846b08de31f45e6810f1882141c3e9836515fd02ae80d804d1ab21dc463c84a10a0e14046208c7d0966026e60c810f0fa22f3203bcd4d18f1018695883e7067e40a434c405b925e2da2026c3ad008f398c581401982363102003c3ed0d6d000e1f4842e8003018400080031832001c5b4814d01f5001e0308003183200040568c41029203ea001c0610002051c29f4001800231f41408007188202c40018b69000231f40268077008e193463b801918f1013604a800118fa10240018b69000e31040588b0f016a31c402d806109d211a40268bcd168e31cc10e80fc80b700943bb86a500b50136000860518f9001e0008c7d02ee141404a81a3000231f40bb8505081213ac3704003800231f42048061012a02ac05780ad161e31c462080310a0a000c0038c7306620c3c10e890f0dc2041c2888806800f05dc5a3846909d21dfc37581a28007000463e80ad188214140578c7101562c3c2ea8095010a2f342f986e50dc21bac34d84130ec24ac404d8c77068631d4768854b1901000603085d5000605ec6208219000231d40038b0f256200a434b86990d9e1a940628c19009a3a640d081f516d101360268b6900c2000463a800701fe2c3c95886970e6641b463c834d0fc503160008c75000e2c3c95886970e6608ba026c00118ea05ec0038b0f25621a5c3998c41098606ea003c0cb02f63104030808101562da4003800118ea02ac5b480cb00c2000c0bd8c4104323a6435186cf009a2d1c6ee8bcd25123062026c0b3019605ec2ea804d018907d60578c71061e31cc5a38133017e2f32065c147000231d40658b0f1d96018c5b440cb828e000463a8061000605ec62082190baa025405980ab18e22da41f68e990d521ab437387610e0a32042fc8e6918e500060008c7a818b31c46208c73066221d2003c14b1dd63062000c0cb161e02ac5b480b318e20184001817b188208642ea80950102141c06281470296130c60c8c7925d2101414e82c105aa000400381f518dd03160658b0f01562da4030800302f6310410c8c5d0dd61d8413b80c5068a0d1c63b8c7907d22bfa13bc17b1882018400182190a0e032c58780ab1d562da210cc17502e631cc5a38bcc818b02ac5b4806100562e8c06288da819705ec02080cb025107e63e38c18819701840018081019609a4086417b82f631d4042808301021d3c5b480b1161e01842ea81f907d231e41a384b318321f140a68ba3018a008a0bdc081010602143a78b6907da02c410c400388d2000c63a817b161e4ac434b873d0d861ccc50a8c7708fa2f343e88c19045f12cc0ddd06d18f105ee0018c7508d2018404a8081015602c40bd8b69188231dc23e8c7b179a141c76f86a70d521b1c37387d10be630640a38eea82f7000c63a80ab16d200b41f68469142a1cfc3a586a5059d026e58785d516061bec5b480af1b41000e001840718ee102c34a400398f6000c04d80610c2e18740bd8489068a14b20bdc0b1188202ac5b4846900c2175414b847d18ee04445d1814f00561f9c63c83470fb6369a04dc00308d20184587809b188205ec5e6829708fa31dc80d86e70376)) (q (ReplayFast.packedGroup 6 0x2da2055c09b183231ec6f38d590d3a071c02592b118e90286690806a8137012c63a809b18fa086404d85110005026e019805d18ee012c63a8001083e0644259809318f2085c02b809b188205cc20280a722c1026e0258c75000613fc08d85f7161d01f60148d3280bb0dec025800300ba01f45e68111021e1a7c2e483c1013501f602e85bd0006136463d804b18ea0e941bd846f00fa28741fb83c102f6306408d8c3a80fb03c41bd800309e2122a02ec001003201ac5b48c7b009631d41d28019000613fc20380ff013a01042178b0f0eb604446f592451799012e00184cf009501361d48c7a8097012c63b8c7b0032000420383a9009a1d6c3ab869b00fa31e402e8b6916062c3c088811b179a31042378173020d01761f9806a809b012c63b804d00ba31ec1d48407000613fc0508b0f014610bc1f283768143012c63b8c7b0752101c00184ff0222046c5e68fd71882145c237828f02e6029c59e8679042e041c37090410492068202ecc7b0752101c00c8001068e31e403e875b00ba2c3c027811b06d23104035827715fd017600184ff0146017413b842e80fb31ec1d48019000613fc6f5869b248611ac237839918fa2f34587810f160631040508b68809b113c63b8c7b0752006400184ff0002013403e8b0f01561d6c34d876f18fe2c0c2538b690c8201ac1b784710b0102ae63d83a900ba02ac5b4407d98ee31ec1d4839900fa2872026c00309e243b4288404b809601e4587404b80962da4026807b07d21fbc63c407b98f60ed470e404b98f60064000806b07e60f9463c840500f22c3c05183b500ba1d6c3ac869b0e9601140258009041e082c1e68da1019a046203cc001264d01361a28c7b000202e406080c3179a30640bc804d16d20f0c06280f90d9a1d8407e805d803200040358c7b000613fc05183b5008d01361a283c301822f340618c1902f202e463d800309fe031407c86c71ab21b9434e87d31882046c58783b51605010600c800309fe03fc9588e351ac100660208c7500322da40b08c4102ba30640b8800309fe051c05381a30dca1a6c9588b0f0dc61b449448380808300645b481611882057460c817100a6051c00184ff014e068c37286eb0d361d840208c77006e101c6e1804d161e092c37d8435048e0a02026c04118ee101c00c8b6902c2310400184ff028e029c63d83a900b901060008041264e2c3a020c01916d20584620815d183205c400184ff028e029c0d186e50d36136c020805b0df6084c8c78f4b041e36841db8580808f0f941f981a7085d0066001814709fe006458780471882016c04b8b03016a1a7463e86e70aa5011e00c804718ea051c0018157035e06fc60c82d3017e05e458780970062014463f80790d86013407c8407080a11a463b8c79076e353203ccb0f0d2e2c0c02dc3b518f501360bc86c30d9e1e1c6e78131042e0bb413e82c1060231ca00cc0190006011c63a804d000231ec0a384ff0332144402d8c770752101c02ec38102e617cc23781070dc1016e1dc8e9d01f5013604c81b91881011e023809701320064587404798f601345e68047015e306400184ff07662c0c34e86e70fa602b2023c04d179a051c02d8c77074a0fb40168047015d016e0ab8c41005a051c00184ff00020fb402e86a30d521ccc37381a300f205dc0ba8c7d18e6107c25987cb0e8e31e47f69364809b00b40a3800309fe01342368c7d00b6055c62085f30dc61a9402e83eb0609016e60c80bf02f200b40a383ed09c901360a3804d0d523a62026c147000613fc6ac86e70fa217cc60c81571881011e58180971d91009637082450351000e63d80030a0e31040878bcd18f6000c2838c41004a31f403d8c75009a0e840bf8c7708de06ec1de8b0f203635643e88c19096631e46de804707ca016a0ddcbcd18f605fc02680030a0e0f14620417f809a01ec63a800318f6141c62081bb004a31f420f822f08d246e2001c07b18ea0134001810f179a05fc0ddc40701a105fe0128c7d000631ec0bf846908de31dc20f91b882ff000c0128c7d009a0e84000822f18ee06ec0bf817918e630640ab90a9095612cc1938c79042636f413bc3e916d108be0128c7d031601ec63a804d00020d141dc841f161e028c04982171df630640618022837731ec02683a11aba041c34b81bb142e2c3a0ddc11b000701ec63a804d00fa000a0d0d07b18e1041e39e86c306fe005c07c40039882029c0128c7d00f631d463d804d07422c3c07480a116d22c0c05a86a10ec2130c63c840500050286053800100d60f941f98c7900ae1014217875b0eb21a6c3a58d33009600241e6820f04163fb46388747014231ca05ac0a716061a6434e86a50dce3e443e98352804b01ec63a8c7b009a0e840128147016a2f340888b0f034231040bb923f1d3e041c372846b0d3631dc58183b716d2083c6d041a1816a0b4a083d23f0dce406c06840b598f601ec63a804d020e02d45874107804a051c03d8c75009a0e841dc8c77020e0062012cc7b00f631d402680251882043c5e681c7016b0e8405a80d1878631da05ac0a3030235742098eb0804b01ec63a804d004a0664094807d877a31fa012c177014e102463d8501009a0e840008111161e00c40d087d7085e179c1f2806b16d201440128b0300fa1a5c18680b501a106860bb80a70eb61d7435c869b0dce) (ReplayFast.packedGroup 6 0x31cc1158c7b18fa0664001801518ee00dc0ba800718f2015c00080a70a0e4a546e18761008f051c023806a802b0ee4036400b803231cc115817518f6001c63c805700062e8c22a804b161e0054005807916d201dc03ec3e7000e31e419f8003174600bc806407987d6036200ac00718f2015c63d801918e605d4115804b161e000c5d1801500ee2da404c83eb25721ac203bc3a11ff9005663d801918e6029c0038c7900ae05d4115804b161e0cfc0018ba308aa00bc6f786b11e021afc39c8df10dc20d8c1f283eb16d241d40a380ad1d1231c400a820914ee31ba025c0310766027c6d4807c803331ec63e80031746000407e850716d21d1c6408019161e009c97a85e90501006607e8b6918f6141c0538c7d0332001c63c8003174601c40258c77003231d41f3807900ed006663f83bd003101de1f3923c803303f400c404b80021d1c6408197000e31e420f804b01261e7c10b823118de31c41a185e90ebe19743be8c750b8e0d141dc8eae80e331ec00183a1075e0ea463a8c7700db3a74092404b800e00046a581970f3e3fb200ccffd16d1005e58792b10d2e1ccc83640078006001c5b4806d00ee005c63a83f30772036a00bc019028e01b40388c19009631f40be8003174602f463d8e890d761b0c9248bcd0b2a005a00cc077000e2da4036804b18fa01c460c8c7b00062e8c000806b07e64a4463a83af0a02115405084a1094e11a4236864100322f3437e811502923102050c003174602f43b6876b1b661b0c7449249029202d203bc00716d2012c63e8c7b00062e8c0008c7708d601dc03583e507e631d450a92b5247901de0258c7d18f631dc0018ba300e2306405e800716d2051c05080c518e901b60258c7d079201da025c003174601c460c80bd000e2da463d806d07ca0fcc63a80b9161e4ac405186990d7a1cdc0a4923d188231dc093847d0096032a05cc06d000e2da41f98c7507ca31ec0018ba3015631dc91e87350e721cf43ad924515fe02d600b8bcc815700043de8c7e80db02ac63a8003174601c460c80bd000e2da463d800100d6051c74486bb0d9e02d4620813300da05e435e8bcd022a2c3a05ac003174631ec0388c19017a05c42ca40ab800e03145b4407f84e63cb2038c071017101e639c875b15fd01c60038b6918f6000c5d1850100f201fc0ac8c4102ee01c405381a30dca1b1c9248bcd012f0324011407f80f2001c5b483c900ee31ec28084e300062e8c83a83f307ea31d49488455112a144479a87af022a21dc44e8855179a093407f8c7118fe425c63b4079800e2da41e4807718f614042048003174600040a3907507ca0fcc63a802f08aa0ebc03c842f0eb637ac36387390ede286c924836306ce129c63b8bcd0676016420c8eef00fe1f7c4d54079800e2da4054828080ef2c3c051807680e3140c0018ba306760d1c1a68c7518ee11541d2846b00e1001e0018ba3000e03e4620400780062e8c03c8c19029a001a03cc3c900f2025c05c4079815601e463a841918f6000c5d1800707da053460c8115179a02e404e840908da02d2095c34d083235346af84b3090d03fe9248d5b143502ae63b8c7b00062e8c003814d183204545e684b318fa14042038181015503f60018ba301f3053c0034097961e025c03bcc7b18f2000c5d18b0f004e00041da85010812011434b869d0d421cf436187490ee21d84924842f179a0f9407e80ff18ea115450d84a118ee11a4879807724de160c1e385350a9603e46408093042e499a07ec7750812140463c841901f903fe63d8b0f076a10240018ba3004e011434b86c324922f34018800101f2024c10b8de9183203243f740fd98ee11ac27340f980062e8c0c3818d03f23102078ce630089001e0788007000234dc63f40f1961e016c3e240db868e36aa00bc1151881001e63a8007075e31ea003cc7500062e8c63d8e990d4e1afc04e84551d12005c00340c580020fcc0358347174102e62598c7c816b01440018ba3000202ec0c0874123ea085c36288410d4a416c62040af88fa3532056c0a51cd102ae05d8473208e3a8a050ca1b22963a2204dc46b18f5006663f8e47003101ee1f2837080bb0d141e18397083e100c6a68c79161e028c0018ba3004e13fc0008c7b0a220ed402286a10ec210bc1f283e9037201ac5b4404180062e8c0ca818b03222f346208c19029217ca00cc003174631d40178c7b08aa0ebc00c8bcd01760174620851102e616540a48041183101760018ba300322f3405d8c7518f6017458792b10d3236cc06d405d83ea00645e68c7518f60ebc0018ba308aa35345038c7908da0f9c63e89ff0a1639fa00cc019022a012e63a8c7b075e000c5d1845509fe000458792b100ee1a841e387610bca31e41a6841924de39dc2a58c8108160d0c6b08c7107ca08b495783e2803331d463d83af00062e8c22a802f0a22006426d8167008312cc8078c78803314446208c7518f60ebc0018ba308aa04ac00c81f5110100660018ba30002053c0a48b69183201ac26784b31cfd000e0258c7500ba31dc0018bcd02222c3c0208409080a31f463c810f08fa0d3416c870c8007026c60c817900f6310402e8c77009631d400c800309fe000407f80a701422da4016814b1d59028603584d91cfe0d34392407b809631d400c8003000202ac63e850d01fe046c587807b0142)))) (q (q (q (ReplayFast.packedGroup 6 0x36677a8f5f01b20dac08b802282670a4407241318ee61b02085c1d314ad03fe8a28aba81fb358c3aa87dc81f318d432740f18c46393206dc5b11291036621f871311b9034624e8632819b09a416b8c131f8e050c2b540cb89922502064c44b0665031613e8064817b0acc37740b98cda209a05bc447047502d62938252815b132439340ab90f2470a053c2b319c5027e33c809e814309ac339809f827e174c444409b8562121204cc2ff243d025e12c88aa80f7079c02340798a3a217203bc7ff025d01c6616883718b101b66108b1680cf1fa416b40618fe619e403c806109a601c4033814100da01ec03b84b112f21e040a18f9d0b7209ac0118f0f17fa1d1c2fd8dc90af901ee0308071041e01ea03ec9fd158e067445f407b80da108c03084d30b72024403c8077096219ec7ce85fb0286008c4428dc9234a15f203cc061041601c203bc8331865018603083db00da12bc1eb83d30966134c139880b24060b743cf878100ce45dc3f9867b0cf2209403b8edb0c7e042c13880b70a5209e4006910a80ef19e41399203101619ec41291b91cea18fc29484151d5101b603684d3096e112c55b802280e316e482e406d89a62adc030c3d7004501360cf80a90635011e0e98000808316b402089690b5a2a9c02685ad008e0184331893d0bfd01862d68a8a809b01042d385ad0cca01347f8909305b20384569853d07f101364b2894512a62494463805b09220c1a020c5ad04fa0104008805b009a16b44f9862d0c861f0c39885ad0cca0176700890280b70b94788930a809b16b44c9404184b616b4023862d0b4e179c3318a8b15a62a9c45b843b00860ae47e880410705011e5e389d680830d6406a827b0c3a186c1ec87f6806f25c44b585c112dd00c6103857e80332c8c0f58ca4802f079c00040158572002e01087f6800f1c9413d400391e622cc4a740018016000400183c318e9000e63d800b0742000c5d18015161e009c0038c7908aa0182005c00718f2002c63a8015002d002e0018ba3002a2c3c0138001001631041a2803108d20e5c89880910806107c6408c7d18f60ed4280801925ea179c2f481b70ad231c2018c047006e00c40038c79000231fc0668c8108220d1400a8b0f18f60ed40208c7d0a02280400c8d8300f5010600a80370002000c0204047806e005458780a3000e31e40008c7f019a320420880031746009c1f28c7b076a01143508761085e140463e804188fa049a01bc015161e016c50e4031800231fc0018031002a017400040319fb6391a00ac0ab000300540008c77001631040038c7900062e8c08a8b0f0496009c05180f0802b31dc63d80010016310400a8115161e0eb40038c7900062e8c01380a3008a1a5c399803116d2157c1f28b2c806331dc0038c7907d22cb200cc00b1882001c63c80031746009c05180450d421d8421783e507d2157c5b4401588d2002c6208001030e00540868021174100560018d9a800331dc5e6801500322f340038c7918ee000402692428003000c5d180bb000e31e41a0840d00021cfc3a1874b1ab20f3495e8ea30fa24acc13e8c7d183231cc3a38dfb1fd900665e683e5000e31e40058c4107d22da42af87d5028e30640bc8003174602ec713817900062e8c63b91f5002b11bc63d400b8002002c0bb80fd014e14145b4803107ca01ac0a381a30dca005401b8c7500620f9400c834506e500c607e8b690032010401884ec8083002c28280a7000e31e4207817700ae000c5d180411bde370c36381491832005401b8c750016000c5d18345012e01b45e64041806e31d400c8041179a011c00a80711902087c03b8c70802b31dc026800718f20d0400a4071868a395c898863b0aaa11e440d404781fa2da40058505014e05dc0038c790dca1d6c0d48d4104920a02020c2170016141405381770002010463880710bce01dc64080470d8e1b946dd81a8808f000c5d180bb006e31d400c8047001501de07e8b69044a0824637407180062e8c0058505014e001c63c840f08661d6c363806da49231ea020c003174602ec01b8c750032002c28280a7000e31e4207817700ae23bc640804108661d6c3638047a43a3a8c234897f18ed01060018ba3017600dc63a800b0a0a029c0bb824918fe06a406686e518ee1b1c7514037803203f45b4800b0a0a001c63c85f709d900660058505014e001c63c840f00062e8c1d0801918ea00bc19f83e7085e1d6c39c923b18f5006606883a101fa2da40058505014e05dc0038c7900020d0400c8c7518f611ac2b087431bd61b9c3ad804718b900660038c790682002c28280a7081e0f9c217875b002b00546f58560802b026c005c00718f2101463e819900e2002c640801918e605d463d8c7d000e31e402b80031746000400a8b0f004e027c699806d0d3a088c37388450a0e010200ac00b190200646398c7d0332000c00080a7002a01dc11180791089005663d8c7d0332001c63c8003174600dc63b801518ea115403e4079832a049203bcc7d00163204211801918e605d463d800718f2015c0018ba300021e1c3708077029230640c88093046631c41878507035101de0ba800718f2015c3c386e118b9002e00580fd16d101b6018806c801731f40cc8071003231cc1158175000e31e402b80031746002c5878031004e027c036cda91a65002e0058c750032) (ReplayFast.packedGroup 6 0x146406804900a601443dc878b0f2e055c426867b00861664421812f1e0e0ab492684fb02aa16cc03b901f09ea04fc1058bbf16b10556024812f102a16c40aa417980ae01442d88f4082af20340ab8049025e210a0abc7b90f16210c2d6815584d23dbc29788470a321bb2066c63d2376235c01140a1a0723d4c783404990a201240ab81550fc2200440682e302f220f4786819d01421b743fd872f0c720ac418a82e5019a421a0bcc0490fc2055c40682e310a2015c02a8675099e17242a8881d1086212426690a681431fc40ab880d04fa01243f082e302aa200442884c71e1a067436f86dd0e5e2c4442686730b7602840308d7d1092207441486590b56234a0aac0490fc20b04428804902fe0554268883d0cea17242a888dc82ab05fc0bc82df10a2014c028883d1052133c26581810e361b740aa81991d2d0606428817900a6119454f87fa82ff05e416f885100a60144786819d0db21b7439787fb14fe1fc43398b11109905f63c487fa82f3055c40641698c4642ca0b0c4d504d2040c4198023233a400c142404990a2055c197804882bb014402b805516e20244211841f0e06211c5c481e516d501260b0805300a2015426a815d027a0b6c2a6816916ae07f40248c150fea0f746a940498092305a0aeca8102ba058402b805501ca05e440688011086212416f90a682f316f41ed8fe082bb20f426a92c902b904de2db813b053604dc32382ee82c305842dd925682c301a441e815d903a10ac4264157808e2142078d09305ea2b344a188b905b21e2429e8a910b162b6a075c3fd05b1034645c865b09fe131c170815d01d627d45e290e30b322b7200ec641025e016432f806501e20074068843f1c5e49cc0ab81fb084e007402c8d7f087e38bc06885b106b244cc7d140d180b2007407880650cbe04bc320843f1c5e49cc0ab80d103f5055e3f780f7840216dc39186090552167a068c05901e2007409780651afe197c21f8e2f01ee127c93985b70fde0a6c2cd85a10b7e07cc0ab81df139203444c58d731275034600e805909be197c2a8812f0c8203420abc9bf130a35cc49a40f7803a01946bf91330c8a1efc3c98a45126e03dc2a088e281ef04bc02c865f003a019432084df0aa22934068c6190cfd0076032801d14aa019400e8a8301e245a4072865f0b622084068852b143e0f4407b401d803a10f40788065140a007424d892906be192430687b90f1614c200ec01d01e2019432f8059025e055c4ff893302f2058408e88e082f3127c03289330cbe28ec0bc842d147d05e61e88a5310e6260a0abc15701e2197c29580f702f20f4450641578b62127c1ae84630c9100760788065025e00740ab89bd084e26ca0abc065025e10f44e4401d81e204bc32089b701ca01944e0801d150616c431940f181e205f40bf8065025e2724097815713b105fe097804d01e2019402c89bf1502276c21e89ca81e303c40beca8100b105d616f8d1d244231243d241578c5613ba078c04d01e20394032862105e619143dc876302ae110c0ba865b21a224fc5218a490fca10ec27b417580ca197c02c812f02e905860b8898282af197c02c812f0b62034c704836102fd03c6032865f00b204bc16f82f30c8a1ee407880db02c103c616f8174809b0134078815702fa258c21e894e82fb16c4097865f00b218b432287b902fa0b7c4a4816082fb197c09780590c5a03942d8817d1c1205fe0b88b0882fb039430141798b6244320b0c1711331055e6c1805881e301646c1804d025e055c4f5404d825e01944e480591b060584097865f0b06019402c80e502f244ec49f8a6122061ee43db87c30e1e1cc40ba87170cb60b7c173922125263474078804d03aa0c4a0bdc26b0de505e6320812f0cbe1e8c33f865f0b6e407c02c4175931e05c613586f082c3019452a415d8f1201620abc43d13b102762ad839e80bf02741f481f700bd04fe2dd825f079e4272076d19915f1032e6d084dd11bd01ee194860d0195011e15d86770cae011c2ba8042808f1aac33b815701da04fc7e7804712063e9c3c8876905220582023c325056a079c076807b008e258a03dc325056a079c076815d0cee0c9415a815701da04fc7e78fa70f2201ec3b489571eda0a444a7416191ee23f47b688f282bb25a4023890282af055c076813f02ba0a4456b851b02c2089c54b88610a5d057656b815d02ae03b409f86770ca6184c30b8615064a146c14886ab04020b5c22482f700de169429787910ed205c4541843b015a29420b8cf6d152d057656b829101da146c33b865302ae04fc31382b502ba05863558ac482bb188c4b889af152e196c133861082af03b433b83251f9e0ad44aa81e7008e242a0a6c46d17d903b633b86530c2e09ec0a6832501da2a420a6c677064a3f3c5548677064a195c09f80430aea194c30a8613029a055a0acc36122ae032a0abc43b15ba2b3455f85ad02ae1e443b480cb0fda29820abc53320720d8456d8e3b14c105367b687670f1e2b7456685ad0a6640e41b08adb0892298209fc6770ca6185c6ff40f581ea160206cc291105a264c09f8aab13260534008909301b220ac5db88a8829f0da416c414d8d56052e1488b008283424c00840d982660364849874d002104fe3158fa481b303641488bf881b30a4406c862b0922266c54940d981b2045e45484cb14f1)) (q (ReplayFast.packedGroup 6 0x487c10080990e8e0ada077c9010c89034e32080f500b200740c381550b02019448a80ef06f2067c0dc80e91de6318c299820f0f1e32ac3df83110c8a034c3168bb4833f1174007418d8b5a21c20c3c0f500b22a0400780f50086276424e816700ca0fc44e441678c5a249a077c0f500b203bc07a801d00b2136c6c081b902ce12c428840f581ea010c540818081eb010c4f98187008600440c080e912d2016c0b88831060606647ba837915161904007849d14be0d6c67980f510e6269a0c3c2df008600440c08171134d060602e896882ff336c28f91c116f60fa448e415f8506003a09fc25f15a21ffc10087011e1e2e540af826b1169033633d889a818306642f6407186be003a020c07101821d1415a886314b21e241c58041044d030600a802300e20bd459c813e80e30ab492680710a460a6c0608af680e300542d280710cf61e0c12f8b35017242d2038c5a5019a15ac3d5800500460ff41348ff5055a1ffc5df82fb056a4934037886d0af2082c1038da1023601c43c488d50dfa338a066c2ad249a0a24066817f05160a8419180c104ae0e420bfcb6f0535033692685230c7a033453885a1021e081c3d8413f855a228409f8a58823b3c44100919900ea2be204fc05913e5017613e805913e605fc13e8059154222dc0c08a5f099a09f402e853504fa0044316805b1206079c78c811d03a600040ce89a704ea027c55c405d80222b5c6d688af00b9060613e805915420044316818115ae19143e1873100bb016c02e418184fa016445b8aa10c5a004402d8f19033a11c455c417f8c5a09f402c86450f861cc4008817f1542016c189417f8c5a09f402c86450f721c5c0088903159a093456b8a5307a207cc68e89a682fb14d44b489030013074c00441798b7609ac16e878304be08540af8061057204fa0bbd167000905ce4eb887c822f2b4c2e08ad681bf2b2406f8aca810f13542de806907ae0da41ff400f801e045c0438675057a194c31a8a2a82672f8c6094087800a010c04340c784d6031c6c44087937605dc08b86351ae204cc5148623010e237c4988a2502ee045c31a8a31049a16b4695898104d61e54754842b204e2812043ca2502ee220c514819d02e6131c46f81170c6a021c0bc816996221cc40b441799ae228c20bbc00f145505ce1718172801f14d400288df1262074c002800f022d05ce02189ba827304e414d4117800a28cc3fe8a33022e00142954117946616cc002811681130874054808882bb09641c341179452045c00e412b893a04aa0abc34b10bd0556002865f0b66001408bd18f00b1044e324822101b2044c322862b155e055484982d9022e2a9c29e85ad159e20420aac6490442036432286290c562aa4291862704d227da095c49f1505044e08986490c8a18a4315812b01b22aa401f8004829709bc17e81e1055504ae09a81138c92052c3c486490c8a18a432089e9082a2f12024c04911dd012e024804a820f012458340e380921d02059c0490cdd02260248e42800b0abc00280890afa001407182690c7a02ca071c089000a09a413d857d221203042b5408984d218e413d8089054e030400284850ad615ea044c00504d218e404486730af602ce2a3883a811318e43294005855e09a413d80e10f12038c31e8089016628c41f788df008600146718b211d52041c651824d1372208c7fa89b4820f083c5bf81131c39038e05983ef21260abc044925b0f121c7c2bb82d90a7a0322059c0890166496c1f782af0f12338c50485630e3d02ce157826904f603842b54089855e02cc0448283016602241348043009e00340718d9b022244242be801281c709a431c81ab054e3a4408891fa816702cc31c863d055e15f400282af01121102059c26906960b62044c089068a0b62044c2d906a20d3c0108269055e3b647fa80890c720e74042804f0afa1372003c61b0a4a001a057c4d51b3902862238389219d02762f88eda80eb00c41814033840e3c3a016c66d0cad00968b586ae801f0af400b40098572005a002cffd009e021404a80b30162328c012800f0222012462c8beb02e600cc671850716fe0014038812b19ba10141f480090dc61d64358904104923502004c74b0d4a0f2c0048d1e800b05cc75585f3000a00b43728ccf0d8e393c11a400f809e00940588c591ffa2eb4007812516fe2eb477c86a90dce338c2838c5d02ee339c74e80af199e0ebc433402599ae013c20380b118b202cc65180951ffa338c28383a911be01d40888beb08de0a3c0b98107004901d662c850719462dfc5d6800f1df21aa435686e70ec206941268b3c80af2acc47c81d312b1015610088a71e59014e3128ea680a30cb44ba4049809201443dc80530c8a18a4423862b05e220d2029c04900a21ee40aa405180a2015413580a11e5a050c02991fb0142080413592ed1e2216dc3468239047e076c6be4053814214f4071405180aa200438b805100a611940be405582ae207405085b700a20c34024864107b60b1c3f9883324ca3cac0c8817916723bbc49c80550cfe07b450881d909fa0cac0ae820b0b3d01560508f2b07b601d402b80551e8a2c9c286809d1a92082c6498bd3191e0a3c6214179922e02820abc8430ea605e441440a1909202844214155a5361fea028c84300a22034024812f04d202844248645220618ac423896d1069) (ReplayFast.packedGroup 6 0x4429185b70b360f7c1f086b503fe190426a901f0cfe06f429b809300c625d2028c0110a4616dc2cd83df07c2005435a927103fe0c0c006930b01ea00742b2856d0ae20e3c1dd83b71dea2f6432287c30e62014402c81bd0a2212bc3f1854e80b3003402e809f10d638044b34051801a275c1038680802b09a400a8010809b07741009106802b148c376401180a2007400688b700b201a454584cb009a0364553862b0c861ee43b18f6901aa3fc400882b9002a00ec0e286ca809b014400e8059026a00740288059002219f400680f5009a163c15c801500761fdc3e7847702fa0e2412e8acc80d3014400e805900cb135c0cf40598522003445b8ab9098e2b4c3108a8b093619243dc805914be277c96385cd1542269c135849b0c921efc3c987b90ec6003456980150572172c06a84591eda10e4553881f009a02f4566909d12d2045c2904059801a2ae4545849b0c920f940cf83a1001a2ae441f88b70c821fcc02c867f13e6179c04440598fe619ec08540518282003402c8ad7001a1d3455c819f00a210ac52f405189aa01a496c81ab010e014202cd093019a004200ec903001b003421f800d003a360402c401d8f120036035800d00b20074831806514d601ac032800d025e01dc062891c80ef16b4035800d00b2197c2c1812f00ca24fc31686450f721edc3e1878b0e2e1c3c3988171131e3dbc0ba406b801a016432f812f02e20034097807b00d6132430182df02ce01dc322406b80f6003409789d905be196c2d88059003a418c31080ef0f721e744a7806b152d01ee006807b014e244a03dc00d00ee1914316891880ef036c3dc400d82261ee43c58763019204dc09580d100ee04ec06481130f72019448a898f001a0c844348559112101de06481130f721d8c3c5807b00ee04ec08987b90f1601940a59039041a3ddc4c6414b80ca044c3dc878b01a2032403b8a590ec640e4297860d02960484527849b02a901de09d80c902261ee4032807701b6263a0aac6e908b104ee06481130f721d8c3c5813b02aa01ee374807a82ab04ac2db813b0296032408987b90ec60194310924d21260e2c06a80411ed2221a0a5c4c11e0a039209dc65b01a2044c3dc80650c42245400682df0f3a424c5cd400d81a2032403289fb13920954006882a826f24f403d412b80ca032408987b90f1640e408987b90f1608f453340c980ca290c84980d100ca063408987b90f16188419090390a5e3dbc28c812b026e125c3ce8a8317ba22340648812826f0194134812b01a2063408987b90f1614bc28c8f6f0dda2262095c0d100ca063408987b90f1614bc28c8f6f086203c2068c1130f7618840688321212604ac09b85b1185203944a68682826f04ac0328a428257424c08987b90f1640e40688065047a067c1d085e702261ee43b189c91032299c5cd88910112295401f8ff124b603547b48a4881130b8c3e187310f821e1424d819d241e0c5418d840903060222068c12b0cf6097c18685bb02261ee43c58911249a0ab43a2928f05120c9c0b181a700822a0c7b780d1133104ae33d825f0b76044c3dc87630f1649341568745251e035414483270982058c7b4804107163dbc55440998b7a0f44100809902aa0afc44f83d50ba21092091c0870396008a032c06505b2067c2de8dc882171fcc0c2867e81a7092417440c584fa0164074827d003a016426d865f0a9206e45d8930f027604dc01140a7a5361ee413e8059018a263c54080db133101ae13e80110ab201ac13e8011014e2ecc31687190d65029e4cc84c9131e01944d3406b8c5a19143e1873104fa019400885590cce01ac26488eb1892263a035c8f318922662006c04d02120abc161800d02510136035813501a635fc03581090c7e042c026910b0296048c0959024809b042c0698d7f00d601340ae82c301a635fc0358109052a06b405385451fe906b6084812282bb06b4084913f12c2048c0ae41ad85f630fa026c06b009a23d48db831c82bb007c095d00719c5042e157806a81a7496c035c04d00d6071402c818080d735fc026805915720664026812b013e070415c815d00b22a2c316849b1ace138c02c80d30c821114882801700d6134c3498c2480d701ac5bd81ad021623920d6c3e907da336c666834706ed057602c8968825701641868180809b19040d681b9036a06dc8498011009a04ac2da851303a2057441c404d81a601344f9412b836e424c06981b9009a00446c18199035e094431681bb1c1a04aa0ddc01105be05c451c89a2835f06dc84980d3037201340088199260e1f0c398812b05be016c0b8831906062ae44c488cf04863304215811f134a1a043d181e68257016c18a41238256048c00741a9891e003a0b0c26b0352018402a888e8117135409e8e8308ce0b2404581fd02c213cc0de91b105fd06ae0218087174106a643182c709f1069e285887e834b188c6ca416b969e0612060c0c100d213844fe80e9212605ac4b9812d0e2a291c4d8407d93fa243445f82e30fe60b1c1ed89b11672069403e867f03da24b45588adf0c5e0b644b991e904ce0e120d2c2c7136227f417185bd114a349c0e482d912e5061600a82b900861fdc1fc8369085101ce0398b3916f901ce03982f9030a00cc3d841a3850e0f0400741a187460b620cfc00501a5019e1018066830f40e457241558b6e))) (q (q (ReplayFast.packedGroup 6 0x96c008401580ca0184008c01100ca014400a803f00ce0044026801d05c6189400a809700fa02f443487090df21ca43d48765005600840348b1103360174172831d1622093400a809700fa034c02d843b007a116c2f5840b009607c2010c2e3004100ae04f80219c0201a200ec015012e01f4010862505c602f44348729127a027c7008315008200740a480988037006c3d940218022013200dc78f01b2002200ad093002a040c02e401580ce0154060802b01ca0b7c160809f002203a45d8812d08ca1c5c39483130042132400a80cd003500ae160809f09aa03a403e833d05be196c04c912f1c3d0046015805d0012014400886251852039401580bd00fa014c03b811d0f9237cc033806309a601541ed807f08c901de008800500f20b7c044814f00ed01e602980110c4a30a4072802b017a01f43d9878f0b76018c1ed8d69125a0d6481a80d080a70044312807d00a60d6403c80630b76134c1fb83d705b1022601580c505be409c03b4079805602f404f8c2900c6409c05c40539852039403e811d00f100460048089002200ac05e807d06c2019c16f860700a61e3c38e903501a2294c0f981a11a3a0152044c06700120b7c87e407d80fa018c2d8800880fb022403080090b520044060807c811301942d6800880ff04b433081170979017e0078b2080b316f482e402b809a30a4004808b002214742d4808900fe188c0818097007e019c09180590cd21b7c7878c1303e604b40a180230f3624ac599833b0056017a045c08b009b0484095804d1b3609bc7968201224a16dc0618112809b0484095826f1e5a050c137921f051a0a6c026412b825646640818121040216dc0978af9057e1f6c01181431e5904be09082010afd04ae78881218206002404481210f1a0362091c03f05c6019a090c09700ca00fc0d2806680f300440448078823f021457880fa823b0b7c0334117889a008a089c29b00de18f40264103827a044c26d826b1826040c16e802303fa112c25e84b907ba065c0de91b10125044e089813d00d601fc6094113969e018a035c06508560162010c06b00ee093401040a78af219f42678551014e176c19a410b889612f201dc0d5249a172c228803b05723dcc0c98fe8808b0e8402240878742021a03dc3a100f503de1d0837e801f0eac00740f5875a003a077c3b1001d03b61d9800e81d70ed400740df8926003a06dc499001d034e16f80d2815316c40ac405f880a017a024c0a90091033616f8c488093102c02440998cb61d4204bc291007e132c028408b80fe3c42009c3bf0026003a03fc0cd0116037c03085bb01b63d7c15f80eb013203dc03f8097110901fe1f980232522030c03f40eb8b7609847bf40db81161e2403085bb02e20472045c0610116037c61482e5067a09ac16e8061114e036c04480b881cf15fc07640df84020336008865918520b9403080090c4616a404580b980b2019c18b803e80c3010c12f867b00c2004405c8395019a062478b40cd80c2004405c839503620cda05cc0610022180412f867b0b7617f404280b880c303348b980df011e097c3ec867b0b7617f4211806108bd037e4a3825f0cf616ec2fe858323de10da066d0b5128e160c12f867b0b7e033411f80e706720b3415680090616037c0bc40e7801216fc2dd825f036e070457c80df83e61632066c583128e401414483370cf616ec12f8583128e16fc00480cd0122108406f8af903e6047c3cc40df8ce205940ad8fdd23f20812066c25f0b7603345c7400980122b6206dc00902c1030600480c080fb002403e40d98012061a068c00915bd03260048864818b002442d40bd801221ea053c00903ad027e00491e8811300248a140878012128a03dc009094901de00489c680d70024534406980122432033c00913f901960048ae680c70024536405d801226c202dc009156101660048ac680ab00244b9405180122a62020c00911a100fe00488be80430024474401d8012232a00dc00911e100560048a9480230024572400d822e037a004c01d001a005456691030f6e1c3c00d89a700120044849896903a618c400b82b900b5006e01080090022006c09f81708037004410085b7001200fc8d4826b1e5a006c09c88fe807f0044010817100110086849800980420104004803f001a00442db86410cfe19c400a857909a20abc92d817319c5010601080150c8215e4006800900ca04d4157899319c500fe00885b7002200243ff800d007e044c3dc804100aa3d9c445805080ab003408987b9224601460068621116e17344d340218012044c3dc8011001a18842d980210ffe01043c188b70d22269a010cc29001209a4008805500120abc008802109021002010c0091b3609a400885b3002a0074006864100a20084293914d08960f84347828b02e607fc10380590542366487284be80b304448f9405185b2002201fc19f001203ac008401b8122019a004c015003a00344b48acd0012017200ac011002a080429181ee802b004400a89170035005600885b7007e0484006801501ea093c56b8a5f08562ae201fc011001a005407a803f0246006a01fc015001a4c2c008803f0b7e173c00e800d15ae269c4f98dad05be0a4a01fc00d002a004407a85230d6a07cc028863b00b200fc031805d01ce275c5bb89a680c700344b44059802a014430a800d0302) (ReplayFast.packedGroup 6 0x15cc98681e70aea0094934803907121fda012c009001a15cc98691d5002e074c2ba80248043002400680130ae64c342ba91d50006167414892e7091a079c00081d30042009664f8927049a25c2010c00d261a47540f3800103a6084493487f70072339405a803680270024006926125ca000c2ce829125ce1234671400d8012001c88891fb05ca304c0618f0f004649c40f9826b000600cc10080130cda00942b9864b0bb6205c7ad803f008200040e9827f157e01242c9800d016e147c2468aa8801b00240039111004a15cc1728f0f040247ec93880330bb600fc00181f31826030c13580130c96205c106820b004619b40ab80ab0082000413f8049001a074c5ae8a59004200ec7b5914f0a32250c25a4049800200640888bec808300c4481858d121100fe0048007004a15cc1728f0f040244440f9803f006223242c688c6807f00241728f0f23f600941008007222215cc2ed803324e200040208111007d010600482e51e1e49c400080250402001c88885730bb600cc01f800923f60b9460980c31e1e008c1358013004a192c05b866d102e3d6c106820b02ae008401992710006046c437817f126629242468936804b00241728013004247ec78782010066001c888927118260b049308d431ef6176c9568bcf119a36846518ceb19ba046c20880b318b1008600491fb000e304c061802304d60d543f7834d0c960efa009c00905ca3c3c8fd820d000e304c06180230ca6195c338801307760ef42568566802700241728c13000e3c3c32b8fcf1ef60834338829104d61c8407c8201041600cc8889271000612b400e80131c8e2c2c012802105ca3c3c10085db006649c4000803f806e0062012c5db05ca147c30f8be50596060c01280011fd6006428083e90091004e00482e51e1e08343388c13095a08040018007222200747e78f7b04d61c8407c820b24e2004c28f82cb004a000443781d30a022932012c5db0062053447b401385ca3c3c10580128043231446488f71206230401288c2802721bc49f4003801219d400182e500263c3c10692da8027002400986ab000600848c5930d23aa079c00081d32616146c84a92e50cea194c30b8d2104f6035426b92e7087602b449f40218012000c00986ab000e4254972800b05221f74973863503520df458f8cd3232e03bc666400380121aac00990950fba18d4001800700160c0c010400380121f7430b8003099e3a5c08d8d86800700240019111007e002433a84cf1d2e070c0d980130fba18d40f387f70aa219c41ee85db04220834120403f8012000c3ee86171ed618540099095099e3a5c0d981c3097a12dc7bd84f3024e2484049803d83fa3c3a001c0090d56444400987dd0c6a079c30b8f6b0c260a4433a8075060617c47438d8901aa133c3388e970b4a08340cc811b240e04b428784b30b46000400180190232164c00688bb099600f429987910dba054c17189f8807b002433a83611a42299a001c00900261aac3ee863503ce13fc33a82910c2e3dac88885f11d0e0c0c6c484cf0ce23a5c08d820d240e143c25986130b4600044858b510062000c59185f719bd000e5978903000621642658d50806314ec482402b9c8e32f2010cb170037330407a80ed197a465c65d40158192330a009ca9f0011002e00a8ffd001602bc027400b809e002400982911ffa001c04180810162002c31b8fcf0cda114c00d80210056044492a90251db21fda015c009212a18dc002870704f6078c24187e3072600aa00dc009000e020422986f5212a18dc0588ffd0086021404180051cfa11140f1801b204a044413d861b0fc619842f090eb005600c49738b5f01b62c12018c0050086001c18186f6805700140218007060616745ad88570001006e1a687e31aad002e00480b1001628442678e96801702c404082911ffa001402180070606144400581111ec200842ce801b1a9a03ca010c0050086001c18188ad25ce2d7c06d8b410a0a315200dc0050086001c181859d05322d8c451400b81620204002812500160432009c0091ac64984009801b0c3a185c328866d009e02045088eeb0971006e6c38008802700249308d63000e038402792d50caa0204508866d0c2a051425c40078012001c00d8021057a47ec0158ffd009e0384009900100b10086004800725ba002400d8007057a0084148802b009e284496a8655002619b430a8f4f096d00ae00482bd0036001c02f8cd6804300240038d628037002415e8009000e4984004826b23f6001c021800502f6006c31a839d232e021402780310195006e76c839b0bde44c40478b8516e5001e0048005000e0af401e4007800e133c00482bd01fa19d48224007801209ac15e8d8701c2364c1488043000a05ec0158b7504021c9400d86531d5202dc2c286730af6001c875815f1f02013a00dc00904d60af400280431b2600ac5ba8201041a008430a86130c6a192c69d811f003500f601d86f5018e15ea01dd1fb0222043c7bd81328057020c47a80fa8043010c00280308037161c2fe4015857a00261488008802302346c6400980a2006c03180150012179c0358011008600542f3803b014e02a421d8bdf00b5006e19e801a803b134c0a1802306d239fa00dc01d003600440b5807309a60f6c15c87f708a6042a00dc03f012e00440b5805d05c202f403e801a803b)) (q (ReplayFast.packedGroup 6 0x26c2ed800b002600347e387ab1f8605b46458cbf198e09342c489f8802f001c148800d0012026c5aa801302a2424c4fd88bd044e0c5a007c009000e0014930857324b5002e004800704d23dac0048007052215bc00b800f0136242c009800d0fee002c48185ad0042007c46c40218b8a14f45a8401f965e387a00ec00902ee001a00bc00f000e001400180e5098e131492c8f5f10a5003e00188fc801723640ce8858800f002400391110012003c003800b003a0a4400b91650bba46642f883090606362c13285e323f609ac976872501422aa401382010062006e00180ff0b26123464f89f5049a2b72007c009000e4444007800b003e2aa400d801d001a008c00b8291198200842468c9713b2093454740238012003c005801f003600740f48001006a000c4ad81cd039e011c0018abd001a27941268c9724d217642eb82650ad2081c66384fd012a3144645840b228a1cec661401f8036007400781e90002001c0058003157e002413192611af20034010806d07761bdc08a811b003e361a010c00d0ad21bda00dc00f00162412003c00d000e0092005c00d0a6a00840058007162e006c01080070a6a0034662857b0dea0022010c009003a14d40f48001001a00842348d7924c2098c0118d8b00523d5c663922d04520e341dd8ed108fa024c58b8cbb17c20254958840b1df61a5c6138733096641b465f40298a6a0034047816f032206540c585d90bc6309c5f08c51192e331c05f80a50436102c0714023801200846bc8637003a028401185dd0606351c4044023801214d4010802324c23f3c6bf801d03d200040068003198e33049168cc3071a0eec7688417162e32ec01485011506015c1b088ed00da074c107831f126d008e00482630c6e00742f1838d088a120a010c0090a6a00740068021008e444401185e30be2108c2108892804700240238021003a14d40f48001001a000c011926f0056027420f84fd2372331c6608cbf1d0a05bc6288229082232ec0258cc507762c5a015c0090a6a0084011926f00563dec25f84bb0c2a155a015c021004614d4006802b19822f842368cc28057002400e926f008e17c4184839f031e0db2013cbed19d211b467240238012011c00e853503d200040068003245a177404e8026804314d40108009003a003400180472222178c55185f1084600ba010c009003a00340018021008e008c2ee802f1545008601080238012007429a81e9000200340018047013a2a8c916841f23721bda010c00300422a8c01185050a0e3382011c009008e0074006802b198e008c62d402b80124444023801d0a6a07a4000800d00560eec205802d005f330c2808cc0805b0024023801d23320c24132816f031232845e18107161900ae00e800d198a3164011c1890611008600e853503d20004006800319aa2a8c91680090002011c01c850306120624629853918b500760048003011a02440108da3046e08fc0008007008e4594181826b1eba364c47a801d002200ec8608023005600e466a80270a022a8a015c009073e0d3c93783bb005a12da013c001007233542368bc0804700240108007008e000c1818d9311ea023411b826b1eba0074860803b0022050c1489165222208fc11880911552009c32b86530776184c24a8f150006008a013caa9000619ac33683fb0056185425b926f004d00ae554800322b2009e24a802381fe164c2468b6115b900760048007008e0c0c6c9814304d618dc7e7866b00460d5400e80e6800f010c0038302804300f40068021004b009466040218012003400b8003004223d4628808d22ca330401584691f9e1114013866d162e04a422984b908fa32f437b807b0ee2406a015c08d001a000c0088cc30a062a8c236846b17c232f47bd927924de12fa013c009001a330414880030c6e498422283bb077a122437b8cbb02222a0c22a8baa80430024041800d000603a47b584d50c3a186c1368021198600449308cc1004a009c3de83bd11b6007c1ab81151751009e0018011001a3304012846901d22eac58b8127004e11f465e8009080e028c02287f90d2e0cec39e80f6804b003400580eb162d00860048f6b0c36185c30e84d5001a138c25b84b9019e32ec0109165001603bc58b4021801a03a45d5802f09c6051c0108f7b24de2f8405d80d71b6632f43628ea2804300247b586170c3a00340748bab028e11a4660848308aa03747aa8131010d003e0048017052200348b2800700160c0c58b80ef001e32ec0158cc4802f011c004400d8012011c0064013856a0022006c009001a00148b28009001a09a41728639054a000c1518fc71e1e042484981050202051453f866d03ca4524008872506aa12ea006c291001a4c2c00992e700e2008497280030b3a037c6668009001a004c0108017261a18d400586d306f20dd475487ef0692009449c8c32804b03a44584021801a004c98580030b3a35fc97380db00e200846668e29001e334a010c00d002635fc97380030b3a036c0058b1e802f00240098535002e15ec3398fcf00260034985800305224b942ce80df0a36039497380710876115c5618766802f0024006930b00260a4493092e706fa01c466b9197199d004e004800d26164754001859d002615cc2ba930d00424b946bf80e5002e074c0128919124e25c432d82df0a0e05a2012c009001a) (q (ReplayFast.packedGroup 3 0x24003800522ca0024000800f000e09a431c800d0006452407086db102e002c3d581e5198232f465d80110029002e00480070c7209a4007914901c2205c36d80208003005c0078291001a000400e8aa90f5633042468a908003002400381770012001c134863905460a9c0c98001001e002c148801301362aa40788a7f1c92386c48d866b2292044400f801b0031005e00480070026026c13486390a6a29fc33580172292038414d828b054e0a8c0c9801f047e3924100806e803f001c00983fb04023c7a00bc0090a6a001c00782690c72005c8a48aef0fee205c36d8355003e008615381110345007e0048535000e) (ReplayFast.packedGroup 0 0x9057a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31266 : (runProg 6 (evenMask 217) (s31266,get4 s31266 0) p31266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 33] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6627 := (m.poolC false [33, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h82 h84 h86 h90 h94 h104 h108 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u86 (R u82 Z895 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s31266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4419 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1058 86),Z5656,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1976 u104 104),(R Z7281 u52 52),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2930 u104 104)⟩,⟨⟨(R u71 Z320 71),Z4992,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1363 u28 28),Z5772,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2235,(R Z7596 u28 28),Z2235,Z2235⟩,Z3318⟩,⟨⟨(R u76 Z522 76),(R (R Z5180 u84 84) u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1600,Z6627,Z1600,Z1600⟩,⟨(R u40 Z2459 40),(R Z7801 u52 52),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3522⟩,⟨⟨(R u7 Z723 7),(R (R Z5531 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1788,(R Z7000 u28 28),Z1788,Z1788⟩,(R (R Z2718 u84 84) u114 114),Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4562,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z5689,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R Z7343 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z5020 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,Z5800,Z1388,Z1388⟩,⟨(R Z2264 u12 12),(R Z7694 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3359⟩,⟨⟨(R u76 Z593 76),Z5434,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1639,(R (R Z6846 u28 28) u52 52),Z1639,Z1639⟩,(R u57 Z2518 57),Z3609⟩,⟨⟨(R Z779 u12 12),Z5568,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1818,(R Z7078 u108 108),Z1818,Z1818⟩,(R Z2770 u125 125),Z3822⟩⟩,⟨⟨⟨Z141,(R (R (R Z4690 u63 63) u114 114) u127 127),Z141,Z141⟩,⟨Z1177,Z5715,Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z7413 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨(R u65 Z415 65),(R Z5091 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,(R (R Z5849 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2348,(R (R Z7737 u28 28) u108 108),Z2348,Z2348⟩,Z3420⟩,⟨⟨(R u109 Z641 109),Z5464,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1672 1),Z6892,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2637 u52 52),Z3645⟩,⟨⟨(R u76 Z801 76),Z5601,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7187,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2826,Z3863⟩⟩,⟨⟨⟨(R Z271 u22 22),Z4956,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1224 86),(R (R Z5746 u63 63) u127 127),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7459 u52 52),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5138 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 Z1510 62),Z5869,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),(R (R Z7763 u28 28) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3469⟩,⟨⟨Z689,Z5492,Z689,Z689⟩,⟨Z1729,(R Z6936 u28 28),Z1729,Z1729⟩,Z2659,Z3696⟩,⟨⟨Z961,(R (R Z5624 u63 63) u127 127),Z961,Z961⟩,⟨(R u109 Z1914 109),(R Z7248 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R Z2875 u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4459,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1105 86),Z5665,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7292 u52 52),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z328 71),Z5005,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1372,(R Z5777 u114 114),Z1372,Z1372⟩,⟨(R Z2239 u108 108),(R Z7633 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3326⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1604 u127 127),(R Z6754 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2477 u64 64),(R Z7821 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3546⟩,⟨⟨(R u71 Z739 71),(R Z5536 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1793,Z7016,Z1793,Z1793⟩,Z2735,Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4587 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5697 u63 63) u114 114) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2042 40),(R Z7354 u28 28),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z5028 u63 63) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1392,(R (R Z5810 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u109 Z2323 109),(R Z7701 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3376⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z5444,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1649,(R Z6859 u108 108),Z1649,Z1649⟩,(R (R Z2556 u81 81) u114 114),Z3615⟩,⟨⟨(R Z783 u12 12),(R (R Z5580 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u40 Z1823 40),(R Z7126 u52 52),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u62 Z2777 62),Z3827⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4719 u63 63) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1191,(R (R Z5724 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u121 Z2125 121),Z7437,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z5098 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1469,(R Z5853 u114 114),Z1469,Z1469⟩,⟨(R u62 Z2365 62),(R Z7741 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3427⟩,⟨⟨Z653,Z5469,Z653,Z653⟩,⟨(R u65 Z1694 65),(R Z6897 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2644,Z3661⟩,⟨⟨(R u1 Z823 1),(R (R Z5607 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z7199,Z1871,Z1871⟩,(R Z2849 u63 63),Z3873⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4967,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5750,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2189,(R Z7483 u108 108),Z2189,Z2189⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5146 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1555,Z6029,Z1555,Z1555⟩,⟨(R Z2423 u45 45),(R Z7767 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3473⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1739,(R Z6961 u28 28),Z1739,Z1739⟩,Z2663,Z3713⟩,⟨⟨(R Z968 u84 84),Z5636,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z1928 40),(R Z7254 u28 28),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u40 Z2888 40),(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4487,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z5670,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R u7 Z1993 7),Z7300,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z332 71),(R (R Z5011 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1376,(R (R Z5782 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2245,(R Z7671 u52 52),Z2245,Z2245⟩,Z3337⟩,⟨⟨(R u76 Z574 76),Z5420,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1620,Z6811,Z1620,Z1620⟩,⟨(R (R Z2502 u104 104) u108 108),Z7831,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3575⟩,⟨⟨(R u71 Z746 71),Z5544,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1802,(R (R Z7032 u52 52) u108 108),Z1802,Z1802⟩,Z2748,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4614,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5706 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u40 Z2053 40),Z7362,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z365 71),Z5040,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1424 90),(R (R Z5816 u63 63) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u109 Z2334 109),(R Z7716 u52 52),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3384⟩,⟨⟨Z620,(R (R Z5453 u63 63) u127 127),Z620,Z620⟩,⟨(R Z1653 u94 94),(R (R Z6879 u52 52) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2584 u18 18) u52 52),Z3619⟩,⟨⟨(R u76 Z790 76),(R (R Z5586 u63 63) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u40 Z1831 40),(R Z7143 u52 52),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u62 Z2789 62),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u22 22),Z5735,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2141,(R Z7444 u28 28),Z2141,Z2141⟩,(R Z3119 u122 122)⟩,⟨⟨(R u65 Z431 65),(R Z5113 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R Z5858 u114 114),Z1485,Z1485⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7747 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3443⟩,⟨⟨Z666,Z5474,Z666,Z666⟩,⟨(R u65 Z1701 65),Z6906,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2648,Z3671⟩,⟨⟨Z924,Z5612,Z924,Z924⟩,⟨(R Z1897 u45 45),Z7229,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2854,Z3877⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4977,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),(R Z5755 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,(R Z7578 u28 28),Z2200,Z2200⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z493,(R Z5155 u84 84),Z493,Z493⟩,⟨(R Z1577 u63 63),Z6319,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u109 Z2428 109),Z7773,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3501⟩,⟨⟨(R u7 Z707 7),(R (R Z5507 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u66 66),Z6976,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2698,Z3729⟩,⟨⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R Z5640 u114 114),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨Z1956,Z7258,Z1956,Z1956⟩,Z2911,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4549 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1132 7),Z5676,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R Z7322 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z336 7),Z5016,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,(R (R Z5788 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2253,(R Z7689 u28 28),Z2253,Z2253⟩,Z3352⟩,⟨⟨(R u76 Z580 76),(R (R Z5430 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6840 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,(R Z7850 u108 108),Z2507,Z2507⟩,Z3593⟩,⟨⟨Z758,(R (R Z5550 u63 63) u127 127),Z758,Z758⟩,⟨Z1814,Z7059,Z1814,Z1814⟩,Z2764,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4666,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5711 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z7381 u52 52),Z2083,Z2083⟩,(R u121 Z3048 121)⟩,⟨⟨Z387,(R (R Z5050 u63 63) u127 127),Z387,Z387⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7729 u108 108),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3390⟩,⟨⟨Z631,(R Z5458 u114 114),Z631,Z631⟩,⟨(R Z1658 u94 94),Z6888,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2632,Z3635⟩,⟨⟨(R u76 Z797 76),Z5596,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1848,(R Z7178 u28 28),Z1848,Z1848⟩,(R u126 Z2812 126),Z3859⟩⟩,⟨⟨⟨Z247,(R (R (R Z4920 u63 63) u84 84) u127 127),Z247,Z247⟩,⟨(R u86 Z1212 86),(R Z5739 u114 114),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2159,(R (R Z7451 u28 28) u52 52),Z2159,Z2159⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5126 u63 63) u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5862 u63 63) u114 114) u127 127),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z7753 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3451⟩,⟨⟨Z680,(R Z5488 u114 114),Z680,Z680⟩,⟨Z1712,(R Z6922 u28 28),Z1712,Z1712⟩,Z2655,Z3690⟩,⟨⟨Z938,(R (R Z5616 u63 63) u127 127),Z938,Z938⟩,⟨Z1903,Z7239,Z1903,Z1903⟩,Z2864,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4985 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5760 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2230,(R Z7591 u28 28),Z2230,Z2230⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z515 u12 12),(R (R Z5172 u84 84) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1582,(R Z6539 u28 28),Z1582,Z1582⟩,⟨(R u109 Z2438 109),(R Z7780 u52 52),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3509⟩,⟨⟨(R u7 Z716 7),Z5518,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1764 u66 66) u114 114),(R Z6995 u28 28),(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,(R (R Z2714 u84 84) u114 114),Z3753⟩,⟨⟨(R Z1047 u22 22),(R (R Z5649 u63 63) u127 127),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R Z1972 u104 104),(R Z7263 u52 52),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2926,(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4421,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1064,Z5661,Z1064,Z1064⟩,⟨Z1977,(R Z7287 u108 108),Z1977,Z1977⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z5001 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1364 u28 28),(R (R Z5773 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2236 u108 108),(R Z7601 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3319⟩,⟨⟨(R u76 Z523 76),(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1601 u127 127),Z6713,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2461,Z7802,Z2461,Z2461⟩,Z3524⟩,⟨⟨(R u7 Z725 7),Z5532,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,Z7001,Z1790,Z1790⟩,Z2719,Z3760⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4570,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u7 Z1143 7),Z5691,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),Z7346,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5022,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1389,(R (R Z5801 u63 63) u127 127),Z1389,Z1389⟩,⟨(R Z2266 u12 12),(R (R Z7695 u28 28) u52 52),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3372⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5436,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1640,(R Z6847 u28 28),Z1640,Z1640⟩,(R u121 Z2544 121),Z3611⟩,⟨⟨(R Z780 u12 12),(R (R Z5571 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 Z1819 40),(R Z7097 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2771 u125 125),Z3823⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4691 u63 63) u114 114) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1182,(R (R Z5716 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z7428,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5092 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1455,Z5850,Z1455,Z1455⟩,⟨(R u62 Z2360 62),(R Z7738 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3422⟩,⟨⟨(R u109 Z644 109),Z5466,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1675 1),Z6893,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2640,Z3647⟩,⟨⟨(R u76 Z802 76),Z5604,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1867 u104 104),(R Z7192 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2829,Z3864⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4959,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1228,Z5747,Z1228,Z1228⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z7466 u52 52),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z470 76),(R Z5141 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1516 62),(R (R Z5870 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,(R (R (R Z7764 u28 28) u52 52) u108 108),Z2401,Z2401⟩,Z3470⟩,⟨⟨Z691,(R (R Z5493 u63 63) u127 127),Z691,Z691⟩,⟨Z1734,Z6937,Z1734,Z1734⟩,Z2660,Z3708⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5632 u114 114),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1920 u69 69),(R Z7250 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R Z2876 u127 127),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4466 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5666 u114 114),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7296,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z329 71),(R Z5006 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1373,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1373,Z1373⟩,⟨(R Z2240 u108 108),(R Z7643 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3328⟩,⟨⟨Z535,(R (R (R Z5191 u63 63) u84 84) u127 127),Z535,Z535⟩,⟨(R Z1605 u127 127),Z6757,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2484,Z7822,Z2484,Z2484⟩,Z3547⟩,⟨⟨(R u71 Z740 71),Z5537,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1794,Z7021,Z1794,Z1794⟩,Z2740,Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2044 40),(R Z7359 u28 28),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z361 71),(R Z5036 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,(R (R Z5813 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u109 Z2325 109),(R Z7710 u52 52),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3378⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z5445,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1650,(R Z6861 u52 52),Z1650,Z1650⟩,Z2566,Z3616⟩,⟨⟨(R Z784 u12 12),Z5581,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u40 Z1825 40),(R Z7128 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u62 Z2780 62),Z3829⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4726 u63 63) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1199,(R Z5732 u114 114),Z1199,Z1199⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7440 u108 108),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3102⟩,⟨⟨(R u65 Z427 65),(R Z5100 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1470,(R Z5854 u114 114),Z1470,Z1470⟩,⟨(R u62 Z2367 62),(R Z7742 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3428⟩,⟨⟨Z654,Z5470,Z654,Z654⟩,⟨(R u65 Z1695 65),Z6898,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z3663⟩,⟨⟨Z917,Z5608,Z917,Z917⟩,⟨(R Z1893 u45 45),(R Z7200 u52 52),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z2850 u63 63),Z3874⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4973 u114 114),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5751 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2194,(R (R Z7484 u52 52) u108 108),Z2194,Z2194⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1558,Z6031,Z1558,Z1558⟩,⟨(R (R Z2425 u45 45) u63 63),(R (R Z7768 u28 28) u52 52),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3475⟩,⟨⟨(R Z703 u94 94),(R (R Z5502 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1740,Z6965,Z1740,Z1740⟩,Z2664,Z3725⟩,⟨⟨Z976,(R (R Z5637 u63 63) u127 127),Z976,Z976⟩,⟨Z1931,(R (R Z7255 u28 28) u52 52),Z1931,Z1931⟩,(R (R Z2900 u52 52) u64 64),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4510 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5671 u63 63) u127 127),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u7 Z1995 7),(R Z7303 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5012,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1377,(R (R Z5785 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2247,(R Z7674 u108 108),Z2247,Z2247⟩,Z3339⟩,⟨⟨(R u76 Z575 76),Z5421,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6814 u108 108),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2503 u108 108),(R Z7832 u52 52),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3579⟩,⟨⟨(R u71 Z748 71),(R Z5545 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,(R Z7033 u108 108),Z1805,Z1805⟩,Z2757,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4618 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5707 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u40 Z2054 40),Z7367,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5041 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u76 Z1426 76),(R Z5838 u114 114),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u109 Z2336 109),Z7717,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3385⟩,⟨⟨(R Z621 u45 45),Z5454,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1654 u94 94),Z6884,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2586 u18 18) u52 52),Z3620⟩,⟨⟨(R u76 Z791 76),Z5588,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1833,(R Z7154 u108 108),Z1833,Z1833⟩,(R u126 Z2800 126),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u22 22),Z5736,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2147,(R Z7446 u28 28),Z2147,Z2147⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨Z436,(R (R (R Z5114 u63 63) u84 84) u127 127),Z436,Z436⟩,⟨Z1487,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1487,Z1487⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z7750 u28 28) u108 108),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3445⟩,⟨⟨Z675,(R Z5475 u114 114),Z675,Z675⟩,⟨(R u65 Z1703 65),(R Z6907 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2649,Z3672⟩,⟨⟨Z926,Z5613,Z926,Z926⟩,⟨(R u109 Z1899 109),Z7232,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2855,Z3878⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4978 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1280 121),Z5757,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,(R Z7588 u28 28),Z2207,Z2207⟩,(R u126 Z3301 126)⟩,⟨⟨Z505,(R (R (R Z5156 u63 63) u84 84) u127 127),Z505,Z505⟩,⟨(R Z1578 u63 63),(R Z6409 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u109 Z2429 109),(R Z7774 u52 52),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3503⟩,⟨⟨(R u7 Z710 7),(R (R Z5508 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6983,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2700,Z3732⟩,⟨⟨Z1023,(R (R (R Z5642 u63 63) u114 114) u127 127),Z1023,Z1023⟩,⟨Z1957,Z7259,Z1957,Z1957⟩,Z2917,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4550 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1135 7),Z5678,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z7336,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z337 7),Z5017,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,(R Z5796 u114 114),Z1384,Z1384⟩,⟨Z2254,(R Z7690 u28 28),Z2254,Z2254⟩,Z3353⟩,⟨⟨(R u76 Z583 76),Z5431,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z6841 u28 28),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),(R (R Z7851 u52 52) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨Z761,(R Z5553 u114 114),Z761,Z761⟩,⟨Z1815,(R Z7064 u108 108),Z1815,Z1815⟩,(R Z2766 u125 125),Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4670 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z5712,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z7382,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5053 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1433 90),Z5843,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7733 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3412⟩,⟨⟨(R u109 Z632 109),Z5459,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1659,Z6889,Z1659,Z1659⟩,Z2633,Z3641⟩,⟨⟨Z798,(R (R Z5597 u63 63) u127 127),Z798,Z798⟩,⟨Z1854,Z7179,Z1854,Z1854⟩,(R u126 (R u86 Z2813 86) 126),Z3860⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4952,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1217,(R Z5740 u114 114),Z1217,Z1217⟩,⟨Z2161,(R Z7452 u28 28),Z2161,Z2161⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z5131 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5865 u63 63) u127 127),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),(R (R Z7755 u28 28) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3452⟩,⟨⟨Z682,Z5489,Z682,Z682⟩,⟨Z1723,Z6923,Z1723,Z1723⟩,Z2656,Z3691⟩,⟨⟨Z940,Z5618,Z940,Z940⟩,⟨(R u109 Z1905 109),Z7240,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2872 u127 127),Z4062⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4988,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5768 u114 114),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2232,(R (R Z7593 u28 28) u108 108),Z2232,Z2232⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z517 u12 12),(R Z5173 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1584,(R (R Z6553 u28 28) u108 108),Z1584,Z1584⟩,⟨(R u109 Z2440 109),(R Z7791 u108 108),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3512⟩,⟨⟨(R u7 Z719 7),Z5519,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R Z6997 u28 28) u108 108),Z1765,Z1765⟩,(R (R Z2715 u84 84) u114 114),Z3754⟩,⟨⟨Z1049,(R (R Z5651 u63 63) u127 127),Z1049,Z1049⟩,⟨(R Z1973 u104 104),Z7264,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2927 u104 104),(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z5662 u63 63) u127 127),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z7288 u52 52) u108 108),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z322 71),Z5002,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1369,(R Z5775 u114 114),Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R Z7614 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3322⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1602 u127 127),Z6741,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u40 Z2463 40),(R (R Z7813 u52 52) u108 108),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3525⟩,⟨⟨(R u71 Z733 71),Z5533,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,Z7002,Z1791,Z1791⟩,Z2726,Z3762⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2024 u104 104),(R Z7349 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z342 7),(R Z5023 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,(R Z5805 u114 114),Z1390,Z1390⟩,⟨(R Z2267 u12 12),(R Z7696 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3373⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5437 u114 114),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1641,(R Z6852 u108 108),Z1641,Z1641⟩,(R u121 Z2547 121),Z3613⟩,⟨⟨(R Z781 u12 12),(R Z5574 u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1820,(R Z7116 u52 52),Z1820,Z1820⟩,Z2772,Z3824⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4706 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1187,Z5718,Z1187,Z1187⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7434 u28 28),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z5095 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R (R Z5851 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2362 62),(R (R Z7739 u28 28) u52 52),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3424⟩,⟨⟨(R Z646 u69 69),(R Z5467 u114 114),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u65 Z1689 65),Z6894,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2642,Z3649⟩,⟨⟨(R u76 Z803 76),Z5605,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1869 u104 104) u108 108),Z7193,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2838,Z3866⟩⟩,⟨⟨⟨Z288,(R Z4960 u114 114),Z288,Z288⟩,⟨(R Z1233 u84 84),Z5748,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2187 u122 122),Z7467,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u90 Z472 90),(R (R Z5142 u84 84) u114 114),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1553,(R (R Z5871 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2408,(R (R Z7765 u28 28) u108 108),Z2408,Z2408⟩,Z3471⟩,⟨⟨Z693,(R Z5495 u114 114),Z693,Z693⟩,⟨Z1735,(R Z6942 u108 108),Z1735,Z1735⟩,Z2661,Z3710⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5633,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1924,(R Z7251 u28 28),Z1924,Z1924⟩,(R Z2877 u127 127),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4467 u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z5667,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u7 Z1990 7),(R Z7297 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z330 71),Z5007,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1374,Z5779,Z1374,Z1374⟩,⟨Z2243,(R Z7656 u108 108),Z2243,Z2243⟩,Z3333⟩,⟨⟨Z545,(R (R (R Z5192 u63 63) u84 84) u127 127),Z545,Z545⟩,⟨Z1606,(R Z6783 u28 28),Z1606,Z1606⟩,⟨Z2490,(R (R Z7828 u52 52) u108 108),Z2490,Z2490⟩,Z3550⟩,⟨⟨(R u71 Z742 71),Z5538,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1796,Z7026,Z1796,Z1796⟩,Z2741,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),(R (R Z5704 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2047 40),(R (R Z7360 u28 28) u52 52),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z362 71),Z5037,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1421 90),Z5814,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u109 Z2330 109),(R Z7714 u108 108),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3380⟩,⟨⟨Z599,Z5447,Z599,Z599⟩,⟨Z1651,(R Z6865 u108 108),Z1651,Z1651⟩,(R Z2581 u52 52),Z3617⟩,⟨⟨(R u76 Z785 76),(R (R Z5583 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1827,(R (R Z7135 u28 28) u52 52),Z1827,Z1827⟩,(R u62 Z2783 62),Z3830⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4727 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1200,Z5733,Z1200,Z1200⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7441,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3115⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1472,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1472,Z1472⟩,⟨(R u62 Z2368 62),(R (R Z7744 u28 28) u108 108),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3430⟩,⟨⟨Z657,Z5471,Z657,Z657⟩,⟨(R u65 Z1698 65),(R Z6899 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3665⟩,⟨⟨Z919,Z5610,Z919,Z919⟩,⟨Z1894,(R Z7217 u28 28),Z1894,Z1894⟩,(R Z2851 u63 63),Z3875⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4975,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5752 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2196,Z7487,Z2196,Z2196⟩,(R u126 Z3202 126)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z5151 u84 84) u114 114),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1564,Z6071,Z1564,Z1564⟩,⟨(R Z2426 u63 63),Z7769,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3498⟩,⟨⟨(R Z704 u94 94),Z5503,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,(R Z6967 u108 108),Z1743,Z1743⟩,Z2665,Z3726⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5638 u114 114),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u40 Z1937 40),(R Z7256 u28 28),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2905,(R Z4178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4539,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5673,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u7 Z1996 7),Z7304,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z334,Z5014,Z334,Z334⟩,⟨Z1378,Z5786,Z1378,Z1378⟩,⟨Z2248,(R (R Z7683 u52 52) u108 108),Z2248,Z2248⟩,Z3341⟩,⟨⟨(R u76 Z577 76),Z5424,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z6819 u28 28),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7838 u52 52) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3589⟩,⟨⟨(R u71 Z749 71),Z5546,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1808,Z7042,Z1808,Z1808⟩,Z2758,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4619 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),Z5708,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u40 Z2055 40),(R Z7379 u108 108),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z368 71),(R Z5043 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,(R Z5839 u114 114),Z1427,Z1427⟩,⟨(R u109 Z2339 109),(R Z7727 u108 108),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3386⟩,⟨⟨(R Z625 u45 45),Z5455,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1655 u94 94),Z6885,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2613,Z3632⟩,⟨⟨(R u76 Z795 76),Z5589,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u40 Z1836 40),Z7173,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u126 Z2806 126),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1207,(R (R Z5737 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2151,(R (R Z7449 u28 28) u108 108),Z2151,Z2151⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨Z440,(R Z5117 u84 84),Z440,Z440⟩,⟨Z1490,(R Z5860 u114 114),Z1490,Z1490⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7751 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3446⟩,⟨⟨Z676,Z5478,Z676,Z676⟩,⟨(R u65 Z1704 65),Z6916,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2651,Z3675⟩,⟨⟨Z932,Z5614,Z932,Z932⟩,⟨Z1900,(R Z7236 u52 52),Z1900,Z1900⟩,Z2857,Z3879⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4979,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5758,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2226,(R Z7589 u28 28),Z2226,Z2226⟩,(R u126 Z3302 126)⟩,⟨⟨Z512,(R Z5158 u84 84),Z512,Z512⟩,⟨Z1580,(R Z6411 u28 28),Z1580,Z1580⟩,⟨(R u109 Z2431 109),(R Z7778 u108 108),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3505⟩,⟨⟨(R u7 Z713 7),Z5509,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6992 u28 28),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2709,Z3750⟩,⟨⟨(R Z1044 u22 22),(R (R Z5646 u63 63) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1959,(R Z7261 u108 108),Z1959,Z1959⟩,Z2922,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4551 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),Z7340,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5018,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1385,Z5798,Z1385,Z1385⟩,⟨Z2256,(R Z7691 u28 28),Z2256,Z2256⟩,Z3355⟩,⟨⟨(R u76 Z586 76),Z5432,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1637,(R Z6842 u28 28),Z1637,Z1637⟩,(R u57 Z2512 57),Z3596⟩,⟨⟨Z774,(R (R Z5558 u63 63) u127 127),Z774,Z774⟩,⟨Z1816,(R Z7072 u28 28),Z1816,Z1816⟩,(R Z2767 u125 125),Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4671 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5713,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),(R Z7392 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5055 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5844,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7734 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3413⟩,⟨⟨(R u109 Z635 109),Z5461,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u1 Z1663 1),Z6890,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2634 u52 52),Z3642⟩,⟨⟨Z799,Z5598,Z799,Z799⟩,⟨Z1860,Z7185,Z1860,Z1860⟩,(R u126 (R u86 Z2818 86) 126),Z3861⟩⟩,⟨⟨⟨Z269,Z4953,Z269,Z269⟩,⟨(R u86 Z1222 86),(R Z5741 u114 114),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2162,(R Z7457 u108 108),Z2162,Z2162⟩,(R u62 Z3181 62)⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z5136 u84 84),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5867 u63 63) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2391 126),(R (R Z7757 u28 28) u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3456⟩,⟨⟨Z683,Z5490,Z683,Z683⟩,⟨Z1724,Z6926,Z1724,Z1724⟩,Z2657,Z3692⟩,⟨⟨Z942,Z5621,Z942,Z942⟩,⟨(R u109 Z1908 109),(R Z7244 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R Z2873 u127 127),Z4086⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4989,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z5770,Z1341,Z1341⟩,⟨Z2233,(R Z7594 u28 28),Z2233,Z2233⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1590,(R (R Z6555 u28 28) u108 108),Z1590,Z1590⟩,⟨(R Z2452 u127 127),(R (R Z7792 u52 52) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3519⟩,⟨⟨(R u7 Z720 7),(R (R Z5520 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R Z6998 u28 28),Z1773,Z1773⟩,(R (R Z2716 u84 84) u114 114),Z3756⟩,⟨⟨(R u86 Z1051 86),(R (R Z5652 u63 63) u127 127),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1974 u104 104),(R Z7274 u108 108),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2928 u104 104),Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z5663,(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z7289 u108 108),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z327 71),Z5003,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1370,(R Z5776 u114 114),Z1370,Z1370⟩,⟨(R Z2238 u108 108),(R (R Z7628 u52 52) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3324⟩,⟨⟨(R u76 Z526 76),(R Z5187 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1603 u127 127),(R Z6744 u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u40 Z2472 40),(R Z7814 u108 108),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3545⟩,⟨⟨(R u71 Z736 71),Z5535,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1792,(R Z7005 u108 108),Z1792,Z1792⟩,Z2729,Z3763⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4586 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R Z5696 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2041 40),(R Z7353 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3018⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z5027,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1391,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1391,Z1391⟩,⟨(R Z2268 u12 12),Z7698,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3375⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R (R Z5442 u63 63) u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1642,Z6856,Z1642,Z1642⟩,(R u121 Z2550 121),Z3614⟩,⟨⟨Z782,(R (R (R Z5576 u63 63) u114 114) u127 127),Z782,Z782⟩,⟨Z1822,(R Z7118 u28 28),Z1822,Z1822⟩,(R u62 Z2774 62),Z3825⟩⟩,⟨⟨⟨Z164,(R (R Z4707 u63 63) u127 127),Z164,Z164⟩,⟨Z1189,(R Z5719 u114 114),Z1189,Z1189⟩,⟨(R u121 Z2123 121),Z7436,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z5096 u84 84) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R (R Z5852 u63 63) u127 127),Z1464,Z1464⟩,⟨(R u62 Z2364 62),(R Z7740 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3425⟩,⟨⟨Z652,Z5468,Z652,Z652⟩,⟨(R u65 Z1692 65),Z6895,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2643,Z3651⟩,⟨⟨Z808,Z5606,Z808,Z808⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z7198 u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2848,Z3868⟩⟩,⟨⟨⟨(R u86 Z289 86),(R (R Z4965 u63 63) u127 127),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u57 Z1248 57),(R (R Z5749 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7472 u52 52),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨Z473,(R Z5145 u84 84),Z473,Z473⟩,⟨Z1554,(R (R Z5872 u63 63) u127 127),Z1554,Z1554⟩,⟨(R (R Z2422 u45 45) u63 63),(R (R Z7766 u28 28) u52 52),(R (R Z2422 u45 45) u63 63),(R (R Z2422 u45 45) u63 63)⟩,Z3472⟩,⟨⟨(R Z701 u94 94),(R Z5496 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1738,Z6945,Z1738,Z1738⟩,Z2662,Z3712⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5634,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u40 Z1925 40),(R (R Z7253 u28 28) u108 108),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2878,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4485,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z1114 82) 86),Z5668,(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R u7 Z1992 7),Z7298,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z331 71),Z5008,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1375,Z5780,Z1375,Z1375⟩,⟨Z2244,Z7667,Z2244,Z2244⟩,Z3335⟩,⟨⟨(R u76 Z573 76),Z5418,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1614,(R Z6808 u28 28),Z1614,Z1614⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7829 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R (R Z5541 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1799,(R Z7031 u108 108),Z1799,Z1799⟩,Z2744,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),Z5705,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2052 40),(R Z7361 u28 28),(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z363 71),Z5038,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5815 u63 63) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u109 Z2332 109),Z7715,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3382⟩,⟨⟨Z605,Z5452,Z605,Z605⟩,⟨Z1652,(R Z6867 u52 52),Z1652,Z1652⟩,(R (R Z2582 u18 18) u52 52),Z3618⟩,⟨⟨Z788,(R (R Z5585 u63 63) u127 127),Z788,Z788⟩,⟨(R u40 Z1829 40),Z7138,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u62 Z2786 62),Z3833⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4730 u63 63) u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z1203 u22 22),Z5734,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2136,Z7443,Z2136,Z2136⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u65 Z430 65),(R (R Z5109 u84 84) u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1484,(R Z5857 u114 114),Z1484,Z1484⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z7746 u28 28) u52 52),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3441⟩,⟨⟨Z663,(R (R Z5472 u63 63) u127 127),Z663,Z663⟩,⟨(R u65 Z1700 65),Z6900,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2647,Z3670⟩,⟨⟨Z922,(R Z5611 u114 114),Z922,Z922⟩,⟨(R Z1895 u45 45),(R Z7225 u52 52),(R Z1895 u45 45),(R Z1895 u45 45)⟩,Z2852,Z3876⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4976,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1274 121),Z5754,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z7568 u28 28),Z2198,Z2198⟩,(R u126 Z3207 126)⟩,⟨⟨(R u90 Z485 90),(R Z5153 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1574,Z6263,Z1574,Z1574⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z7772 u108 108),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3500⟩,⟨⟨Z705,(R (R Z5505 u63 63) u127 127),Z705,Z705⟩,⟨Z1749,Z6975,Z1749,Z1749⟩,Z2697,Z3727⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5639 u114 114),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨Z1949,Z7257,Z1949,Z1949⟩,Z2909,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4546,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,(R Z5674 u114 114),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z7306,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z335 7),(R Z5015 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R (R Z5787 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2250,(R Z7688 u28 28),Z2250,Z2250⟩,Z3351⟩,⟨⟨(R u76 Z578 76),(R Z5425 u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1630 u64 64),(R Z6839 u28 28),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2506 u104 104) u108 108),(R (R Z7849 u52 52) u108 108),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3591⟩,⟨⟨(R u71 Z751 71),Z5547,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1813,Z7052,Z1813,Z1813⟩,Z2761,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),Z5710,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u40 Z2056 40),Z7380,(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z386 u104 104),(R (R (R Z5046 u63 63) u114 114) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u76 Z1430 76),(R Z5841 u114 114),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z7728 u52 52) u108 108),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3388⟩,⟨⟨(R u109 Z629 109),Z5457,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1656 u94 94),Z6886,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2629,Z3633⟩,⟨⟨(R u76 Z796 76),Z5591,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1847,Z7177,Z1847,Z1847⟩,(R u126 (R u86 Z2807 86) 126),Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u86 Z1210 86),(R Z5738 u114 114),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2157,(R Z7450 u28 28),Z2157,Z2157⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5118 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5861 u63 63) u114 114) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R (R Z7752 u28 28) u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3449⟩,⟨⟨Z679,(R (R Z5480 u63 63) u127 127),Z679,Z679⟩,⟨Z1706,Z6920,Z1706,Z1706⟩,Z2652,Z3689⟩,⟨⟨Z935,Z5615,Z935,Z935⟩,⟨(R u109 Z1902 109),(R Z7238 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2863,Z3881⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4981,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5759,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2228,(R Z7590 u28 28),Z2228,Z2228⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1581,Z6503,Z1581,Z1581⟩,⟨Z2432,Z7779,Z2432,Z2432⟩,Z3506⟩,⟨⟨(R u7 Z714 7),(R Z5515 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6993 u28 28),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R Z2713 u114 114),Z3752⟩,⟨⟨(R Z1046 u22 22),Z5647,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1971 u104 104),Z7262,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2925 u104 104),Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4554,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),Z5688,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),Z7342,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z339 7),Z5019,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1386,Z5799,Z1386,Z1386⟩,⟨Z2259,(R (R Z7693 u28 28) u108 108),Z2259,Z2259⟩,Z3357⟩,⟨⟨(R u76 Z589 76),Z5433,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1638,(R (R Z6844 u28 28) u108 108),Z1638,Z1638⟩,(R u57 Z2516 57),Z3606⟩,⟨⟨Z778,(R Z5566 u114 114),Z778,Z778⟩,⟨Z1817,Z7073,Z1817,Z1817⟩,(R Z2769 u125 125),Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4689 u63 63) u114 114) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5714,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z7393 u52 52) u108 108),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5056 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),(R (R Z5846 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7735 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3415⟩,⟨⟨(R u109 Z638 109),(R (R Z5463 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1666 1),(R Z6891 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2635 u52 52),Z3644⟩,⟨⟨Z800,Z5599,Z800,Z800⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7186 u52 52),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2825,Z3862⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4955,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1223 86),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R (R Z2183 u108 108) u122 122),Z7458,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 Z1504 62),(R (R Z5868 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2393 126),(R Z7758 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3458⟩,⟨⟨Z687,Z5491,Z687,Z687⟩,⟨Z1726,(R Z6928 u108 108),Z1726,Z1726⟩,Z2658,Z3694⟩,⟨⟨Z943,Z5623,Z943,Z943⟩,⟨(R u109 Z1911 109),(R Z7246 u52 52),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2874,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4990 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1358,Z5771,Z1358,Z1358⟩,⟨Z2234,(R (R Z7595 u28 28) u52 52),Z2234,Z2234⟩,(R Z3315 u127 127)⟩,⟨⟨Z519,(R (R Z5179 u84 84) u114 114),Z519,Z519⟩,⟨Z1591,(R Z6615 u108 108),Z1591,Z1591⟩,⟨Z2454,(R Z7799 u108 108),Z2454,Z2454⟩,Z3521⟩,⟨⟨(R u7 Z722 7),Z5530,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1787,(R (R Z6999 u28 28) u52 52),Z1787,Z1787⟩,(R Z2717 u84 84),Z3757⟩,⟨⟨(R u86 Z1053 86),Z5653,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1975,(R Z7276 u52 52),Z1975,Z1975⟩,(R Z2929 u104 104),Z4411⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31266 ok31266)
