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
private def s25942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362402902) (lf 57349) (lf 57349)) (node (lf 129754184630412) (lf 126458870415456) (lf 129754184630412) (lf 129754184630412)) (node (lf 1071978770998051014) (lf 891820490707484740) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130743)) (node (node (lf 1302663) (lf 10469802012) (lf 1302663) (lf 1302663)) (node (lf 105015642841239) (lf 1044919785072312328) (lf 105015642841239) (lf 105015642841239)) (lf 2040033) (lf 3326223)) (node (node (lf 7896026205551422750854) (lf 128655075131446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197744801) (lf 8781316788803793485836) (lf 141300197744801) (lf 141300197744801)) (lf 1603345246266892386) (lf 3227973)) (node (node (lf 10805829783) (lf 136352327729216) (lf 10805829783) (lf 10805829783)) (node (lf 4899512329) (lf 7453376400973216923670) (lf 4899512329) (lf 4899512329)) (lf 1957999) (lf 3219847))) (node (node (node (lf 872488965) (lf 1117024658043895920) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 131957099724906) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 8191264204709729747014) (lf 1745107) (lf 1745107)) (lf 1007725)) (node (node (lf 270353) (lf 1080976068271767592) (lf 270353) (lf 270353)) (node (lf 2039993) (lf 7453232278088559411208) (lf 2039993) (lf 2039993)) (lf 6510321749) (lf 3391773)) (node (node (lf 1269787) (lf 918836585276473402) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 7453250294686092181516) (lf 13624713411) (lf 13624713411)) (lf 128108608413863) (lf 3244369)) (node (node (lf 10625756967207516225552) (lf 128656283091016) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13893214411) (lf 1044943975536443418) (lf 13893214411) (lf 13893214411)) (lf 1080995317913796782) (lf 131950455947275))) (node (node (node (lf 9740061023700435124228) (lf 837755299309240348) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953460911) (lf 6124949611188743929864) (lf 12953460911) (lf 12953460911)) (lf 14295802005) (lf 17248821441)) (node (node (lf 12013707411) (lf 7822257256844736544822) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 999900281473581064) (lf 1564735) (lf 1564735)) (lf 1826911) (lf 3457321)) (node (node (lf 18143888236557) (lf 1053944574500438074) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926090784102505085681668) (lf 7010456383720266088468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1117024664621465800) (lf 3490145)) (node (node (lf 30239321546787) (lf 123158993305676) (lf 30239321546787) (lf 30239321546787)) (node (lf 7315496973) (lf 1044943975939096608) (lf 7315496973) (lf 7315496973)) (lf 9445818464107210014896) (lf 1008906381149601846))) (node (node (node (lf 10537279629) (lf 918820092602056732) (lf 10537279629) (lf 10537279629)) (node (lf 1515699) (lf 7453151213295266594824) (lf 1515699) (lf 1515699)) (lf 118211661586583) (lf 3211529)) (node (node (lf 10537312403) (lf 918834386253217846) (lf 10537312403) (lf 10537312403)) (node (lf 864796144299262110) (lf 1044946173351772168) (lf 864796144299262110) (lf 864796144299262110)) (lf 17248821471) (lf 3391803)) (node (node (lf 990879889489084564) (lf 9150503900445091135552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768226848774) (lf 828747003898052630) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1071986469458690218) (lf 3309935)) (node (node (lf 162730472685576) (lf 1053958868151599188) (lf 162730472685576) (lf 162730472685576)) (node (lf 647243) (lf 1044943976341749798) (lf 647243) (lf 647243)) (lf 2023603) (lf 109960223293512)))) (node (node (node (node (lf 548869) (lf 1117015861950873696) (lf 548869) (lf 548869)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (node (lf 6510190665) (lf 999907981276201030) (lf 6510190665) (lf 6510190665)) (lf 2039929)) (node (node (lf 1695903) (lf 136349911810076) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 7010483398720960593928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14967087259) (lf 3162391)) (node (node (lf 12416458903) (lf 864793389747929146) (lf 12416458903) (lf 12416458903)) (node (lf 869299194036617376) (lf 828747003226963980) (lf 869299194036617376) (lf 869299194036617376)) (lf 61029808136231) (lf 3260743)) (node (node (lf 12819095707) (lf 112163608428616) (lf 12819095707) (lf 12819095707)) (node (lf 15638012103) (lf 828750302701420570) (lf 15638012103) (lf 15638012103)) (lf 110620845065368920025317422) (lf 3441021))) (node (node (node (lf 4630618117) (lf 16643981323) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 891787501265010696) (lf 16040452263) (lf 16040452263)) (lf 14430134467) (lf 892989)) (node (node (lf 11879456909) (lf 14227767336) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 7231889363602151653384) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6241820701) (lf 3178785)) (node (node (lf 10404224882845128286218) (lf 9150503897146556252218) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 14161600707) (lf 909828289194442764) (lf 14161600707) (lf 14161600707)) (lf 135805726941383) (lf 3391829)) (node (node (lf 12953329823) (lf 8265096220299510841420) (lf 12953329823) (lf 12953329823)) (node (lf 15772262603) (lf 7453232291282698944544) (lf 15772262603) (lf 15772262603)) (lf 1076488969238724782) (lf 1008892087498440732))) (node (node (node (lf 9740205152083120300038) (lf 7379562406379015110684) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16174817457) (lf 7305541231908302716936) (lf 16174817457) (lf 16174817457)) (lf 52232641372183) (lf 3219847)) (node (node (lf 14161207443) (lf 7379562420672666271798) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211743) (lf 7453340364479616499720) (lf 35738356211743) (lf 35738356211743)) (lf 12913153249393488019486) (lf 3260715)) (node (node (lf 33537319477269) (lf 131953878499386) (lf 33537319477269) (lf 33537319477269)) (node (lf 117111747289283) (lf 828753600833699860) (lf 117111747289283) (lf 117111747289283)) (lf 1117024664621465800) (lf 3424613)) (node (node (lf 56628540137507) (lf 13691027532) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713566560397) (lf 828759099599880230) (lf 112713566560397) (lf 112713566560397)) (lf 1153054011597586608) (lf 954865384644313146))) (node (node (node (lf 253969) (lf 8265096193911231774748) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 5903633718300100444168) (lf 1499191) (lf 1499191)) (lf 14430150857) (lf 3326217)) (node (node (lf 14295474325) (lf 954863183272247350) (lf 14295474325) (lf 14295474325)) (node (lf 35738356162593) (lf 5682263784414951669772) (lf 35738356162593) (lf 35738356162593)) (lf 1153045214564941984) (lf 3244351)) (node (node (lf 1302559) (lf 8634031095177303195712) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 828750302432985110) (lf 127008023060679) (lf 127008023060679)) (lf 7584194667) (lf 3482023)) (node (node (lf 12550791339) (lf 126458065109076) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 891813893100847152) (lf 5302214727) (lf 5302214727)) (lf 135255098540210) (lf 1053954470104891403)))) (node (node (node (node (lf 286739) (lf 819207) (lf 286739) (lf 286739)) (node (lf 7449468971) (lf 15704342628) (lf 7449468971) (lf 7449468971)) (node (lf 6510157841) (lf 127558248497246) (lf 6510157841) (lf 6510157841)) (lf 25233924212)) (node (node (lf 1140957193) (lf 1116994970222805032) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 8191075019440519381000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14966939803) (lf 3293463)) (node (node (lf 1319061) (lf 8486403096093294919738) (lf 1319061) (lf 1319061)) (node (lf 1153027619828400288) (lf 6125039685380314759180) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 131407277777123) (lf 3195211)) (node (node (lf 14966841503) (lf 116561655005256) (lf 14966841503) (lf 14966841503)) (node (lf 13490495625) (lf 7305658335394219212826) (lf 13490495625) (lf 13490495625)) (lf 132507192090855) (lf 3383707))) (node (node (node (lf 188423) (lf 7084369465202851627036) (lf 188423) (lf 188423)) (node (lf 62125695688745) (lf 891789700288266252) (lf 62125695688745) (lf 62125695688745)) (lf 1744981) (lf 2105565)) (node (node (lf 792721505079361672) (lf 131948912345128) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015911211163) (lf 7231916385199915925512) (lf 105015911211163) (lf 105015911211163)) (lf 1810637) (lf 3326241)) (node (node (lf 10537361555) (lf 8486457139288823463994) (lf 10537361555) (lf 10537361555)) (node (lf 8338874188302428700867) (lf 7305793435686459179020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9076870068535266394310) (lf 3359063)) (node (node (lf 123705863938193) (lf 8855392030659290234956) (lf 123705863938193) (lf 123705863938193)) (node (lf 15772246211) (lf 7305703374689027883040) (lf 15772246211) (lf 15772246211)) (lf 7584194609) (lf 10469212171))) (node (node (node (lf 221195) (lf 7527172387765978988572) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 5534689829625983565832) (lf 3959873587) (lf 3959873587)) (lf 12618104419007622332438) (lf 3318163)) (node (node (lf 1220629) (lf 8265006136212335362102) (lf 1220629) (lf 1220629)) (node (lf 106115691405487) (lf 7305793433487435923464) (lf 106115691405487) (lf 106115691405487)) (lf 14967038159) (lf 3211569)) (node (node (lf 88521223397525) (lf 900825485301841984) (lf 88521223397525) (lf 88521223397525)) (node (lf 116561655931074) (lf 127555698065428) (lf 116561655931074) (lf 116561655931074)) (lf 61030076604459) (lf 3457383)) (node (node (lf 88859811120685952352403462) (lf 128656551526476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 891813892429758502) (lf 130305886822541) (lf 130305886822541)) (lf 1007715) (lf 900825483422728203))) (node (node (node (lf 385055) (lf 116558702215196) (lf 385055) (lf 385055)) (node (lf 11437512784544503578662) (lf 7231799291609604079624) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1843415) (lf 3260685)) (node (node (lf 10256777031044682629126) (lf 8265105215404137693238) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11806208975238779502624) (lf 6493920523659648335884) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 6913024035) (lf 3408193)) (node (node (lf 6375612447) (lf 1008911876358930496) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 7305658333195195957270) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194637) (lf 3375481)) (node (node (lf 128655344124075) (lf 136353669906516) (lf 128655344124075) (lf 128655344124075)) (node (lf 7449731143) (lf 7305793455477668479024) (lf 7449731143) (lf 7449731143)) (lf 2023543) (lf 963886877550231636)))) (node (node (node (node (lf 1204359) (lf 15435874315) (lf 1204359) (lf 1204359)) (node (lf 11879702699) (lf 128658296356966) (lf 11879702699) (lf 11879702699)) (node (lf 12396716473472877428752) (lf 7453376422963449479230) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 16712016057)) (node (node (lf 2214731785) (lf 13422362664) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 828753600028393480) (lf 12953526455) (lf 12953526455)) (lf 122060556288154) (lf 3244315)) (node (node (lf 1319049) (lf 109963645616186) (lf 1319049) (lf 1319049)) (node (lf 5033746499) (lf 828753600296828940) (lf 5033746499) (lf 5033746499)) (lf 131407277777095) (lf 3391821)) (node (node (lf 53330676293649) (lf 123158724870216) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829174300739) (lf 999900282681540634) (lf 58829174300739) (lf 58829174300739)) (lf 132507192058031) (lf 105562176487435))) (node (node (node (lf 1237127) (lf 8264961085922410414108) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681310224) (lf 101166210834470) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 102762974726246480931749908) (lf 17249018081)) (node (node (lf 3422724115) (lf 16643981352) (lf 3422724115) (lf 3422724115)) (node (lf 102816283967642) (lf 855785093397463048) (lf 102816283967642) (lf 102816283967642)) (lf 15101304989) (lf 3260711)) (node (node (lf 12550627475) (lf 117660227125306) (lf 12550627475) (lf 12550627475)) (node (lf 46734412161093) (lf 8781559983183671934988) (lf 46734412161093) (lf 46734412161093)) (lf 9076870068535266164902) (lf 3277151)) (node (node (lf 8265006124671624773776) (lf 117661435084876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5167996941) (lf 7305766425083811184672) (lf 5167996941) (lf 5167996941)) (lf 132507192074417) (lf 1105960))) (node (node (node (lf 9887580933094851559428) (lf 109961632350236) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466515) (lf 828743704423596040) (lf 1466515) (lf 1466515)) (lf 16577716439) (lf 3514795)) (node (node (lf 1243039678052057092) (lf 109963377180726) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015911309471) (lf 8781532959386884407304) (lf 105015911309471) (lf 105015911309471)) (lf 6510338081) (lf 3408183)) (node (node (lf 88521223348365) (lf 7822338327135587500096) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834058006599) (lf 1044943975133790228) (lf 47834058006599) (lf 47834058006599)) (lf 131407411962027) (lf 3457387)) (node (node (lf 126456052375686) (lf 1008922871475208276) (lf 126456052375686) (lf 126456052375686)) (node (lf 1062970472097464460) (lf 1071957877524906022) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 679987) (lf 12886007872))) (node (node (node (lf 1187975) (lf 8634085118581622439964) (lf 1187975) (lf 1187975)) (node (lf 135802505339063) (lf 5903651732698609958920) (lf 135802505339063) (lf 135802505339063)) (lf 1843413) (lf 3211535)) (node (node (lf 12282159251) (lf 8855446061760190873654) (lf 12282159251) (lf 12282159251)) (node (lf 106115691389089) (lf 7305577262904345001996) (lf 106115691389089) (lf 106115691389089)) (lf 15772442819) (lf 3522881)) (node (node (lf 4228112407) (lf 12885721152) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 999900282413105174) (lf 1646665) (lf 1646665)) (lf 1941739) (lf 3473785)) (node (node (lf 1941675) (lf 126458199326806) (lf 1941675) (lf 1941675)) (node (lf 16040714443) (lf 882809992917844030) (lf 16040714443) (lf 16040714443)) (lf 7986798679) (lf 14227767307))))) (node (node (node (node (node (lf 90117) (lf 14362001419) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 128657893703776) (lf 1433647) (lf 1433647)) (node (lf 6510207049) (lf 909834889216999492) (lf 6510207049) (lf 6510207049)) (lf 16577781975)) (node (node (lf 1433735) (lf 126454307012636) (lf 1433735) (lf 1433735)) (node (lf 105015642742935) (lf 6125039683181291503624) (lf 105015642742935) (lf 105015642742935)) (lf 2040009) (lf 3195157)) (node (node (lf 10805764245) (lf 131953610063926) (lf 10805764245) (lf 10805764245)) (node (lf 106115288670369) (lf 828744804203675660) (lf 106115288670369) (lf 106115288670369)) (lf 1603345245797105732) (lf 3162439)) (node (node (lf 12819112095) (lf 7822338331533634011208) (lf 12819112095) (lf 12819112095)) (node (lf 13490512069) (lf 8191246163922941165590) (lf 13490512069) (lf 13490512069)) (lf 62129856929895) (lf 3375485))) (node (node (node (lf 1409359877) (lf 16107233392) (lf 1409359877) (lf 1409359877)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1044946177512521798) (lf 14295916739) (lf 14295916739)) (lf 1007709)) (node (node (lf 401425) (lf 1117004865827602472) (lf 401425) (lf 401425)) (node (lf 1531963) (lf 8191102041038283653128) (lf 1531963) (lf 1531963)) (lf 6510321741) (lf 3440925)) (node (node (lf 32437539397651) (lf 8486421110491804434490) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 7305703363693911605260) (lf 14161584323) (lf 14161584323)) (lf 131407143526599) (lf 3260753)) (node (node (lf 10805829789) (lf 9150666034429723279432) (lf 10805829789) (lf 10805829789)) (node (lf 129206509478091) (lf 1071984264998666266) (lf 129206509478091) (lf 129206509478091)) (lf 8855513644349823500462) (lf 136348502523915))) (node (node (node (lf 9740205138888510980100) (lf 8633913981795782049820) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686383) (lf 6493884492663606050824) (lf 16174686383) (lf 16174686383)) (lf 990909030104334484) (lf 1157561459784024256)) (node (node (lf 14161191059) (lf 8264979114614571089974) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 127555697967112) (lf 35738356244535) (lf 35738356244535)) (lf 53332690001951) (lf 3162411)) (node (node (lf 51129505521691) (lf 12483067962) (lf 51129505521691) (lf 51129505521691)) (node (lf 97926681079912863791333380) (lf 6125039689778361270292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136355549880550) (lf 3514795)) (node (node (lf 30239724216359) (lf 1053954470105088076) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939107644646129676) (lf 1071984265401319456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1085498367919587504) (lf 12214919222))) (node (node (node (lf 13758505101) (lf 8486421093999130017820) (lf 13758505101) (lf 13758505101)) (node (lf 1466517) (lf 8191020976244990836744) (lf 1466517) (lf 1466517)) (lf 122609976533143) (lf 3227913)) (node (node (lf 1286293) (lf 8486421108292781178934) (lf 1286293) (lf 1286293)) (node (lf 864796144030826654) (lf 1044957168468213768) (lf 864796144030826654) (lf 864796144030826654)) (lf 15101321377) (lf 3440955)) (node (node (lf 990879889489084556) (lf 112163071557696) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 7010456384819777716246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1071986469458493610) (lf 3342703)) (node (node (lf 1400875) (lf 1117009263874310228) (lf 1400875) (lf 1400875)) (node (lf 647239) (lf 7305703380186586021930) (lf 647239) (lf 647239)) (lf 1859795) (lf 13422878792)))) (node (node (node (node (lf 155659) (lf 15033491552) (lf 155659) (lf 155659)) (node (lf 7449485359) (lf 15435874404) (lf 7449485359) (lf 7449485359)) (node (lf 7583932489) (lf 127556637884486) (lf 7583932489) (lf 7583932489)) (lf 206716307161204)) (node (node (lf 1695919) (lf 954863182198259752) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 7231844327605877866504) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832722075) (lf 3211543)) (node (node (lf 1319063) (lf 9150449853951027707962) (lf 1319063) (lf 1319063)) (node (lf 1153027620231119024) (lf 7010456379322219577356) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13208400242012121219142) (lf 3293511)) (node (node (lf 14966579355) (lf 954873078876897352) (lf 14966579355) (lf 14966579355)) (node (lf 13490512009) (lf 7010483408616565243930) (lf 13490512009) (lf 13490512009)) (lf 13503521126143666798638) (lf 3473789))) (node (node (node (lf 4630683653) (lf 85768618180636) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 666609718516678668) (lf 16040583343) (lf 16040583343)) (lf 14430134419) (lf 761917)) (node (node (lf 10805715081) (lf 1080987063388209192) (lf 10805715081) (lf 10805715081)) (node (lf 94905178115550791936065562) (lf 7305676339897124077576) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6241755165) (lf 3211553)) (node (node (lf 10404224882845061103626) (lf 112162668904506) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235342531) (lf 999900281742016524) (lf 15235342531) (lf 15235342531)) (lf 135805726941351) (lf 3424597)) (node (node (lf 10805813393) (lf 954875277900152908) (lf 10805813393) (lf 10805813393)) (node (lf 13893198019) (lf 8191102054232423186464) (lf 13893198019) (lf 13893198019)) (lf 1974385) (lf 85770967482396))) (node (node (node (lf 13490069641) (lf 864776897073512476) (lf 13490069641) (lf 13490069641)) (node (lf 16174686353) (lf 8190984947447971807240) (lf 16174686353) (lf 16174686353)) (lf 65427317907479) (lf 3227907)) (node (node (lf 12013756563) (lf 7527136373262611120182) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 8191210127429340741640) (lf 34638576148527) (lf 34638576148527)) (lf 1576312102153994270) (lf 3309867)) (node (node (lf 51129505521685) (lf 136351925076026) (lf 51129505521685) (lf 51129505521685)) (node (lf 117111747322053) (lf 7305658332095684329492) (lf 117111747322053) (lf 117111747322053)) (lf 136355549880520) (lf 3457381)) (node (node (lf 88858040197222780681601030) (lf 126457528238156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793849485) (lf 7305703377987562766374) (lf 121509793849485) (lf 121509793849485)) (lf 1007735) (lf 963872583899070522))) (node (node (node (lf 385041) (lf 954848889621086236) (lf 385041) (lf 385041)) (node (lf 30239992635415) (lf 6124994647185017716744) (lf 30239992635415) (lf 30239992635415)) (lf 16711868629) (lf 3178765)) (node (node (lf 1237015) (lf 8634031089679745056822) (lf 1237015) (lf 1237015)) (node (lf 35738221944865) (lf 5903624713299868942348) (lf 35738221944865) (lf 35738221944865)) (lf 1859683) (lf 3309887)) (node (node (lf 2214846491) (lf 116561118134336) (lf 2214846491) (lf 2214846491)) (node (lf 118211393151171) (lf 7010483406417541988374) (lf 118211393151171) (lf 118211393151171)) (lf 7315742821) (lf 3391859)) (node (node (lf 15772016811) (lf 128657088397396) (lf 15772016811) (lf 15772016811)) (node (lf 6375989323) (lf 999900284157935664) (lf 6375989323) (lf 6375989323)) (lf 991349) (lf 13690830855)))) (node (node (node (node (lf 548883) (lf 1106020) (lf 548883) (lf 548883)) (node (lf 4228243495) (lf 1117024657037197412) (lf 4228243495) (lf 4228243495)) (node (lf 7583899665) (lf 130857454469230) (lf 7583899665) (lf 7583899665)) (lf 16712130793)) (node (node (lf 2214731789) (lf 12482723880) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 1044923083607244808) (lf 12953526455) (lf 12953526455)) (lf 14161633435) (lf 3326231)) (node (node (lf 1220745) (lf 8633977048683239768122) (lf 1220745) (lf 1220745)) (node (lf 1597507) (lf 828750301761896460) (lf 1597507) (lf 1597507)) (lf 128108608643271) (lf 3244363)) (node (node (lf 1318945) (lf 117661166649416) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 7305703371390492999706) (lf 128106595131529) (lf 128106595131529)) (lf 132507192090831) (lf 85770966892555))) (node (node (node (lf 319495) (lf 7527091322972686172188) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 747685507328426016) (lf 62126769446959) (lf 62126769446959)) (lf 51132995625029) (lf 1941725)) (node (node (lf 1204243) (lf 819240) (lf 1204243) (lf 1204243)) (node (lf 104466155454634) (lf 7305703361494888349704) (lf 104466155454634) (lf 104466155454634)) (lf 1810589) (lf 3162407)) (node (node (lf 12550643867) (lf 8634031091878768312378) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 7453376395475658784780) (lf 1613893) (lf 1613893)) (lf 9076870068535266394278) (lf 3408215)) (node (node (lf 123708011454621) (lf 9150539935839179931724) (lf 123708011454621) (lf 123708011454621)) (node (lf 1053955576194228418) (lf 891813892027105312) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 1657386792662171696) (lf 117656804573224))) (node (node (node (lf 352267) (lf 8265042150715703230492) (lf 352267) (lf 352267)) (node (lf 3691405347) (lf 5903624711100845686792) (lf 3691405347) (lf 3691405347)) (lf 14967038163) (lf 3350935)) (node (node (lf 1243008891726479364) (lf 864791190724673590) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 106115691405471) (lf 7453367386077380771848) (lf 106115691405471) (lf 106115691405471)) (lf 14967038111) (lf 3244337)) (node (node (lf 88521223397517) (lf 8633977051981774651456) (lf 88521223397517) (lf 88521223397517)) (node (lf 116561924391109) (lf 7305766418486741418004) (lf 116561924391109) (lf 116561924391109)) (lf 109412288176133265261609002) (lf 3359083)) (node (node (lf 127005875364007) (lf 9150666036628746534988) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464516) (lf 909828290939273254) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1007699) (lf 1008911878707740736))) (node (node (node (lf 647199) (lf 963856088875843612) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 7305586267904576503816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1761481) (lf 3293453)) (node (node (lf 10256777044238822162438) (lf 117659958689846) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047604256) (lf 828743704692031500) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7181459523) (lf 3440961)) (node (node (lf 2080595991) (lf 8634085138372831739968) (lf 2080595991) (lf 2080595991)) (node (lf 8486466154191170060422) (lf 7305703369191469744150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315693645) (lf 3408249)) (node (node (lf 1450155) (lf 1008923970986836054) (lf 1450155) (lf 1450155)) (node (lf 7449862223) (lf 1044942877501194288) (lf 7449862223) (lf 7449862223)) (lf 8121147495) (lf 116557293060180)))) (node (node (node (node (lf 1597575) (lf 1080992562489983082) (lf 1597575) (lf 1597575)) (node (lf 11879702695) (lf 131956831289446) (lf 11879702695) (lf 11879702695)) (node (lf 12396716473472877395984) (lf 1044943977952362558) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 1153058410315186360)) (node (node (lf 3288473609) (lf 954875276826345512) (lf 3288473609) (lf 3288473609)) (node (lf 136902151184567) (lf 7010510420318724866056) (lf 136902151184567) (lf 136902151184567)) (lf 120960373571738) (lf 3277083)) (node (node (lf 1515681) (lf 7822338323837052616762) (lf 1515681) (lf 1515681)) (node (lf 6644359235) (lf 7305658327697637818380) (lf 6644359235) (lf 6644359235)) (lf 131407277777063) (lf 3457357)) (node (node (lf 10625612834976808796176) (lf 1117002666804543560) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12175202411205714526218) (lf 127555698114586) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 131407411994831) (lf 112159246352395))) (node (node (node (lf 1368199) (lf 819740900799725596) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795094032) (lf 5460866824533992112136) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 12544308438262509764628) (lf 17249018049)) (node (node (lf 1812127763) (lf 7084387493895012302902) (lf 1812127763) (lf 1812127763)) (node (lf 4362575931) (lf 882806691161735176) (lf 4362575931) (lf 4362575931)) (lf 14832804045) (lf 3309863)) (node (node (lf 837756402579759250) (lf 1008908577824047162) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 55530505183301) (lf 1071984264059142156) (lf 55530505183301) (lf 55530505183301)) (lf 9076870067985174806694) (lf 3318163)) (node (node (lf 2886000675) (lf 1008918473428697164) (lf 2886000675) (lf 2886000675)) (node (lf 59928551710733) (lf 7305793446681575456800) (lf 59928551710733) (lf 59928551710733)) (lf 132507057856689) (lf 327691))) (node (node (node (lf 81000833945388945089052676) (lf 7822338307344378200092) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550856883) (lf 7010429355525432049672) (lf 12550856883) (lf 12550856883)) (lf 14967038103) (lf 3547567)) (node (node (lf 10537312403) (lf 7822338321638029361206) (lf 10537312403) (lf 10537312403)) (node (lf 7084410014100092207262) (lf 7453376393276635529224) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6510321697) (lf 3424567)) (node (node (lf 121506840682645) (lf 7896125303430559924288) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687899719) (lf 8781541973183208931348) (lf 56630687899719) (lf 56630687899719)) (lf 131407411765419) (lf 3162479)) (node (node (lf 1035927981531652230) (lf 8634085149367948017748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854107422429315212) (lf 7305793449980110340134) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 111830139851395718072385586) (lf 12885426187))) (node (node (node (lf 1302673) (lf 123155772080156) (lf 1302673) (lf 1302673)) (node (lf 101717107859607) (lf 6125012661583527231496) (lf 101717107859607) (lf 101717107859607)) (lf 1745097) (lf 3244303)) (node (node (lf 14429642899) (lf 123157516910646) (lf 14429642899) (lf 14429642899)) (node (lf 141300197744825) (lf 7453151215494289850380) (lf 141300197744825) (lf 141300197744825)) (lf 128658297348290) (lf 3547567)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (node (lf 4899528773) (lf 127555698081814) (lf 4899528773) (lf 4899528773)) (lf 16175177933) (lf 3506553)) (node (node (lf 1450125) (lf 136353804124246) (lf 1450125) (lf 1450125)) (node (lf 14966972615) (lf 891817192172601406) (lf 14966972615) (lf 14966972615)) (lf 7986798647) (lf 1008923973335646294))))) (node (node (node (node (node (lf 155653) (lf 123154362826848) (lf 155653) (lf 155653)) (node (lf 3288719403) (lf 9150666047623862812768) (lf 3288719403) (lf 3288719403)) (node (lf 7583948873) (lf 127556503666756) (lf 7583948873) (lf 7583948873)) (lf 16577781943)) (node (node (lf 1695879) (lf 128653330300956) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 6493974564656153624584) (lf 135802505322663) (lf 135802505322663)) (lf 1117015867253227720) (lf 3227925)) (node (node (lf 10134659209) (lf 136351656640566) (lf 10134659209) (lf 10134659209)) (node (lf 141300197695665) (lf 7305586270103599759372) (lf 141300197695665) (lf 141300197695665)) (lf 1603345246266892356) (lf 3211591)) (node (node (lf 14966595743) (lf 8265060189303468556360) (lf 14966595743) (lf 14966595743)) (node (lf 128106595147973) (lf 1044943975268007958) (lf 128106595147973) (lf 128106595147973)) (lf 62129856929839) (lf 3391869))) (node (node (node (lf 4630585349) (lf 16107044875) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8781560015069509140550) (lf 14295916691) (lf 14295916691)) (lf 1007677)) (node (node (lf 9731940489) (lf 13690830888) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 1044926382142177288) (lf 34638576050203) (lf 34638576050203)) (lf 6510321693) (lf 3490077)) (node (node (lf 85231410240267290920763402) (lf 8633995063081749282874) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 882806691430170636) (lf 15235326147) (lf 15235326147)) (lf 131407143526567) (lf 3342673)) (node (node (lf 106113677910173) (lf 131954818023496) (lf 106113677910173) (lf 106113677910173)) (node (lf 13758980291) (lf 828753601639006240) (lf 13758980291) (lf 13758980291)) (lf 1080995317913600174) (lf 954848891969896476))) (node (node (node (lf 79791760605864921497911300) (lf 9150422815860589019164) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132504104607919) (lf 828739306377019400) (lf 132504104607919) (lf 132504104607919)) (lf 1761367) (lf 3187075)) (node (node (lf 10403111059) (lf 837769592960401462) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 7231979435594699227144) (lf 35738356244527) (lf 35738356244527)) (lf 12913153249393488019486) (lf 3195179)) (node (node (lf 15944730714125) (lf 126456320278586) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 828750302298767380) (lf 112713432342723) (lf 112713432342723)) (lf 131957033582792) (lf 3375461)) (node (node (lf 56628540153895) (lf 1080976068271964236) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793849541) (lf 828755801064947750) (lf 121509793849541) (lf 121509793849541)) (lf 1153054011731837104) (lf 12214255627))) (node (node (node (lf 13758603405) (lf 8633995046589074866204) (lf 13758603405) (lf 13758603405)) (node (lf 1515669) (lf 1044916486537379848) (lf 1515669) (lf 1515669)) (lf 135804653068439) (lf 3260681)) (node (node (lf 14295474325) (lf 112162400469046) (lf 14295474325) (lf 14295474325)) (node (lf 860289795624386718) (lf 8781650052977196253192) (lf 860289795624386718) (lf 860289795624386718)) (lf 15101304993) (lf 3522875)) (node (node (lf 990878240020267148) (lf 7896161332227578953792) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 113812943986883) (lf 7305604289999667413014) (lf 113812943986883) (lf 113812943986883)) (lf 1062978719843958954) (lf 3408241)) (node (node (lf 10994520702000933650442) (lf 14227898452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 778319) (lf 127555698245674) (lf 778319) (lf 778319)) (lf 1859763) (lf 954875280248963148)))) (node (node (node (node (lf 286731) (lf 15033171979) (lf 286731) (lf 286731)) (node (lf 3154468903) (lf 1080992560946430052) (lf 3154468903) (lf 3154468903)) (node (lf 7584096333) (lf 127556906319946) (lf 7584096333) (lf 7584096333)) (lf 206716307161204)) (node (node (lf 927837191354318982) (lf 1008906378532012072) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 9076653869361651925142) (lf 7305631303900850290696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967005387) (lf 3227927)) (node (node (lf 1237129) (lf 7527172404258653405242) (lf 1237129) (lf 1237129)) (node (lf 1153027620231119008) (lf 7305604284502109274124) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 13208400242012121219110) (lf 3342663)) (node (node (lf 12819095703) (lf 8486457146985404858440) (lf 12819095703) (lf 12819095703)) (node (lf 128106595147913) (lf 7305631313796454940698) (lf 128106595147913) (lf 128106595147913)) (lf 13503521126143398363182) (lf 3506557))) (node (node (node (lf 1105927) (lf 10469310492) (lf 1105927) (lf 1105927)) (node (lf 1450033) (lf 666609718919331852) (lf 1450033) (lf 1450033)) (lf 1728707) (lf 14020074998952721350716)) (node (node (lf 11879456905) (lf 15033172008) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276715) (lf 828759097586614280) (lf 105015911276715) (lf 105015911276715)) (lf 1843421) (lf 3244321)) (node (node (lf 10671595675) (lf 8265096210403906191418) (lf 10671595675) (lf 10671595675)) (node (lf 14161633475) (lf 127555697999884) (lf 14161633475) (lf 14161633475)) (lf 131407143297191) (lf 3473749)) (node (node (lf 12953329821) (lf 8486457149184428113996) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461699) (lf 7305676353091263610912) (lf 129206509461699) (lf 129206509461699)) (lf 7584211053) (lf 1116978478555529244))) (node (node (node (lf 109960827576454) (lf 9150449837458353291292) (lf 109960827576454) (lf 109960827576454)) (node (lf 132504104607889) (lf 1044912088490803208) (lf 132504104607889) (lf 132504104607889)) (lf 65426780905495) (lf 3252619)) (node (node (lf 14161240211) (lf 7822284278442500816950) (lf 14161240211) (lf 14161240211)) (node (lf 96111964126363120197550110) (lf 1044939576281907208) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101321431) (lf 3326251)) (node (node (lf 85837127663781805736280084) (lf 7527172407557188288576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 954875284611965122) (lf 7305703368091958116372) (lf 954875284611965122) (lf 954875284611965122)) (lf 1925227) (lf 3506533)) (node (node (lf 88859811084653856798556166) (lf 8855491109851092566092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 855785095410728998) (lf 130305886871693) (lf 130305886871693)) (lf 974947) (lf 12483354682))) (node (node (node (lf 647185) (lf 8486457122796149047324) (lf 647185) (lf 647185)) (node (lf 34638307581975) (lf 828744803935240200) (lf 34638307581975) (lf 34638307581975)) (lf 1761493) (lf 3195149)) (node (node (lf 47832447049751) (lf 8855392018564662329398) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702576) (lf 6124985642184786214924) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 6913040483) (lf 3350935)) (node (node (lf 2214846487) (lf 8265105220901695832128) (lf 2214846487) (lf 2214846487)) (node (lf 127008023044291) (lf 7305631311597431685142) (lf 127008023044291) (lf 127008023044291)) (lf 7315742797) (lf 3473779)) (node (node (lf 15772115115) (lf 9150666041026793046100) (lf 15772115115) (lf 15772115115)) (node (lf 7449731147) (lf 127555698294832) (lf 7449731147) (lf 7449731147)) (lf 958565) (lf 13691314252)))) (node (node (node (node (lf 548899) (lf 819211) (lf 548899) (lf 548899)) (node (lf 7449468967) (lf 16107044964) (lf 7449468967) (lf 7449468967)) (node (lf 12396644405983100600336) (lf 7305793463174249873470) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 17249018089)) (node (node (lf 3288473613) (lf 12885426216) (lf 3288473613) (lf 3288473613)) (node (lf 1515703) (lf 6272640657369000624136) (lf 1515703) (lf 1515703)) (lf 122060556353738) (lf 3162395)) (node (node (lf 1515669) (lf 8855337977568157040698) (lf 1515669) (lf 1515669)) (node (lf 4765294659) (lf 7010483400919983849484) (lf 4765294659) (lf 4765294659)) (lf 128108608643239) (lf 3342667)) (node (node (lf 35736342749213) (lf 1008916274405441608) (lf 35736342749213) (lf 35736342749213)) (node (lf 15638012041) (lf 855785094605422618) (lf 15638012041) (lf 15638012041)) (lf 132507192090799) (lf 9060024331))) (node (node (node (lf 581639) (lf 7822239228152575868956) (lf 581639) (lf 581639)) (node (lf 35737416572945) (lf 882793496149786656) (lf 35737416572945) (lf 35737416572945)) (lf 12544308438262509879364) (lf 17181802716)) (node (node (lf 1543675923) (lf 1080992560946429992) (lf 1543675923) (lf 1543675923)) (node (lf 104466155454618) (lf 8191147077034557440008) (lf 104466155454618) (lf 104466155454618)) (lf 15101305045) (lf 3211559)) (node (node (lf 10671579283) (lf 116560715481146) (lf 10671579283) (lf 10671579283)) (node (lf 42336097181763) (lf 8191246158425383026700) (lf 42336097181763) (lf 42336097181763)) (lf 8781695141208057757862) (lf 3490135)) (node (node (lf 12953329809) (lf 116561923440716) (lf 12953329809) (lf 12953329809)) (node (lf 1679437) (lf 999900283084193824) (lf 1679437) (lf 1679437)) (lf 132507192107241) (lf 123154362794024))) (node (node (node (lf 614411) (lf 900805694092541980) (lf 614411) (lf 614411)) (node (lf 1499315) (lf 6124985639985762959368) (lf 1499315) (lf 1499315)) (lf 14430134471) (lf 3449251)) (node (node (lf 10182981046450943836164) (lf 105565330604086) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691372719) (lf 8191237149027105013768) (lf 106115691372719) (lf 106115691372719)) (lf 1008928926440472734) (lf 3309873)) (node (node (lf 86322065875085) (lf 9150485886046581620800) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 7305793440084505690132) (lf 1630279) (lf 1630279)) (lf 109412288167125515646877738) (lf 3391851)) (node (node (lf 100067236438150) (lf 131955086458956) (lf 100067236438150) (lf 100067236438150)) (node (lf 990904631520952460) (lf 999900283486847014) (lf 990904631520952460) (lf 990904631520952460)) (lf 811091) (lf 1008911876090232843))) (node (node (node (lf 647215) (lf 117658213859356) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 8191029983444245594120) (lf 101717107957927) (lf 101717107957927)) (lf 2040023) (lf 3326221)) (node (node (lf 10256777044239291965446) (lf 1008906378800791606) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1441187618913386528) (lf 7010429357724455305228) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 15772475619) (lf 3473729)) (node (node (lf 4228112411) (lf 123158187999296) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489772093574) (lf 855785094336987158) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175177963) (lf 3424633)) (node (node (lf 11879669901) (lf 8634085150467459645526) (lf 11879669901) (lf 11879669901)) (node (lf 13893198023) (lf 7453376415266868084784) (lf 13893198023) (lf 13893198023)) (lf 8121147479) (lf 1117009264881107028)))) (node (node (node (node (lf 1597587) (lf 15704580202) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 8191246189211708604484) (lf 5839167571) (lf 5839167571)) (lf 1007723)) (node (node (lf 139273) (lf 1008918473160097832) (lf 139273) (lf 139273)) (node (lf 1581241) (lf 7231871349203642138632) (lf 1581241) (lf 1581241)) (lf 122059885199514) (lf 3326235)) (node (node (lf 1515657) (lf 7896125300132025040954) (lf 1515657) (lf 1515657)) (node (lf 97322144410151951708749891) (lf 7453232280287582666764) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 135805324288199) (lf 3178833)) (node (node (lf 10625756950164884652048) (lf 13422592072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291179273090748661770) (lf 7305793443383040573466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411994799) (lf 117656804573195))) (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (node (lf 11216124835161333678096) (lf 5682227753418909384712) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 14295916741) (lf 17248952545)) (node (node (lf 10134659219) (lf 7379535399074901999670) (lf 10134659219) (lf 10134659219)) (node (lf 4094124061) (lf 891813890416492552) (lf 4094124061) (lf 4094124061)) (lf 14832803997) (lf 3326247)) (node (node (lf 1286173) (lf 8634085135074296856634) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 7305586274501646270484) (lf 55531042054213) (lf 55531042054213)) (lf 136905372803303) (lf 3342687)) (node (node (lf 6644097059) (lf 8634085144969901506636) (lf 6644097059) (lf 6644097059)) (node (lf 7315497029) (lf 1044942876427452448) (lf 7315497029) (lf 7315497029)) (lf 141303419314353) (lf 954863185621057590))) (node (node (node (lf 9887797105876965343236) (lf 7896125283639350624284) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 7231790284410349322248) (lf 12282388627) (lf 12282388627)) (lf 16577650887) (lf 3383707)) (node (node (lf 1220755) (lf 7896125297933001785398) (lf 1220755) (lf 1220755)) (node (lf 864796144299327662) (lf 8191246156226359771144) (lf 864796144299327662) (lf 864796144299327662)) (lf 1585320401457348640) (lf 3522871)) (node (node (lf 121506840682637) (lf 8265060184905422045248) (lf 121506840682637) (lf 121506840682637)) (node (lf 98530627489893313900199942) (lf 1071984264596013076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 129207851638955) (lf 3244399)) (node (node (lf 26940786663433) (lf 9150593983432754987092) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097415308) (lf 7453376409769309945894) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2023651) (lf 918844284206678088))) (node (node (node (lf 1433745) (lf 1035913683048103964) (lf 1433745) (lf 1433745)) (node (lf 135802102669479) (lf 7231817306008113594376) (lf 135802102669479) (lf 135802102669479)) (lf 2040021) (lf 3260687)) (node (node (lf 14429905047) (lf 12214632502) (lf 14429905047) (lf 14429905047)) (node (lf 106115691323553) (lf 8191020978444014092300) (lf 106115691323553) (lf 106115691323553)) (lf 59930162520133) (lf 3457347)) (node (node (lf 6375858207) (lf 128655746220096) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 7305766419586253045782) (lf 40136939708425) (lf 40136939708425)) (lf 1974509) (lf 3539321)) (node (node (lf 1941681) (lf 1053965465221365856) (lf 1941681) (lf 1941681)) (node (lf 16040714439) (lf 999903583229689918) (lf 16040714439) (lf 16040714439)) (lf 7986667575) (lf 1080981567373705302))))) (node (node (node (node (node (lf 286725) (lf 1080987064931844192) (lf 286725) (lf 286725)) (node (lf 3288719399) (lf 131956428636256) (lf 3288719399) (lf 3288719399)) (node (lf 7584096335) (lf 909835988728627270) (lf 7584096335) (lf 7584096335)) (lf 16577650871)) (node (node (lf 1433759) (lf 131951865233436) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 828750301493461000) (lf 135802505322647) (lf 135802505322647)) (lf 14967087307) (lf 3277077)) (node (node (lf 1237141) (lf 7379562422871689527354) (lf 1237141) (lf 1237141)) (node (lf 141300197695649) (lf 6272586616372495335436) (lf 141300197695649) (lf 141300197695649)) (lf 1892455) (lf 3227975)) (node (node (lf 10671579287) (lf 9150503904843137646664) (lf 10671579287) (lf 10671579287)) (node (lf 110514274869385) (lf 6125039693076896153626) (lf 110514274869385) (lf 110514274869385)) (lf 62129856897071) (lf 3416479))) (node (node (node (lf 1409392645) (lf 16644104312) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 891787500862357512) (lf 12819226791) (lf 12819226791)) (node (lf 1761491) (lf 1044957172628963398) (lf 1761491) (lf 1761491)) (lf 893021)) (node (node (lf 10805715085) (lf 1117009263874179112) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 8781397851398063046664) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6241820749) (lf 3522845)) (node (node (lf 10404098780955983101962) (lf 8855355991966666555450) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624729795) (lf 891813890684928012) (lf 13624729795) (lf 13624729795)) (lf 127008828350631) (lf 3375445)) (node (node (lf 123705863954589) (lf 136352864600136) (lf 123705863954589) (lf 123705863954589)) (node (lf 129206375243971) (lf 7305658338692754096160) (lf 129206375243971) (lf 129206375243971)) (lf 1080995317645164718) (lf 963856091224653852))) (node (node (node (lf 9740205152082650513412) (lf 102265050841116) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953460881) (lf 7231754255613330292744) (lf 12953460881) (lf 12953460881)) (lf 47834326425623) (lf 3195139)) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 7305766411889671651336) (lf 35738356211759) (lf 35738356211759)) (lf 1576312652513787934) (lf 3244331)) (node (node (lf 18143888187405) (lf 128655343566906) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853827) (lf 7010483405318030360596) (lf 117111478853827) (lf 117111478853827)) (lf 136355080093896) (lf 3391845)) (node (node (lf 30239724199971) (lf 1117004865827799116) (lf 30239724199971) (lf 30239724199971)) (node (lf 130305886871749) (lf 7305676356389798494246) (lf 130305886871749) (lf 130305886871749)) (lf 1153054011731804336) (lf 900822189115768890))) (node (node (node (lf 112160656195725) (lf 112160655638556) (lf 112160656195725) (lf 112160656195725)) (node (lf 12349489300) (lf 8781316786604770230280) (lf 12349489300) (lf 12349489300)) (lf 15101255893) (lf 3293449)) (node (node (lf 1745045) (lf 8265096208204882935862) (lf 1745045) (lf 1745045)) (node (lf 1581121) (lf 5534689831825006821388) (lf 1581121) (lf 1581121)) (lf 17248821409) (lf 3162431)) (node (node (lf 990879889489035404) (lf 8265096213702441074752) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127007083520195) (lf 6125039690877872898070) (lf 127007083520195) (lf 127007083520195)) (lf 1941613) (lf 3457393)) (node (node (lf 10994736874783047434250) (lf 8634112170965712289876) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 909391) (lf 7453376411968333201450) (lf 909391) (lf 909391)) (lf 1728691) (lf 112159246549068)))) (node (node (node (node (lf 548875) (lf 131950455947364) (lf 548875) (lf 548875)) (node (lf 4228243499) (lf 1117021358502264932) (lf 4228243499) (lf 4228243499)) (node (lf 7584096329) (lf 1071967774337515594) (lf 7584096329) (lf 7584096329)) (lf 206716307161204)) (node (node (lf 1187857) (lf 1116992771199516712) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 7453205256490795139080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14967005339) (lf 3277079)) (node (node (lf 1515671) (lf 900822186766958650) (lf 1515671) (lf 1515671)) (node (lf 1153027620231053472) (lf 7453178237092054122508) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 13208400238163494748198) (lf 3162443)) (node (node (lf 14966579351) (lf 9150539933640156676168) (lf 14966579351) (lf 14966579351)) (node (lf 15638012101) (lf 828753601236353050) (lf 15638012101) (lf 15638012101)) (lf 13503516619794991923246) (lf 3539325))) (node (node (node (lf 73735) (lf 6863008536317934354460) (lf 73735) (lf 73735)) (node (lf 35737416622121) (lf 891789699885613068) (lf 35737416622121) (lf 35737416622121)) (lf 1728659) (lf 2105581)) (node (node (lf 11879587985) (lf 128649974808616) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276699) (lf 7010555456314998652936) (lf 105015911276699) (lf 105015911276699)) (lf 1810645) (lf 3277089)) (node (node (lf 102814874558611) (lf 954865382295502906) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235375299) (lf 7305766414088694906892) (lf 15235375299) (lf 15235375299)) (lf 135805189808295) (lf 3490133)) (node (node (lf 15100813469) (lf 8634031101774372962380) (lf 15100813469) (lf 15100813469)) (node (lf 15772278987) (lf 828759099197227040) (lf 15772278987) (lf 15772278987)) (lf 7584210993) (lf 10470088732))) (node (node (node (lf 106507) (lf 105563585773596) (lf 106507) (lf 106507)) (node (lf 1080969475564880016) (lf 8781280757807751200776) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 12618104422856248672326) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 7896071254737473241142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405495) (lf 8781505937789120135176) (lf 106115691405495) (lf 106115691405495)) (lf 15101321423) (lf 3178801)) (node (node (lf 85837127663781805736280076) (lf 7822320312737077985344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112163609419970) (lf 891813891221798932) (lf 112163609419970) (lf 112163609419970)) (lf 59930565173291) (lf 3359079)) (node (node (lf 88859811120685952419553286) (lf 9150639015030982262860) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793800333) (lf 882806693175001126) (lf 121509793800333) (lf 121509793800333)) (lf 974931) (lf 12482723851))) (node (node (node (lf 253963) (lf 8634031075386093895708) (lf 253963) (lf 253963)) (node (lf 65424633159703) (lf 7010438362724686807048) (lf 65424633159703) (lf 65424633159703)) (lf 15101255881) (lf 3244301)) (node (node (lf 10256632915856606773254) (lf 116560447045686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1441187619047702560) (lf 6272559594774731063308) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7181475939) (lf 3375425)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (node (lf 7896134315035445444742) (lf 828753600967917590) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584194661) (lf 3252619)) (node (node (lf 129205167055019) (lf 131955623329876) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 7305766433879904206896) (lf 6375989319) (lf 6375989319)) (lf 958549) (lf 13690830859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15436144742) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449600047) (lf 16643981412) (lf 7449600047) (lf 7449600047)) (node (lf 12396716463577138528272) (lf 1044942878440718398) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 141303956185273)) (node (node (lf 139277) (lf 1117002666804314152) (lf 139277) (lf 139277)) (node (lf 16711622839) (lf 6494001586253917896712) (lf 16711622839) (lf 16711622839)) (lf 122060556353690) (lf 3195163)) (node (node (lf 12416458889) (lf 9150485882748046737466) (lf 12416458889) (lf 12416458889)) (node (lf 5033730115) (lf 7305631306099873546252) (lf 5033730115) (lf 5033730115)) (lf 135805726957799) (lf 3375437)) (node (node (lf 53330676293661) (lf 9150593976835685220424) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044945627757707400) (lf 891813891624452122) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132507192058063) (lf 100064618266635))) (node (node (node (lf 1122439) (lf 7896026204447548293148) (lf 1122439) (lf 1122439)) (node (lf 62126769446953) (lf 101166210785318) (lf 62126769446953) (lf 62126769446953)) (lf 12544308438262509879316) (lf 17249018097)) (node (node (lf 1812111379) (lf 15704342568) (lf 1812111379) (lf 1812111379)) (node (lf 104466155389082) (lf 8781442887394336833544) (lf 104466155389082) (lf 104466155389082)) (lf 15101305037) (lf 3227943)) (node (node (lf 12550660251) (lf 963872581550260282) (lf 12550660251) (lf 12550660251)) (node (lf 46734143692867) (lf 1044943974596919308) (lf 46734143692867) (lf 46734143692867)) (lf 9076843046387410583718) (lf 3162463)) (node (node (lf 15101075617) (lf 963882477154910284) (lf 15101075617) (lf 15101075617)) (node (lf 5167996997) (lf 127555698163744) (lf 5167996997) (lf 5167996997)) (lf 141303419363561) (lf 136348502523944))) (node (node (node (lf 1155085) (lf 8633977032190565351452) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 6493920521460625080328) (lf 1532083) (lf 1532083)) (lf 14967038151) (lf 3482023)) (node (node (lf 1243039678521843730) (lf 900819987743703094) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 105015911309487) (lf 1044942874816839688) (lf 105015911309487) (lf 105015911309487)) (lf 1843297) (lf 3359031)) (node (node (lf 121506572230797) (lf 109964048269376) (lf 121506572230797) (lf 121506572230797)) (node (lf 47833655337027) (lf 8191246162823429537812) (lf 47833655337027) (lf 47833655337027)) (lf 131407411962059) (lf 3441003)) (node (node (lf 126455515504774) (lf 136353133035596) (lf 126455515504774) (lf 126455515504774)) (node (lf 1062962225558880396) (lf 127555698212902) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 811059) (lf 1116998269764829248))) (node (node (node (lf 81605370723245044590002182) (lf 1008892085149630492) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 1044917586049024008) (lf 105015777091751) (lf 105015777091751)) (lf 15101239497) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 8634085132875273601078) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389105) (lf 7231790286609372577804) (lf 106115691389105) (lf 106115691389105)) (lf 15504007363) (lf 3506497)) (node (node (lf 6375596059) (lf 1053947873035321408) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 891813891356016662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906726093) (lf 3449251)) (node (node (lf 1400973) (lf 14362116182) (lf 1400973) (lf 1400973)) (node (lf 14966972619) (lf 8191246178216592326704) (lf 14966972619) (lf 14966972619)) (lf 8121147447) (lf 14228185172)))) (node (node (node (node (lf 13020315782) (lf 15704342539) (lf 13020315782) (lf 13020315782)) (node (lf 16040468655) (lf 9150666053121420951658) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 1044943978355015748) (lf 5839151171) (lf 5839151171)) (lf 1007675)) (node (node (lf 3288604689) (lf 112156897542184) (lf 3288604689) (lf 3288604689)) (node (lf 16711688377) (lf 7305658325498614562824) (lf 16711688377) (lf 16711688377)) (lf 1810525) (lf 3375389)) (node (node (lf 828750302433935496) (lf 8265060181606887161914) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13356277955) (lf 7305676342096147333132) (lf 13356277955) (lf 13356277955)) (lf 135805324288167) (lf 3211601)) (node (node (lf 87046201075363972919820304) (lf 126457259802696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12175328513094792527882) (lf 7453376403172240179226) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1080995317913796814) (lf 123154362793995))) (node (node (node (lf 1122313) (lf 7379535384781250838556) (lf 1122313) (lf 1122313)) (node (lf 91882494649641645491159056) (lf 5903588682303826657288) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 14832804037) (lf 17248952513)) (node (node (lf 10403094675) (lf 7527109351664846848054) (lf 10403094675) (lf 10403094675)) (node (lf 4362575901) (lf 909828288926007304) (lf 4362575901) (lf 4362575901)) (lf 14832738461) (lf 3408169)) (node (node (lf 18143888236565) (lf 123157785346106) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 828747003763834900) (lf 55531042086981) (lf 55531042086981)) (lf 132506789404873) (lf 3440993)) (node (node (lf 1368103) (lf 9150593979034708475980) (lf 1368103) (lf 1368103)) (node (lf 5167947789) (lf 8191246169420499304480) (lf 5167947789) (lf 5167947789)) (lf 1153054011731837160) (lf 963870384875814966))) (node (node (node (lf 9887797112474236461066) (lf 8265060165114212745244) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12550824083) (lf 7305577260705321746440) (lf 12550824083) (lf 12550824083)) (lf 14430036119) (lf 3178761)) (node (node (lf 14295408787) (lf 8265060179407863906358) (lf 14295408787) (lf 14295408787)) (node (lf 864796144299327646) (lf 1044943974328483848) (lf 864796144299327646) (lf 864796144299327646)) (lf 15101321437) (lf 3359035)) (node (node (lf 121506572181645) (lf 8633995066380284166208) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 5903651740395191353366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071986469458690250) (lf 3285391)) (node (node (lf 162730942472230) (lf 123159530176596) (lf 162730942472230) (lf 162730942472230)) (node (lf 1695823) (lf 8191246172719034187814) (lf 1695823) (lf 1695823)) (lf 2023635) (lf 963880277192015879))) (node (node (node (lf 1695889) (lf 1053928081826021404) (lf 1695889) (lf 1695889)) (node (lf 105015642841255) (lf 7305604282303086018568) (lf 105015642841255) (lf 105015642841255)) (lf 1843401) (lf 3293455)) (node (node (lf 118209782145171) (lf 126456051843126) (lf 118209782145171) (lf 118209782145171)) (node (lf 141300197744817) (lf 1044916486805815308) (lf 141300197744817) (lf 141300197744817)) (lf 13134604257418382426180) (lf 3195205)) (node (node (lf 10805829787) (lf 131954281152576) (lf 10805829787) (lf 10805829787)) (node (lf 4899528713) (lf 7305793441184017317910) (lf 4899528713) (lf 4899528713)) (lf 1941709) (lf 3187075)) (node (node (lf 1941645) (lf 15033204832) (lf 1941645) (lf 1941645)) (node (lf 16040845519) (lf 127556101013566) (lf 16040845519) (lf 16040845519)) (lf 16712130791) (lf 1117010364392734806))))))
set_option maxRecDepth 524288 in
private def p25942 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e3bf875a8df71dfc38746f98df61be2372c6fb0dc91a9e37d86a68e831d0c3a047358e861cd2397c7430e5d1a963a186a4863b1da418e47598ed21d623a8c7690ea11c6e3b4871a8e971da43a547538f221d4a3a7c7910e9d1bb637687628e7b1bb439e47258dda1c9239dc73b0ec11ce63af87388d5f1d7c35746478f02191a37fc7810dfd18b63c7862c8f0b1e3431647838f0a18b23b6c7830c591bf63c5862c8c971e2431645db8eda176a18ec6fd0639005e32580168c8f191c00b4d47854a05d410782cc990700cc6414ca3817600c46514d4582d635120eac03b03a9076601d81d883af00ec0eb41db8076076a1b8c03d06e1040601c810086e700f41b94375807a0dd21b7c03d06dd312e1938c4a9a8b014405b813f0249350e27c801e9a83190c31a4cb58046026c3418cb49a7f026c65a4d3d8c8230c269dc57f07a50dde01e83768dd31a343744d3989aa34de213849a8d9315e4100469b8d921a6a375c73b0dd534d6318830a8e2b1bb438a46958efe1a52699c0b501dd34c60c0808c9a5f03e4067467d844a16a2026c037009901de33e80769a5b1acc02e4d2b815a0232694c0d30d0f1d7c3434d278b5e105a692c2e90335348e0298cc09a431c0c32f4653805e01543298d0699b7336c0d04cfd863233f2655ccab00ed320e1068c829a3f1c14388c7810e21347610c808c8cef00bc03b86770efe197c02280071909346e125808c9a3300bc68c4cad80ee32b40784d19808600241ae4d178076086c0464d1587021052687c17500a2343a680c02f1a01344e26b841a90930ba44244d1184da1aea687c0bb04da3302686c07f049d342e010805c9a0f0f8401783191a0d34260178d0786fe0d7a33dc67b00ed341638e84169a0708940f8467b8cf6198c0224d018012010a340c68100ed33fe01780f099fb15441cf4cfb8586066a61fc4d9187d33e6331872099ef19dc03b4c85990a073267ac0e908851dae3c3876b0bb533ce33186d299e31d9c0244cef8132077410386ba99db0ba411f4cb189b2106a64ac2e7049d1aee0178cb10e761aec0e58011000e3252658c02f0cce1a446584cab9956073a675c68d0d311b2e39d86ca8e031dbc380470d8dda1c32674c2f70b72093a359c6b300ed19e633c8076993f0a9403b8c9f024930fe03b841b187e19da673c023005e026409f80430d071a0c0694ce599a60bd2671c02f012201640218ce18cc619ba666c03b1999337e10e82e083cb014c0f24cdd83be1b043bc46e18f0e1b8266dc68d0d591b263af86c899b3089c1704cd785260a3266ac7250dda19d2669c7750de51946328872499a308840f8460d8c1a18b43b987870f091b063b486c0999f040c18646598cb21cba666c21b03a9332e11b82ec8ddf1a3436346df8dbe1e4437747758eee1dd233fc67f00ed1ca63c387289993038c133465d85da197436f4cc783120b92341c6830f021982361c77f0d8533160dd850903a11ade3b786b699871ab4331c76f0cc532d601981dd196933060188077195a03da65fc7910dbd1b4604482e48d8b1b14368823a996b008c020466d8f0219b263fcc7f04751ad60298033037632d40f386b5197b1e043624cab99561ada65dc1b3062132e60198cb4994f05ac0a0807700b61ace33b877f0cd5194e386865180ee194c34046458d661aec32286510cbe1c2c6534cb78cf601da653cca700891c1e3b78706996b06ec0e64cb3844607c2658c041000a03ba654cca900ed1b463c086d0995f089c01d827703a9193e32780768d1b1dbc3464cad8d1a32ae3b7867a8c9f193c33e4ca98cfe08f436ac6510da9329e004835e8d131dfc3444c9980623262652c0410ecf01dc3b3865e8d1f1d7c34d464f8c9e1a3c0774c9199221aca651c17301dd32863bf86b28d2f1e0434b47038efe1c0a64fc6970f0219e264ec2fd05c1326e354819c993302ec324c0770cf2192434b8126992f1a3c3af86b8992b03bc0208c938d1232463bf865e991f066c646c0d319171aac644c7810d05321e32886ba8eab1e1c3aa4c858d7601dc328867e8c9b19bc326868501a5320e0dd81ca990308e463fc0770d9e1d9e3bf86768dbb0a5c30d46578076089c0eb42df8cae1d9a16ec2df010e0b7232dc65b0db9196632c877a8ddf1bbc1774c7d81fa0a3a63dc5f30c1531e60d581668e631cc436f4c7784aa099a638c19118e20b8232ec65d0ddd31d6177827318e71bbc36bc7910dad31c604584d498df095c636c2a104cd31ae072816098cf0a746334c6984ae319e073826698cb12c431a472b8eee1caa398c7910ee109363c88730848b0934122808c98c716d431a46558c5a1e2432a87490a0131862bb8c5f89620ea41e9473f8eea1ddc39f4c5d8bde107421a4c5b8c7218f42a546e78efe1b9a62cc03d06e2180c1b74c578e1231563af868e98a70dc4628c5130a3a17a2627c085003d313631687490eee1e22625c03d07ea0dba624c3ff0119311e1f084188e6f1dfc39b4c4580f202040dc4c438afe18d2620c037015a013261fc77f0e3930f606e801e9877087c2d34c398c5a0bb43c287870de130de25f8634986b17ac306850118671dcc3a3c7870e8d30c62bf8c2f896e18d2616c5e70bbe061c0c4828c8c1f17ac2fb860e884b108c212801e9857187c12882c305760a9a305c5eb0c1530a6205840f137d) (q (ReplayFast.packedGroup 6 0x2f5a737c5ff1cdb18ec30d4c9199220112735c5eb094a1832734c0d1086d399e2ff861a8f0b1e1426e4e65836e0c42731c72f08692d1625f83d8967f2d1459f814115e539862fb8c349cbf18cc1004e5d8b1a1cec33f4e5b8bd61832728c4ef0a012c5631981628a2314442f44b0b962a2c2a5a3c5f71cb12c567288b47028a2c52585cb0b17153966139860b0cb7196c3be4e5798820c42670c021008633843af4e558cb210da6e6cdcd0c9537ae6f584349ca717ac305877316831d1c3ad85d10a012c2e5a081471615394609f814115e9393e11081d69c9b324c0774e4b8436075a724c5cd0baa113a723c053040a19fa722c4e309a9360e18f8d829c8714241b04e41817632b271fc4b11bf538f602a83eb0e8538ee109817d196d38e60c482b1027538de0578e3583060232719c0af1c6306140464e2f87fa0dd2716cb2d004e2d42715c56f1c0938a62778c349ba31414619cc330c151f9e2138dd08fc313bc27f47dd8fc21f7419e87e68fc30cfc19c87e09c4f16cc16f877896732ce41ae4e2580420ee402d46cd8dda1b32711c68f0ce2016a710c173017604923c2c7410f09387e04e83e119593876111808c9c3702d405d8ae8995b00c46564e198376079270bc4f70c0a17a270ac0630401384e0c380c50201384622b8e0f87f60dd26f8c3f51be138360c482b104460b6a237c46708de0d32705c2cf04b60aca704c4bf00ca059a703c3ff1875381627685009c07107421b474f8e9e1d12700c2a1061937fe25a86349bfb12d46d74dfb884e125a6fcc0bf027537de11182e29beb15d431a4df387fe169a6f8c32706e11d5e3a487569bdf18dc31a4ded87920c841a64deb8e5e1e1231cc6390c6936c62b58db09a5b04cc6964de98e521d1c27f85d50869379e253833f078537961998c609bc710842214de1896201946efc13302c93776303828c8eb31bf43ac85549bb7181c07e828c9bb307b415c4dd789620ea424a4dd5896637426e9c6a50f09374609984969b9f1dec3054dcd8e5610da6e5c22305c1372631f86349b6b12946da4dc7886a0ccc1ee4dc58842125268dc2431a35370e66982ee836306c40d3808c9b830a741884dbf83da15826dec62d0b96182a6ddc1ed056536e60f68db784ae0aca6d8c05500a636c26dac051009e36ce15f814f832e053a6d8c4ef0aa936be3208634998f088c1588cc69b5b00cc3858707190e32dc00681cc9b57029c0464da98962126a6b2c31f07060dba2edc50d0ea2176a690c19b1aca0162567c35f1a42011255bcacf155e085c55b4da7804e00c40498da30ede3696344866a9b47051c02c42cd84120ba41664da189ea157a567c20b04122b3a6cfc4b902cd3676012837d06be2ce6690804296672ce42848b3289a3134421384949b37061c062813a9b3315fc1ed4d978196095c09d4d9582f209b40774d93841a06ec69f865f0d86079a6c8c38f069d363e04b8029077e01726c6c13b019a12526c5c395009936260c884d48a53148c29485e889f713ec2f44d87897a18d26c2c32b065217a264fc053041e327a648cc9103990c161828634981f0a8c1724c0787ce0f8c6078c070a32360e1c283709b030f943a14d7f807206340464d7d80420e041df80431af7338402d4d798b7a18d26bbc5770ac934c601c8d309aeb084465b4d738af618d26b8c2d3011935be2bd8c369adb06446244d6b862a0d726b4c5930119359e0ce805b1acb19b43554d6399560d426b0c4a70c59352e1ff8d4a863b0c742ed4c49845631226afc6850cdd357627a85369ab715d42b24d5999f210526abc5ab0a8935561df805a9aa70e141b74d5181e2325c0e84d4f863e0d326a6c44901ed326e3a18c9a9a0b1d0c6824d4b8456169a646cc8d033935260788ceb99d6049a699c31f06ed34b612b82b89a2b111428383769a1f198c0224d0b87fa0c7c1b84d09862a0d7a362c2050d8a079a67fc56f0eb533f618f838506a133de38e841499df313427f4ced817605ac337866b0ce21a3434a86af01de04940cd826905460b9c16d4ce78cc60122671c31f06a1331636581e6996318b437c82ee99570c9419185e8852308ac1714289851217841484c9982ee3262653c04f1a5932160198c8498a700cc65547918126329a3c7c03d18a5194e1f486528c8b00d4322478d813a34523c5c3e519611e261048cec8f0f015467e47838426343a3c0c03519891dfe05b8ce68eef013c671476f82da34ca3b4c16d19fd1d8e0b68cee8ec30f8c684475f809e342a35ac20d0d6901160178044808300bc0204047805e011a021c02f0085012601780488aab18742aa45538c3a154a281c5ed0a0504960288124839700cc0e5405d809e01720f3c05303cd049e028812682570144095435f806a0d7a02cc04f00b10e7602a839c86bb00d41ae4363806a0d8a1b0c03506c104a6028812883a300cc0e841cd806607320e7c033039d03de01880f681e300c407840f3806203ca07ac03101e903be01880ee873701541cd405b809e016a02fc04f00bd10ee2f7843a887317bc21c44378bde10da1cfc055073d0a9e30f82a68557187c15542a98c3e0aa2308c5eb0c2110d62f784348a0b17b428244ff8bda13fa280c5ed0a011b6e3bb86da8e931ddc3a4475b8f0e1e0a38cc7870e311a863c386a0802f1dbc00b46858ede1a123a1c77f19ed) (ReplayFast.packedGroup 6 0x28452946518ca21062209c41316952986027805514760f245304b4b806e295401c8a5102f600b4264c4c90d012cf626c8a5294bf29643f28b83007a2d641bc801b069e00f426083b50962297c57c83c9092a10846134a5f807a00e459e803714be2d2c0bd83e5013a00b40108ca6969700ec01e8b4b040e084c10a8b4d16a62d6c17b85b90fe52e0e08a8a58969f19643084a59807a00dc586844114b20dfc5a74b578d26132639e84c8966b17d43054ae58106020432082e295b7026c0ee82070e8632b432f800500811ece22481dd0f652a560dd8c8494cf15f431a4a578d6e0732402c03b006e081c1028a948fe7020c03c824e8fcb20145338adb14ae0de401b837b022a11e46138aba8fbb1f743f2833b0fe5295e56d8a5710092b6e533880506f200f408a8479184e3a9a533cadb1015295e01e8037022a2af2402cadb14ae00f401b8a5f16b22d3c30c8ae510120e0459a846d0ff6299c4024b3594ba2c361bc8c2695cb2974571c37914c5299e2fa860b0ee61dc43a3824d1c92140a52bc37f14ad1ed60ee87b494c711e46134a5794c60de400d8ec114b9295601b803b14aa020c03c82150426081c5338a5b19d2295a529c11b14a5298e1bc8a6308f2309c52e4a63806e3aa45314adb89ae1a1a56ac7090e0e315465b800b01e12b4e277856b0a011f5e3d681970fad2b2e2db8c62956b16ec2a5479180a21e42407c4ed09fd14e61098d108a6b14e42ee85348d0f0de401e803700361e6c3438abd1d4e203c5a7882188820d42407c687007a1e6c01b8abd1d4e0e04604803916ee00ec5e884090822103c1bc8eb10102034401180b5101e197c33086670d1219b464486d51b2a2fec4108b27156a047c7438153027a2e5c06a8173086203c42228484956b00f401d8bd117d23a5c103823a904300dc01e875f1579203e01b803d157a302c01d8bd1003634fc5f48351069e203c2a5843f1af11a1e3cd803d00721a1c4108b828d0f2ad43cd8115010a020401e868709aa2d5a343cab506f23ac420884090f3629dc242843102360e0403c803d004602d44108bbf183a10f421f8acb166a1a1c09e806707921252343c03b007a2f7c01180d50d0e199469f81fb17ed2b2e0a38d5e90432ad4754481b90362e340a28b169037051c09f8b0c901f159c2bd881b1042203c2778e7d0c212ad62228a7707021e6c204841106f200f401d803900360454236835114ba2dfc5ed811b016a2eec3b4868b18aa19b43328d3f17e207ec3af8b30954f1e543a14a818752157a53bc79b006e00f456e8a77080610440428081022a046c52f8a8d1502111426a4a81806e00f401c8a7302da02d401d8a9f01060204656820d0426081c5558ac715660bdc17082b11a9229fa53bc037007a01540288adb092229fa53ac57f00ca0f723cdc40f0f36208a535c5070a911e6e1bf8403081200dc3cd8ae315863aa4222837f006e04545328a7715c629ac08d8a9294d705b405a8d4901e22a0434584910e223af4570479b86f60dfc201840908220de47588085010200e401b802d1d7618c431f85b70b7a37ec5358aa709aa2b0456a8a75156a121421e8115023612545318a91016a05b43cd8acb15ca082c3274acb8106020413482e315951e6e01b804f0f360f245254aa786f23afc5694a6b807600e401b802d15322a8c5358aa7152e12441058aa100aa0c641cd87150d0205b408d8a829d8311b41a84ad386f60dfc20184091d6200dc55d8ad315a937ee1bc840306fe0dec75d863108123ac40428081006e37ec26a8ebf15762b4e2368ad29d7f11b46134dfb95aa125c6fd843d09093aee1bd837f0806102475880371d762aec56a8ebf15a533d625e8cf49d7f1084257811508852b4e01b837b00720dfc5388379090a046c08a8445151629740b680b501e21a2c3888d4914fa12445698ebd86320e6a75dc3791d76309a720c1731c813aee1bc8eb31d7312bc31a4a3d947a28fc0a28a78947b051c09f8a3c9d67006c2bd834e9abf016c6af80d4957f00dc02780550f3629141e48abe8f3b32b4236879c9d633acc30c8eb108fa0de401e803700363ae455e83511d4d3ae61bc803700360dfc1bd835115753ade7538abc959f00540038ace9d6b13545484a77807200dc53b4a93806e2a4a40dc57b0aee206a759ceb115c60214040847509a93ac624187e29d5f064c08f4ead8afe3192755c24906213aa6042808109a9297601e8a5d06fe0e045aa4a5d807a00dc52f837b14b93a9e1bf83811801309e00d83508537180414d8e6c95c700f401b8c2706fe2b8a752c23705e9367618a8d9c99e733cc11d4acb807200dc53a826d15953a8e2598ea18266058274fc0b519593a7625e84bf06993a6e25986349d3300ec01c8255051d3a5e01e8037157a07745f44d198cca1c241bf8d189d2b156c2ae8530859b05bc16640f5992603d2322c645039931d60b9817518e93a4e25981669d231054687cd0f0e413a3e62783709d1b0ff41b84e8b8a42075a744c07f00fa16a2743c0af05fa138c0dc4e858416025465b4e83806205ec33f432f88520cbc2f445c7841a07422e1c5c30c5e171a740c1551bf1134625883a109a135260b980bb027e352273fc0a5009939f63b9874709fd39ee30385e89cf30a5463b4e778306387273ac57f00ca0802739cbc517a615445ec4e71838a))) (q (q (ReplayFast.packedGroup 6 0x30240bd83e50896020c03c82fd032a309c21f86350b7a093a225c039007a2ddc01d8bd1005a0a245fd821304da1e5c32742f3883e00f405c803916ee00ec5e884c11d621a1c404844b05e60b0413682890f810bce01e8be903262fec17e87d305e6334c308444b837a00f420f84c10d0e00ec3da8bd081b33224613843101b1107e08d80b8866b05ec077426b8702307a0cac01b0afe0d3a05cc1bd082600f405c8195176207ec01e8023162e024413583350cde01621ccc43106990cd6135803d00722db405a802306f21a1406a8431184e0e045dd426b807a2c5c01c8b6d016a008c0408019027a206c09d82a303e62eb401d803d174e06ec1068091009e0de4016801b03ca1b1c36580170ce61d7c1da8335069e2eea0cac413007a00e405c8b6d016a00ec5d381bd0102006469f82070cbe1b0c3448d951772065409e826b103638e409d8bad05463862135c413037a02e401e8bb300762e9c69f865f0cce1b54650820703ba026c1bc823b178216ac01d803d174e07dc5d68cb90c3229aa0cac03d00722db405a803b196a2e9a05cc413037a008c1bc803d007600e40ca826b073201c40b6816f16ee2dc45b98381063a34fc0ee8b7f170a197c330861919423224613843101aa004405c81cb168e11e44044399837a104c04c802306f200f401d803907020c740ce86ad0cc61a1420f8d3f16e20e645ed441f807a00e45f88b730733309c05a843101a909be01e803b1d2e2f42135c4e9063a06f41c0826b032a104c04c802306f209bc05a816d19190c7626b85b084df00f401c801b16fe2e1430c8e9d14a109ae0ca841301a200e401b811f0f2606f4209809900460de401683810c1a135c23c847109021ccc3d287a70f5a05c41f2841d0bea067430586ad0d521dc4331868d0e86093402084510ede070c01e803b17b62f843d081c18c3229420cac413028e04f40de8099007a0de403c803b007200b41c0873503822ddc5b88b0516fe2e1403383cf0c320f245288b8116e61d9c02a83e11a7e077432f86670e861b540ca8238838304f420981bd0702051c01e837900f200ec05a816d03822f4458d8bdb17c2019c1e483d103ee00f401d8bdd00aa1e8431a861914a22f2c0428081178e08146138e1f087a316c22284d5092907060b68413016a04f400c81bd07021cd40a38099004600f41bc802d038228c45178b2716622cdc30c87a114a22c8c3b38d3f03ba1d8c688865f0cc209bc1358b2f0d1238e43b48b1f00a6364c2258743083e0e64279831c8f43006c2588405887e0d32201c4b107b107060de841303f605b400c808102760a8c04c803d0ece10143d0840303820f8461144058ece01e4033857f01020064258816d02760a8c1c08099007a0f242488bf1183a18d40ee876309b20f94688826903823054572879e88071d9c03c80670afe020400c84b102da04ec1518099007a18d43d081c107ca100c1f383e1080a308461284e10b6e201a3d0c05300aa2f9c5fa82b103ba344460c4767807a00641038213041a2fbc71c8be2838305b405a8099004600f401687430cf2193c32f8cbd008234fc0e081f703ca2f8a39ac13f027a026401e8079007600e4016881b17222e5c5b28b9d1742019c0b683cf07920f445cf87e500aa0f845c98d3f040e1d9a399c47908e212043d287a70f5a10742fa844f0e6a373a306c5b10f5113a620980d1007200dc08f41bd807a00dc2098abd037a046c54684e909ae00dc01e803914e605b405a80f10d1a1ab4349873d00f202840ce813d028e292403384ad0afe18d42708add07ca1312274c037007a00e45398413157a06f408d8a8d02da02d4078868d0d5a02842d8819d027a051c2748a488b63136434344e9806e00f427481f7155513a60508037007a00e4539816d016a03c434686ad0d1632f401d8a9f01020064029820d037632b40f284030546067409d813f14fd0cde0a383368897014c0dd8646866f024c02d41bd806e00f45588abd08f2120408d8337095a06f219bc413006e00f455e8ab108f2046c3ee8a8d014200e4539816d0902135c05a803b153e00b42708add08960f9419b819d0d5a1a343b78d9504d213a219bcab10c8200dc01e803914e605b426b803b153e28a45138413010601e409e814b028e05245248067076a0cdc1278ab289d32b9456343378142081c19b85b10c1a209a19bc02d0f4219420dec413006e00f45588a8d06f201e427486350982309c56881bd027a051c524857f00cd06f6209802b006e00f4050803914e605b455884d7016a00ec54f8a29144e00b40ce86ad0d0a1a3406a876f083a0cdc135826f089e1ccc39a876b0ef606f430887a3002d1f7631e87dd096e35ca55ac1471acd1f7601b803d06f2006c1a687dd15a12ac601b803d157a046c5468ab109b2202a558c03d006e1114042808109aa2b72545c03d006e2a2c1bd8a8c953b00f401b8a7195be0dec56b4a5d86f6291a52cc37b1561104e52c8413007a00dc52e8abd14cb0dec55d4a61807200dc1bd8a708fbb0de43ee4a5d8826045452e4a5f86f62a7252cc38106fe104c01e8c01022a2d5252ac7790c21104e1bc801b069e296408a841294a700ec01b80a11505294655a87e5860a35e43f944138fca297c1f78a59007200dc1bf8a5114ca112459e803714c2295401c8a5102f60ed401684130ca2) (ReplayFast.packedGroup 6 0x2a5e1fc85a495271d6c548c7730c212a3e5d784d917d52a360d48e009517007c12f842b0bd12a166f4877290fb028c682482b905621f4738883a95070fe42d84a7f8ad638a253ec58313d129ee19e8c5c94f3065c53bcdc30c1d29d60bf808c94e709242d847598c3a1d62535c56f0c5929a62b48a1294c71dcc3054a5f8bda297a530c1970299297e30e856b09de1d6250fca1f0ade283a52ec2250b49296604e8e9094a705d464f40d981260362528c09d1a31293e0278e84949b00cc71d4653813a194a3cec56b0f39292e0bb812a94930fc47214a47812e3552522c21d1c6d290e0c28e449483009c6d14a3f812e35f23c5c0a10f151e2604f87888f0f0fa43c3478184221e023bbc0210eed206e259881a8ff712bc3fd45a187c2168219bc027066d28f625f8a74946318fc7554a2f8ad61f82514c1910521289e2508e028fcf12cc3f3476f80621dba3afc0910ebd283628a8e4a939b038c73c49c58a12191240dc1330931202609984970bce0ae2403c3ff044a0232402c3fb08ae35923fec7750c151fee09986c28fcb096c14547dd8436076a3e9c56f09fd1f063bd8c7a8f6b179c14747a99926010a3d1c25705691e861fc82250ab6168a322cacf0c89171e0dd85c68f3f3034609855117c91e7619f87e08f371e6c3ce85710ade270a3cec79b141a15cc4e6479b8ad215b42b589c48f3317e42fa8a1c8f2f181c302837284d70dfc1354793933e160c4d0476783e60ae23b1c99f0676272a39ac037014a3122399c0a500cd1b0e21084968d0f025c1f38ca68c1b32ac00f45b18c7e17122d0c317076e0e6a2cfc2b905c9139e28c8e8c889718dc150861a882715f412743c789720f1631e8a6686af0634171431d8b3e022c2d041c78ae613fa0e0c5f309da39f430540b98ae630d200bc039006e005c0e380b903820dfc08d8a6884df1bec1cd41c1878a02e400b8ae306fe29820dec15300cd03660138ab4810718642a5401786f2020c3d084130172071c08d81bd06ae020c1378017012e013c1bc80370382309c1e3860d150a0c740bd80d8863b071c0de847908da29dc2254017807600dc0168a93154a2b841dc801684df02e420981c7037a020c1ab83e306f2046c01d803709ce294c5418aa114822a9418e805504de18642d88a51152d16c601b803b02362a0c0b680b5003216c40788cad0d1a082440286ad1536067409e813f1c7229ea2d8c379006e00ec0428081088a11245518a6309a9139e0418ae30106139c2368b0c89cf02e420981c7037a020c1ab83e306f2046c05a8037078a2a3c51f8a9300aa09bc2258687081e10440bd84490ffa32b475982070fca2a12225c1c7023606f405c8037010a02043fd84491d690f1e1bc801b076a0d3a1e2c31d1015005e013804f016a05b40498017066d0d5e041837900360d5c1a743598b2214d21abc083037a071c1da83c5078e0f24225830509ce16c436140178cde19b4346835901e201d41ab80168b63104c01381bd038e046c04b87e5152605b42d846c3837a071c08d80b9007600dc0168a3f14820f8c050831d02da29343f985ab0b72194410a8a4e89cf00dc02787e51499112e04183c906f206f40e3811b006e112c0278a3f063a298c3cf444b81060f240de81c7023602e4209803708962a1451f80a301b205ec0b98a91092229e206cc027006e00ec5418207016a0de401680d906b1112e04183c9076a06f40e3811b082602d405c803b006e00b40b6860d1482290c1f180a1063a081c22584e7089206745258491147918360b68413004e024c2d8c31d1569112e0b6809f19590d6634583590cf1020e05c81bd089600dc0418a59040e071c08d8a8b013e05b420980b5005a16c418e81a109ce0a743cc45b181720f8c01b81bd010602e452c81c702362a2c17482e70896081c04f816d08260204016801906f60c7456285b1033a04f409f8a7d027638e41518aa9037607960f286cb1c8d16c60b680b5006e00b435684e70d1a014c028876f155229f4279c2691c19139e35686a90d1a1d0c1acc35901e1020e0de81c7023602e42098037151605b404187f305ce07ec52e802708a3051c0498d20810702e401b81bd0826071c54e85b908a20fc4225811b151605b405a84e70142020c029804f155207d45234083842a020c0408037005a193c134826d158a13a617b82e289cf0dec05c445186f62b62225c03b006e297a202c04f00aa2c720e3c0b908260de401c8037037a29b405a837b07c62aec0e3817b0892112c5568405004e07ec5224405806e06f41bc8413007229b405a80b907c60dec55d81c702f611242258aad080a1a2c64484e9184e00dc01c8a6d016a00ec54c808100f210c406a813d08f206e417e846d05122ae413687be889700dc01c8a6d00762a6400d8207014632b43ce8abf083f0ed41a641c789d206f401b81c70171101627481bd006e02e4209803914da02d40ca81c79582138c3cd880a802f009c02780b502da0cdc049866f0cd61a3400b8743038e03ba179c68d01e109be00d83cf080906f61bf80b8832b05ec22480f0817300f40de841f1d4e00f420f8c0b06f202e413784e709ca065431a426f837a107c01e841300722ddc04e803b17a200b41798c0902f60f942258be904de081c69f8aa70cbd112e20f81bd082600e401e8b77016a0de405c809d05e6)) (q (ReplayFast.packedGroup 6 0x2c4e589813f16112e260a28b889dd709941884ee98456169202cc02100b13b9e05d80f09dcb02ec0934ee383120ac46c64ee18c12152a5b1c16f16c53b7e0108042855309441544edd831604ea76dc01d069d336e0b68cdb01dd3b665e8826d17f53b5e11081d49dab0fd41938376990b003c00a8c849a1b087c6868c3a96ef0c845bb4ed387e6163a768c3a91b513b3e04d8cf30089196632c8b349d9b0f8420b4ecb99a6007c06e82669d9313dc1b6853681fb095407e4e538ade19562f68e530b9a172c32a4ec7896637ba562cac50b26157a145c2c1037e0a2a762c3b109293b0e1498c769d830af43ad430f849218fc187414f84a2129415e814f05861a7c65f82a881fb0a5407e4a0f8afa37224e7ca0f0ae6273a75fc17f0275349e0518d26993b060c64e467b805e19ea75dc5211b053ad61f4831906b93ace05b816b024d0c0618086349a9b05ec6a64a5d8ab62972361c4af0d853ac604d80449d5319940214ea189ea36fa74ec4a30eb53a5e30388009d23156c1d94e8784a209c2227c41d089d330e04c819b1986010a742c4a10e7d39ee2548e5a9cab39543054e7188921da2731c251058609c2730c25b1b7517062be863f049217026e3c6051d3136fe2bc8dbe993314b465a4a61857e2982546c63b151929461f18a5098eb12cc6e349bf8aea26fa613c065184d30062598c008aa715ac2a9473583221cd2520c093148130862598c208c9f00c43274c0782d631d256ac3e1180d18ce0288c9887af00c456a43d587ae18cc1ea4e5182da35f259cc381004a010a35cc6b90cca010400381cc8ed329441bf8c550ed2004c0028b389c8301447204b418bda2d02724c24704820232635c12118d5391627b836e9c871d1c2824dc39b86182a71dc21f1c6538de0cb84a509b9387e04380890b4903ee2ef85e1019d036e5aa801f01b604bc21580fa9c3317942ee828c9bf714ac2f44d5f9abe260207dc0fb019d2e363038b8c9bef095470b49dd86b627ea4dfc5910ac126ce4df89dd094626ca4dfc4a1094e26fa6f5c0e302cd327e64f89df094e270263cc0e318f10ad60c882b49bbb04bc07081649b9f128425189589b8f038409881649b7b14d46068c4a984304c46104da3884e39ea523c029148d366612b82669b270c8400f4d7d816a03c26bcc55103cd03f607e8c7d0cae37726b9c22b0b5135c61fd83709acf11247204d5f92960b0c4824a938bd62a4a6aac3a507a53096259842f026230945bb849a984b12cc6128497076604c46274d498c0a32e42f44d3f99a617a2697c2c3128d348601180429a3305b46564ce9863e334a064c28f019217a2672c0e1003d334e12c801e9973097400f4cb58452075a56dc03315b5327e25084a31369324e16182bb14ed32365618bed191707745eb4c7d8c0e31f2631c5e70515316e0328b44989b030406185e89893061426a41a38356068a613c4bf1b3130962598494984701840b14c21885e125a60fc21f049d30761688d70983301841238200982b12e40d780e31d4130363018532981317dc4814c018266126a5fbc5af0ca12fd603e807b05c52fc618f837297d32d6c305479d8ad6129c3ce4aa38bda2a8a3f3c33f17d1133626687e697df335420c4beb8c7a12e431a4b0d867a2c325f4c33d130d091631f824506212f9e30185e917c713dc00f4be182660ad21a4c34908852f7e2b58c3494ab295428044d382661f9c2698b8297bb15ac5e04bdb8af60f725e5c4291c2d2f1e31f8d6e94ab1d2c52a4bc189de39825dfcbbf0c21079610281e48f3b17b430e879c977f1dcc5ddc7471ca12ec619f833d13092e065c08a06975f0cf44da485f8c6e180414b885e975b1c442d04ba18af637ba2a9c4ef0aa51f8630e8c4d0fc12e4e5c982ec973f07142864ab38bda2aca5ceca9b0a092e5e03f84d497270b7c37a4b9184ae0a746644b8d885217a25c2c29718ed2e0e15c8df705692e062c18a0096ff18745114b7787ee0eca59bc121166d2dce11481d495770da455d48698b9e21a23e0c72f0f812dc61d083d296db0fdc26a4b6596aa0aca5adc5f70be623fa5acc2b516ab097c00f4b5380aa387a467c5f70bea233a5a6c77d1b792d2e2fa85f711e12d1e06a8c8b03392cf61fe836e966f064c0b04a61894a2982598c5e505652cbe12d82d7056526ee4dd84a3094a21824ddc9bb095621da593c6050c192c8e59189c1095621ea591c4a3094a219a58fc56d0ad626aa539c57d14e52c6e20985c2962f15ac61987e0961b1f84582ce630e992b960d6816695c70cf421a4ae1867e37a2197c607065d2b7e25386fc8a170d6c30587790ea2142a56ec4ed0be630d256cc25b15af181414749a9892617a2434c5ef1bd5217e29e861a8f3b1e743254809896620223cec7490f39216e42f89a910b6128c43449a9894a12ac4d4485f894e1284254885e95a3065c65842f18d4e1be40cb82bf05720acc09082c1029e0bc402b822d04012b3e2b6856b138d2b1e29f8534958b0fe42e24abf885e04e424b41c18ae6070255dc6030a612ad615685e895671874277856b0ca92ac62ff853a955b180c29d4aab81be34ba554c08905c51cfe26e873f0c152a9e1618a768fc7005c3f14aa583120b82551c56f15252a7654e8610954333943054a9f866628f20d1c1a301192a7625f87730e52371a54dc72f0e99) (ReplayFast.packedGroup 6 0x341c385873b03e62bbc10885510b1d35e61088d789ab3141c6ac8d959c962bb26acc5070a12381c58043d787ae0d720c3cbad0e3d06062908afe810728ac0c083790636020c57c8f6f15da02241c08af715fe360c6b288050a0e1464222845f15fa2c0457384e7042a3d7c7208af503122ba20c0c31b01062be47b78aed03020f9c1f283e116022bf457d818f0322062c1938ae715ea2ba413681871476328c62a8aff0cca3cf43d4cb3915ed061e0c083e115f60f9457e808315f20e2c77c418194560c6c7b78aed03020144001800b15d2061c0c48ae715ea1ea46ca418195fe0604575831b01062be47b78aed01123de458085191b062bdc7bf8213041a081c57a8aef15e2064477b8afd16723cc426c8d589f031c9420a4f7f8112020c57c8f79160214646c18af706363dbc576803302d23df665b866316713de618d808315f23dbc576803302d2022410a8cb70cc62ce40218af7000a0c7c1c2836f088a32b470dc45f15cd060618d8f6f15da05a40c0817f0306386c573431b813a028418d4f479b062bfa3c1c38915fd020e7b78aed006605a4044808707c61e0c573818d030e063c0c08af515d22bf4575821300a2028465b87071e8e28ec1bf8c3f0b56020c7be8b011ef20d7c18a8aff071e2bda7becf4714760dfc7b78aed00661e0c573818115d602841f1818715d201440b4818d15ea084c65b86630e0e14247bdc04300120d7a041cf6f15da1e0c573818d15ea084c0b4818715d201440c08aeb0142063c57e80331e8e28ec1bf8c3f0b562bcc0418afe9ef3141c2d34f478f063d1a7b9c37b1ad51e0e1f18f6f15da05a43c18aeb01423de42248afd0322062c70dcaf515d2386c109826d1ee53de63c18aeb07c602843b48a2a8f070f8c7b78aed022e05fc0c2818314762ba457e8af5013a11243c144e787de2be41f983eb16022bec19384e69eef0a8c095431b86362baa7bac6930e1a0d8225ac4b508853dce028864e9ee3003c57783630a0e393a7b7c0871cf207527b6c26903a93dae0c681009ed303bc0b6811b15d53d9e1fb8afc9ecb02bc6984f6387c20c5c1ce438d871a2bfa7b0c45714853d06283822115de014c10d8af104522c04018820301460f9c2d78e5c8a2f0a940954369960216bc1f380a30a0e080c045844506d2145c573803102f23d7c576822115de3d047234f5f82f200c41368d51196e330435b801103a13546005800d1aa13d761138f5b945a2bb228bc36d0a2d3d663c78afe8dd70ba43a186a90cfe1bac134827b059a351c57382a315d2193c79980b31ea10a0e0b6816f15ce0a0c57a4d139a2613527abc26905ce2fd27aac2f714513d4e22284491e8530fe1f28c3e9e2306442ad8f10995f32bc5794d2b806e34aa7a8c13d02753d3e0b782090e853d36029820f196d3d2e1ff85a49e9301f403f85a69e8f04345734f4585ee2bca7a1c10115cd34461818af28ebb0dfc18dc119147500565168aed01461c3c38e875d0e0e1cec1f8803506fe106c00a85071c9e075c57782271c8e2bd40bc8ae703b209ec579401586fe0fc43b08d0706c2005457d84c306362bf2366c21103ce1b342c44ca984ee2bca54ac053152932465778c7f9c1a2ba208bc11715e528b638d8a2b9476271608e8af28e37028c10a81dd06fe271238bc49115f51bb6103803318fd1556001800d19210f0e28c8afe86af3444573431b87ee00ec0b4849115d205d40b5817315ea2bac5738227050602340da8356802b003c10585af01460f8c01a86811a0a1c94376841b002a162a0f2ce4f15dd00562518319062a0c6c00a800f01460f8c01a8a2b145a15b41e187170e361d4c37e855519520aec0f24f418e76163279fc10f15e53c8e1158f231ae504260848aea8a2f117c1b745118a2e144279ec38509cd2cfe030816696272c4c59f4f3b92f6251416188fe9e7323f44bc82c312853cde22e84550bd13cd6276850e9e6702640cd4f31877e0edc57d4d0f813a343c7664ce181223382797c3b71d9a154438f871107393b361db8ecc9e5b335420b4f2b995a0f5c794c01306b93c9e5d28bd516de2f4454c83e51ce13c9615c818905653c8e2f285590b3d3c86065813a9e3f23bc49a82c312d53c7649c88f3058625ba41fc957057e0aec41f4f1b8c3e246236ec6010db933ee21a872d0e96071a092c0bb0cde19ac338868d0d2a1abc6518cfb02493c6625484ab13591cc63078731185537fe31e8dfe9e2f12b431a4f158afe30da789c5e10bca14c2788c4d5095a126a787c14103393c362be8dee9e1718742b684ab0eb53c2600e842d1b523b7676e84949e0f1294250886a96b3007c09c8b589e0b06dc2424f03816a05ec0784f0185f228a277fc56f1ba1303604e8b388fc315ac3f04aad981a2ab41b4854a973f13d42b047fd8bf62e7a371c7fd0dc53bf61618efb8c3e0aec61c4ef988ae312a779cde914c509fe2f4853b044e09fc0ea4e3b8c3e396a65cc3ff1c75206e1d4881a856b062c15a4b2799722c9a743c1c51d0d067e26c819e9557108412d813915552d1e05a816d168d26a64d482b8971315e40f682b7056617942488564937f13d44df4b139de62e245894ef78b721e82061c0bf0186125a77ac5911b413bce0a38b1298c7177c63149c587e22712778c09100893bbe2fd81c51cc53bb62f784a90eb535762d28d5d0b4d)))) (q (q (ReplayFast.packedGroup 6 0x5cc03580510062156433c86970166020c60742478032023400e8e891e460b945aa8a8b048e0ae22accf3f15ce01a4576839f04da2bd41348af1078606045808121001a2be400e801901060f7c1f4808d15f63a242ad82e516aa167a1cfcaf100eb028c03a800d073d0f0e0518181160201a45768f3f15ce003457c822b15ea09b41f18074830301a4576800d15f215641e1806915da3cfc573821d15ea09b418d818087870c6c0068af900d22bb41e18559945a2bc21e1cf3f15ce01a4576818115e609b457a83c31c81145e6838afa830300340c08af88787003457c83f11e7e2b9c0b9805100d602cc134831b0c9d01a603483c30146392c57843c3824201a41e1855900e90f0e0068af91e7e0fc4580822903b6097421780ce80d332bc03442f985ce28a2034c31b15ea2bfc28d8069001a2be4580818187e201d679f8ae700a205cc036c0b300d6193a034c00d15f22c041f88f3f15ce05cc028803100d602cc13485a515e2028c76b867915de1a5c28b400d938a28ec03a850700da09a479f8ae700d6007400c818115da09b457a8af3001a01a40bd816d02e62bf45758ae907f60be406580cd1c1a29145778af1037607740e68ca10cbe3274024400d9e7e2b9c036818115da2bcc1368af5138a28ec1e180750a0e09a403580830d22003433bc4e915e1003679f8ae7138a28ec1e180750a0e01ac059801d0146077400683fd0d723154078844506de0de42aa8676801b01ac05183c300ea141c4e28a3b03ba2a545778f3f15ce01b41368af504d21b4c376800d00a20b9c63f46d38b5e2c02006c0a30dda08fc0068a570da51a4610e822315e22bbc05181dd152906060c080748a5f345c57643c380ea0f9c1c6c3c3160101d600e807506e20de479f8ae700320c6c1c68afd0a5e28ec348807302da05e40b98aeb15ea2ba45228af115fe0e1457b8b390cd21c943d4841709223cc23d4c5ab0b5e352c580469d804a343c38b4691803a01d41bb8f3f0a5e28ec18d844515ce02cc078869118aa0f9c3328b0116722bdc79e8afe8a5f007403a852e871b0c6c00e807506e23cfc573817b07ca1a441c68a3a8d23007403a837106f20ddc2228f3f15ce01ac05980f1195a31540018ea881ef0ac457740759e7e2b9c03580b307be0fec1fa8afd15f605ec02a831b195a0c6c79f8ae700620f7c1fd8afd02f601ac1fa8afb00aa1d0c32f801d088a0dcc1c1838b15ee2ce451d406d80da0fec57e8f3f15ce0f7c0bd831b016601ac1fa8afb00aa193a036c01d00da0dbc03a80f388ae2bf203ac31b003a01b41b8850706de10ac2228f3f15ce01ac059817b07ca33040288d5115d22bb4065807480db03cc62a8665071628ec0368aed01ee2bc40518b3915ee3aec57f40f781ee086c34e406d871628ec0798c550cca1a44643837900d6292c3d48af100da03da3d4caff070a1ea235ec6bd0089292e0ee8eb10d7b001c0e540f386f23cfc5738ca915ea336c034807302f605b40b980f715fa2bac5748af1022e032c0668a3b14962bb40ee86bd1e7e2b9c059844501e51af607b8af100d6007404183770a0e14a40e78b010d7a16bc3928d129497089c5254cdb9e7e2b9c05980ee99533cfc57380b302f203ba07bcf3f15ce00c403580b3003a32a410d821d04322bb457a8aef02f2014c07b831b196d325e64b85c699533cfc573806b0166007400c8083011a34ac04780af14762bac0b680ef0c9e315402880030cca2ba402180cb019a32761bc8f5894973cfc573817b02e62bf4574848f019601d40eb469d87ce2c0429681d68b4b086c7b640f78d1a1adc07b8d150b8d156613481d88a5f0e341b845278546292a232c3f715f50e7e1f18af880eb149c29785e880d7080c03581d5073e2c04035825d08ca10bc03a446580d6080c0eb439f80d6080c0ea821715ea32a403540c986fe28aa03ac5251bf501ae101801901062bb410a820716022bc403580751a36169203acaed041a2bbc1098af501920ac400e801916aa01ac10a8b010ab201d457e824708562a2c23280ce848f10bc788407595da083457782151602156c57d854d04262bd406482b115d20a8c1038af10106080c0358d2b147600645228aeb00ea01c4059801d09b2292c34c869d0cc61c5439e839f098a002418c844515f22cf41bc8e0681932bb41038af10106080c035821315ea0064046820d15de091c6e5406b95da0834577820715e2084c57a8215160201ac10180b301060ffc57e8f7905ca327417081f104d2097457582e705ee156426c80c9050e336c5734f7980320834577820715e2084c57a801d16aa0ac43b34c0f981e292a64cc02f07ca0c6c7be4c3f82e230fa506c55115dd07960bc803106363de4506865f0cc61c0c34480ef0016004c7b78b0119322be41f187611e9a141c0f24a0d86362ce457b8cab00860de41bf8af915fe28342908f3706e53de60bc80310636000c004800501de1a4c3468e4b0e1a141c3b08af90a5a2c047b7c3e7042e32da77bc03315de014c32f874315e6042657a817915ce05bc0844eb183ba3ac2720c08309d1381e04c80429a0334046cac17b02e22b9c0858aea9a030fc410880531c0e34042848d949a03014c10883f1006a0c6c340870d0e86197c1bf8d009c0f00d418d86810e1a1d0c32f837f0a0e340668087608b1f0f8c1fb8d5915f6) (q (ReplayFast.packedGroup 6 0x28ec0f98aef1a0206ec18241e587be086c4e28a3b06c62bb46888aeb0132079458083ff07f20df457e8afb0e0e01545268f4515e907964e28a3b042a2bcc0f982f715de0424680865303c90df64e28a3b07f2145a1b1c24915fe392c28d8b01138a28ec2c78afd1a022bbc0668ed684eb07f4045827515fd0c163668afd0aa2119213ac6350b7a093c1828af2848f0e047988d0f062e011c2c1865f0df60e7210dc1f306362bfc12383571602086c576850915f2141c13a8df115f60fb402a8215138a28ec57781bb059a2bdc18f83731ae22bf46bc86cb1d06386a166c3ed07020c5c6ab8f2e84eb0de410d8aed15fe091c1ab8b01042a0e1457b827505990d5e2dc8c1e859b020c01e8d1d138a28ec012831b04362bb41f3808d043a3bdc02142478492091a13ac3fb07ea2bf457d80550505091e10d8aed15fe020c120824704ea2be401e81f315de014c106828315fa0fec0464283870a2bdc4e28a3b1b2a326213ac21b15da141c28483e31ab22c0413a827783e62bba13acafd0636271451d802f00a608340dd8f4515ea05f418e867f0a9a3312123c5070a8a2bfa10dc507138a03b451d4219841632da0f2cf6715f5076e38786ce83030f8c1bd8d0881932be45768207006a0c6c1ef807f001a020c5168b0107f20ffc57d8afd00aa0c640648d950cfe1d0c65b8c870cbe1c1c57f835d1ea609a435e8d8b1475045e18d8227044208a457a8aef160205e40298f6e81f71e0c70840b395e603ec0598af081f7083c0298283013209a401d802f001a020c5798aff0dd60f7c07d81db0086045c0c041db87be00ec006802503032bdc6c98ebb15f60fa457c40fb85d2197c07d86e705460b3208bc37906fa139c57c8afd0a42384207dc00d0106197c33286e70d5e351c7998f5115d103b63ee80cd95e602ce134827b04ee09f413a8ae703ca2bd203ac1dd0146339a036cae702f20d5a035c31f1e7901a60b88e3c801b003457c83e300d201ac575406981660c6c0068af9022e1d7451d80690e1a19a40244069801a2be43ae807515fa01b40348ae91d6a1c5a059c18116020334576807515fa00640358aeb022e32e451d81dd15e101ae0768181160203ec18d806d1e7e2b9c03580b31a31060603a8afd01da0c6c036800d15f23cfc573806b0166020c0c08af103b62bac0b68769147634ac1fb8afb00aa32b20edc0ed00ea2bf400c818115e201b479f8ae7019a2bb418d806b001a2be42848f5f15ea38cc17e80af0eba0fdc1278a4915f616ac385873b03e628342c44181801a2be40668f5a81db01b40668aed001a2be479f8ae700d60c6c0768b010a123d7c57a821d1eba2bc2076c06d019a2bb479f8ae700d602cc115822515ea2bbc0bc826d1a4501b618d800d15f23cfc5738445019a2bb403a8afd00d22ba4059806d02da03b45758117043228ec2488b0115f6142418c87610e1231547b48af280db0334576800d15f2060457a806d043a08ac5788a2d160101b60ed8f3f15ce0334576806d15e609a40c08af5001a2be4018806b010632dc331821b06c6091c33b4363819a2bb40348ae91e7e2b9c018806b152a2bbc70681f305ce3204578421b838a0d6c0248a2a83033cfc57380cd15da09b4036c07515fa01a457481811e7e01b457340cd819a01d457e822115de08a4580805300d6086c57880a31e7e2b9c018822715ea05e4340871500d22ba40068af909221e1c57d40cd80d22ba4066801d003207540eb8d490a2a2bfa10cc3ff1485076e03a8afd00d22ba40c0c0550e2d01d603a8aed0302089c7b6807515da06041138f3f15ce05ec0068af9089201a457480cd019601ac0598d4d0d261c3418d8cc100a601540078aef15f60d8c158850719a2076c2ae82850bd1060657a800d15f202cc79f8ae703023534349870d0d1a01d4576817b089200c4035831b19823d347b8418180ea2bb41348f3f15ce05ec0ec8f4103a901d679f8ae7030209b403a8af48303003457c81811602142479f8ae702f6112403580b306363544660407580ea2bc40068af903022c042848219010609a42748af28433003457c8f3f15ce02cc10c821d15de2bd41368c971a99060603a8af11e7e2b9c0bd800d15f2112403580b3043e0c6c65680fb80d22ba4029805515de060457d40759e7e2b9c0bd800d15f2112403580b3014601d451d811715d60e7c5808cad00a601545778afb01f60f0e2ad8d02873f00345168af881f701a4574800d15f23cfc57380b305460ac457a826d1a9a1ba4166407581463cfc573817b001a2be4224806915d201ac0ee80750a122c0407d805300aa2bbc57d82250303156c09c81f081f73cfc573806b02f6003457c8449016632b203acdad190a0d8a034c00d15f20f8c03a8af503022bc41e1808301463cfc573817300a200c403580b30cf21a5c03482691eee0b92034c05100d22bb479f8ae702e6060457880a301f6141c0358af318a6091e0ee811d147501d60c08af100d22bb479f8ae704da01d20c0c181160201a45768f3f15ce05cc028800d15f201ac059831b07c62bcc6b3864f15fa09a41368f5515e903ee0c08b011e7e2b9c0b98051001a2be4018806b15e2028c2ac86810e1a03ec1fc83ff15f62bf418c844901920d7207dcf3f15ce020c09080fb03022c0457883c3073e09a40348aed04da2bd41238afd0146) (ReplayFast.packedGroup 6 0x2bc575816d0d762bcc13482f7000a014c0288c90800b3cfc5738015015e2bac0b6808f00fe271451d802f0e86329432f8005004a01246568af706fe11146b28af880233cfc5738015011e01fc4e28a3b005e07745788aff015e2bac0b680470e8632dc32f87071672004457b8009000a193c65681c5088a1d8457c831f1aa5004600a808f00fe271451d8b3900862bdc1bf8af919fa11b46b2400b9e7e2b9c00a808f00fe271451d802f15ea05e40058af101922bb4136801115fd002e0058075002a023c4e28a3b1e7e2b9c57a8179019214e457640c980160054059c07d03a901d600a807d138a28ec0ee81d515d9002e57a807515da02cc0058af7001a015457d801500f2364a005c0b30016000c1348f3f15ce05e400a808f138a28ec1c08e4d008502ce79f8ae702f20054047807d138a28ec0178cb70e0e02cc57b8aff1d16075c57c8507030102ce00a8079001a0854579407584d23cfc5738af502f20054047807f138a28ec017853903ba2bfc5788011808e1d0c65b864f0cbe1adc00280111672010c0e88af706fe141c6c18af8808f014c13b401581662be403a801507f6365457e401581662be44e28a3b01da005457681dd00ea0324573817915ea00f40bd8afd1ada2c042d78207014633cc02340c981e603240598af9007a03b400a8aed040e271451d81dd001a020c0808269008e197c6508c830396073c57780070a0e3b54699808d15f62bdc11282471601011e07980b315f2271451d80ed002a2bb40ee80a3008e012457b8379063e0dba079c07501662be407d8ae702f603ca07dc0b308be2be203ac0c901662be4076801515da081c4e28a3b03ba028c03a8af7004a0e0433d855500aa141c57d8df108e63b5203ac0fb15de03240598af9007a03b400a8aed040e271451d81dd014600bc041831f00ea32dc02a8afb07ea38740468af5044a042428383690aaa0de4625410981662be402a8afb07ea3d1a03ac0fb15de02cc57c803d01da020c03a810906e23874046836f15ea08941b441098d6e271451d802f01da028c064801515da081c0598af907ea2bec02a86790d2e07741fd8afd1c7a1b3c1fe8b010b5e08fc173808b01f62bbc041810915ea0b8c6e5826905460ac40e58ae9002204aa084c0ed002a2bb410380a3138a28ec01780b315f20fd457d81dd07f62bf471e86cf07fa2c042d78789022d03ee06480b315f203b400a8aed040e271451d81dd014600bc0298a951c8e32dc283873b0cc6011c57b831f00ea37c47468afb160215442d7858a80eb271451d80ed002a2bb41bc8074808f00941c0804681930f9457e80ed002a2bb410380a3138a28ec0ee8f3f00da2bd40598af9007a0f9c6b68b0081670d54076801515da081c4e28a3b03ba028c041871b01920dfc1f18b010c8a141c57f80b315de0894046803915ce04243ca80fa821305e40f28af48167005457689c5147603b40ee820707c6028c1bf864515fe141c38d8b0106aa03240598af5045604240f28d7f15cd07960b9817b15d22bf46a585b70b6a122431a4109802a2bb402983e3138a28ec1bf80ed040e077405180fb805e33c2059c01515da014c1f189c514760dfc076820703ba028c0178cf102f209d200ac0ed138a28ec084820304522c041f385af01f62be400a80b30a0e1632059c9c5147604241108aef044e2bd40ec80b3022f2bac08d8af281f703ec084822115de08a4580808b01da028c4e28a3b15fe3aec2908af71be20b3457d40fb8212080c1108aef00a600ec0068aff15e603ec57c81170436147c0f240fb8a420a0c07d8afc822f2bdc4e28a3b15e604241148b0104422bbc1138af506f20f9c045802f062a09f40ec80b304f62bac57381170e0e0d74222844914862bf213ec9c5147600bc2838761021e1c1c08b8ae6843700ec0068af303b2085613e81e584c21832084caff01da271451d8e8b15f20f8c0eb85070a362c0410585af002a1632076c9c514762bc457f81e502122bb429080ec82132bc40f2803d01060c0c08483e71602087c046410995e2086c10a8aef041a0c6c4e28a3b005e04240298cb70d6e171c1818af303ca00f4041808d043a2bd4136810f15cd04261818af315e2079401e8083021208740464303842a2bbc0dd820d138a28ec579831b15e2079401783df07f60fd41fe8afd15f62c04181810f02f62b9a181c0530cfe1b2c6bc421583e62bc20f2c27715f2086c10a81e515da0c0c13acf3f15cd07960f280831a2d085610a8afb15f20794041852f0436271451d8d070e0a32f457f81bb06ae35e4580421595f20f8c4e28a3b06fe0c6c0f2821b15fe00bc00680831a2e2bb413a8215060a2bbc127835715e608745808af502123d3438386b706c21e04222826904da3d0a182c0830fe6347210ac1e50106345c5768af904360854580821f011a00e4573830314ba2bba181c3e3138a28ec18d802f15e60bdc57a810904da3d3435b85c6842b0f8c4e28a3b06fe0c6c10d802f042a2bcc18182f715d62bd40b781f315de3bdc7a687071ef509d657c8aff0b722c042dd85bd0c6a271451d81f315de34042438afc83cb2be410d8aff138a28ec04583df04ea07941ab824f160216ac1828aed1c9614fc1b18afb07ee2bf4680827686c7271451d837f0636341c38387211d9a105c57b83b5087e0d4a182c3df138a))) (q (q (ReplayFast.packedGroup 6 0xb0c743865b18f514c61dc875e8023304460583ef18162edc5bd80111585149639984b71a7504765968147176d02ce08e804d016601f40eb85250c0a00dc12a8d85040d149608e804d0a6201f40eb85250166181401b8aea8a6300dc08e804d00fa075c05985310a2a181457543d78176112457b400f9e56003c1eb4af9809e01545874ae98abe2ba257bcf7501e101a626c806895eb2ed4595814117310476089811c93c717b42f789e28f5317d43d44af387c20ee420a8cd500b92bbe2128442823b047473c81d8823b2bbc1c58113023a099c73c8af196e63c4a577c04b1b152bb62fa8e2895d709545734ae999a20802573c5e915c310bc5704ae3835e12e40b04ae1885a007a243c4870922058256dc32d1bed14c6302853109ee081a56ac29d0611024e09f80b70126009c6474ad187ce16bc20d4ac58e96140a106c3cf00cd079e30f894a837706ec10681e695372a6c0b9816d02f22e2a54dca9b02d605d45b54a9b96c62d7a364c1ed0d91213e1fc8e9080d30f84050806919ed0abe0c482af1e41211e4278846952b34d418881b500dd02ce059804c95170b745aa8b82950b3c8404084b10f02334a541c3450d752a060298205196d298638a8d1f1d69297653084a51ba5295e1b1853a8a2f145c1774a4d8bda15bc18d47e18bda1f822aac56f0aa91b7e16186df1419292e055804c8f072d3c3c14a498ae215bc4e44a4583d6158a51dc0ff019d227e30788d4909f227c4274a2d894a2b42515ca25117208dc4c04a0d85860aa24e2c871131712944ef489f858620f23fec89f0ade22823f9c9d90ad6276a109ca210ad62852107c213041e2f123eec0c71ed51ed676e849a8f5317dc479479588da11ec1b78c4b07f61b9a06fc0df003d03e607c8b268cf705ac33d47878ae6160a3c1c4a115c51e061d28f088ed317cc79a475d87ce349a38dc57515891c5e2528db28e2b0fa475e470f876e3d8a386c3e31ee51c2e1fd8f60869312ec1a4470981223b7a376c0211de11bae3018ec88dd304fc75946e7895e3712369c5751de91b3e01b801e8d9b15ac58646cb8bd62d32285c5f50a151af61ef8ad48d7712c46aa46b989622dc235bc57b15051a7618f832908851a4e5ab8d7c8d23029c033467f814e06f233dc0931e1d19de2368dec8c8b05cc77345c98bbe1ed22e3c17d1cb9154627685508b73128c19f8ef28b6b2a14308450f8afa361a1adc5fd06b613b40e2850e8b4f1db465f82a88b4b17ec74345518aa231722c7cd2900ed16362f78dcc8b13389c3054583894e2b822acc4ed0ff9155615f864a8aa32a6c27f41098c7e042229cca1d144a160c511452f8bda17bc4c541f189ea07c2296c5650abe08942d3451f851a195c14742279dae36dc15c822703120b8a28bcc7304e1142630f82510ed513ce04185e31da113a60c784d489cf350c6ad446584aa17a221fc63f1be90e7e20e85f51ca90e762598dea871b0f8c3b4437d82da06721bbc63b1c010da601e8ce886c736141b740e181c22f8a1abc27718c217946b1431b8c3e3b02182c29d1b310c0e161895685f70fac1cd42f78c96174427f41b78c7a0a740db8eaa859b19f46b982b2854b37dc00f42838ae615b4508427d9b0a0dca13dc63d1be909de2bb8a8084eb00a404981411c46049a123c61f057a396a11fc57b0c7a30ba11cc60b046e3372114c5911d41088631f857d0492172210dc5951ad1071e19f81c68433174461a421584aa0a546ed4207803e037473c41e584aa0a5463e41d197fe2f941528b9a839f2e4c2d941cd87ee38c20e5c62f061504ae2ef85e70519045e65a85608213092418540fb84b603b207bc54b1b7903d629f85c081e7107419f84a7086903b66ea8c01056a2db2066c57903da1592064c27905f60b8a041c3a91aed01d62bf8c5a80e70f940be874280df08ac71a406d813e0862023c0a11b0101062bf84b107b9005618e85a707f21592008c0991ce100361d1800b8aee3682003ce3909662cfa002c005000e2bb4103820d04ee2bc2003c005138a28ec6578af504122bc40668ccc800b3cfc00a808f138a28ec002800b001a01041f283e7000e2bf45808aed00da2bcc7808af4801b003457889c5147607740088aec8083271400680b1002900460038004801b00141f18af9002a01fc1f38b0115fe14642dc8c3a801700141f18af900e63cfc5738015011e01fc4e28a3b04d20f9c1f08b0115f60c9c57f85191e7a0ddc57b844501ea2ce2003c01500fa075c1f38b0107c614b457c4005801600146578aec800b004400a808f000a2bc400682e7000e199c36a8238800f004400a808f138a28ec020806f0006001a006c00515e200440058f3f15ce005403e89c51476020c023800702e605ec5748afd00de197c650800d15f21c6c5808a2904d20b8464180f6801b005479f8ae702f62bf40b98ae90022002c03c89c51476003403a80c915ee1a742d7838d0f51032618f801e80eb3cfc573817b15fa271451d8381100a2bda037c0151e7e2b9c0b68aeb02f62bf404789c514762ce40248af70eba201457c4007800a2bc40088f3f15ce0054047807f138a28ec0178743196e329456d865f0d6e001c2228049039a0de41ad850706ea2be2023cf3f15ce005404789c51476014c028806f15de2ba427986ba800b00440058f3f15ce005404789c51476) (ReplayFast.packedGroup 6 0x18944d343f981d20fe22c6c9a70b1a2692312c6230c4a394a2c6c6230c4a394c4ce43d789620ea40418ee309310ef600b8ae11d8a007a1ddc2570266376215bc321069d077631085d11cfa31ea0e7c5e90383005c6a1413b846e073a042c57718c9020600b8ae11ba900f600b8ce4807718f42df4017856e005a01cc41d0b19005e00b87b8806f18c418840198c8232ea00bc7e308fe202c00b829d08f600647618e991b8e03444138e970fee205c3e08a26803311cc00b829d08f611fc40588270032366406888010f86183c3b9862f0fed00663e68017053a0eec2398827038211ec00c849f100212c43d787f70fda19641de8246803710742844019802e00dc00d830708e611fc040808509aa1a7400c81111b32099c09d85e7092d006e00b829d006e1a7400c8635003604446cc82670bce1ed201bc017053a1e94239869d0f4e020423f808509aa202c3d581dd151e020423f8085002e135431f880b06f200e400c81fb05fe07cc6db813b153600dc2a18507007a00ec26c8b68807b020400c813b15ea1eba01dc03900760a2401e87c31db209b45ca83ef07ad00de01e8039006e00423d3c0170f4e18d23d5c03b174a026401e8039006e3c9a3d3c1fd06211e963d2847308fe202c00b8085010200dc26a829d150e136456047a588e611fc34e808501020064088811b1b32099c09d85e709aa125a00dc085003615e42bf83b28f0b0344761469d802e0a741dd45fb8af215822e0c2bd1ca5138e24f831a8777005c01c8037035a138a164c4af1bc5054e1f1835c805b15e431a401782a60a543f1847b0fee1f0c00b802d1026054c2fb860b0ee6038c3c387ed00f3046c70440178f8600b400b87af0fb20afc2fb8aa1032e11fc4054017802e1ee43ec8237104500b62e08826802f170441387c300f217dc2d587d90f5e0afc3ec8017005a11fc307880b0ee61df40cb8e850d421be417782f51b6a0b2416383e510f901e63ec8079057e1eba03cc5ef0f8601e424188270f5e183c3b98f0b007a00ec40e88170b222b1a03cc4a70bde1f0c0a982a108fe11cc08a811b101601e43dc85fb038a1a743ec8017007a00ec01c8a771d0a2a845b38ba705920b1c1f780a30892003a03cc80b00f20ed4033803d007600e43ff87d70f5a1edc0e28b6714662e9c5888b4308921e140a28bab07762e1c2488ba88d3b1f640cb87d70f5616e62b985b88cb319642548c5c8b830a840a94597857628320a9c1530fb21a742e0880b0f661efc3f885f5166a1dec3a087a70f4a065c2cb8e368f4f00e401b84e30fe22cd43be86f9032604444e68d990f7a1e9c3e447bf88e61f8a3d9c47b0fc51a760a987e3056e11ec3fa4153856e054c413462f8e52289a0a9c1531016170623f87e282a71f643f18039006e12840a98193032e11cc08f85c101a20e7a0a9c15309ae1f8c23989cd1d3217c47428597807a31145d9803916d2112434e415389ae1f643f181530c5e11cc0e087bf0b2e182c3be86f90d3a038c6cc87cb0f4f0aec16182ee8d3b1f6401e803b007200dc62287a716d22ecc5d28a87057e1ecc550462f82a61f643f18193032e11cc2e0c039006e1e9c271c0e3023d054e2508039006e2cd420e87730e5210dc0688eaf083a128459a87730e5210dc62e802b01a2111426b808100f200e401b859709c630343308c89023e06e409e8a3f01a602d405b8b0302a62d822cbc1c11d0914e60b8819c89c700f401c803714da112455e43f989c63a8a1d6c25717c10ade24187e2848b3b645be42258ad62eea0e5c1ed1bb20adc2f2825b03220a446df41c18bea17dc3df409398761582037c0e718ce096400f806f095e1a72037cc670bce096414e847b0382178423e85e518d201bc11281f303f609140498ebf05fa0742049c0e7044a07ec122829d18ce179c2f085e508fa11ec03781cb0b82096400f834903fa31a40f985610f36310463b853703b211b423c81c105ce047c7b581011b360c340b4863115de0ccc1d6853916ba2cec5d1809317850eb62f58be90ee61d1c28289bb063620aa122c0e7097a2b92112c29d18ce179c07381cb04b231a411281b5035a0eb469a8244875b179c00f834900ce17941fc85790abe15841d68e7687f3179c6598e5f048b2bbc6c987b4844b039c14e846d08f6319c12c85e518ee31a41888ad50c5e18c43ee8aef023e364c73f855f196608020e5c0e7053a31dc63385e70bc2179423e847b00de14dc0ec81cb044a01ec03f81b5048a3572112c1cb01ce0a7463b8c670bce17842f2847d08f601bc2368c69009a08943ee811f03520b92112c53703b217840848d5d07fe0fe437341cb98ce179c0738259003e0d2414e807d048208ac1128309039608040d680668a6f17942f08af10a6d01be2a58547146204240da806f04fd0d1e04582e4838311e463385e701ce0704257844284d709ac53841c195d60a7463480e718ce11f412c85e70b2e0d1c1a481c1122e102449441c1853a31a40738c7718ce179c12c859706420d241a383330f8e22f4487890d0bee3bfc58b81c1122a244c36989108f8f2bac14e8c6901ce31dc63385e704b2165c190834906661f1c2fb892708122482493c60b0ee61d1c6e88eff162e140c2b98927124a13b436989228f8f102445f4597803e005c00f847b0f8d01be2cb806e95d70a74634893e8cb7)) (q (ReplayFast.packedGroup 6 0x24562ee851e8d731ae426a4863894e218a489c5731d39244625589aa921f040c144490d84aa335a46bc07b172d0b6614189c885af0b5c16c808c917b0c7c59e487d89aa062c24d487789621fd424a45358a6a14cc1fd8e4490ab00f40b3485383220232415c4f51b45209e0688e78854b1fd415248239e0e12a443b478f857e3bb2214c4290fb11cfe1d880cc8d971b2c0378991134a1e3c3b98747054e23642fb899d0d961cfc14e8d990e9a3bfc56984f7067e268406683a713111cfe4d2899d1c56267a365c73f11b206e44ce89a510b2255c2b782bf03ba129425486cb13311fee12b8dd9025e1cba39fc303054d14be19f850487f310843fd825707f2134c07643038266095c1d6808103222e0a153c143134d091e2568dae828723640a18303054e24640378859133a17dc31f89910952091c2b3857318ca262227ec4fd0a110c0e15383030a5e236441f84790e7d201e0908ed08a5f0a9c41f830311b214bc39fc85912ae29e44cc452f91b220fc2f581b9123226744c888590952188c2388992854f0a9c03782a7028623642fb899d132218fc249855113110aa61d8855e854f0c0c46c82a71232255c15d84bd0c1e2a9c3b981930dc231ac15442a791b20c0c0a185f7037224644ce899112ae0aec15389990c1e2a9c25087730326396c3708573055226240908065097e058a153c4b90c7a0aec0dc8df5134215ac0ee84a71ade26220a1c9a7054e01bc18188d90bee1cfc48c852f054e182c3b988070dc20aa44d2885912ae29340a18a76900f11e4403473f854e01bc46c82a70a5e246407483030e7d1f9e3218c368e7f17dc25e860b0ee61b84154812102c2064c55389568a5f0a9c48c82bb00de255a219c6411cc90a9e4d382a70e7e06e44ce88d9134a264442c85f70ade39ea153c9190e7e14bc153899d134a15bc0dc88d9132217dc249860b1cb626243b984a113321904042843313410a9e48c873f0606267446c899112ae17dc128860f09261dcc3be89890dc21be415382ed03c608b473a473f90461cfc48b82bb12aa266c4c78827035a038c704854b06a61f9c602482785760a744aa473f8c5618a44ce88d9134a26442c685f71312182c3b987471bd21cfc1998c611341208e48c82bd10b11e3e30585f711b116762cd859d01190c0e3c788c90f1e0c0c483478f92320b0c46c47539b0a1e3a3a2c2951045154e3a287530aa5208e0738c76900f20fc487895110aa265446b82c3032e201a067c0cf003d207640e84ab094a261240ec8530946214240dc2670bce0d243e34817902e0ee41db8b24902f300c1df8b28902708145e2480b81d23662403c99b12a229dc46b48018bc6179c52b4017802e201a3ffc01714e91fde00b8ae68feb005c57047f1802e2a52037c01700dd037e00b80de81f3005c07c47ed802e2a2a273c01709cd081e00b8206839b005c0e647e3802e2f8a3ecc01717cd038600b80e08faf005c69f42a5802e0a9210dc0170435183600b860c8fa7005c6a447cd802e2d623e5c01716c91f2600b8e488f8f005c76540db802e036a0d1c01703451f0e00b8d928f83005c60e47bf802e334a3dec01716a91ee600b8e768f6f005c71947b3802e38723d7c0171a351e9e00b8daa8363005c0d847a5802e35b23a6c0171879023600b808c803f005c00f4425802e109239fca9f145d1cbe0e08dbe8c4b363424c46238bea107472d860b0ee61ca428484fd18b910ce2778b17086614222c6c62b067e124c2e685cf160a1f4a2aec0e31c1115462bd8c648a2f129c19f85b90b9a173c67d44938f0e298a1d7c1c50a2d0d5e7348b8483bb17dc72d41b9802e06e430e89a107623c6c0ee8139003d06e678d81dd026618744d081b90dce0d5c2608859095e15d46e489570c46172c6ff8def1332269c0cb873e83bb3c6c3d1861d134206e425786c31e360d5c2ba8dc903ba0ae42f2825b145215820eec6c3032212bc210849b075e15d46e481ef055a15740ee8da305c5077613d8d88837318744d0835703720ea4369899f096226742ba8c61066637bc0ee89a68917005c768813907520ac427341b99322267430e89a106ae188c310898906a60cfc2c6848b0372109c4c9862509261b4c2a8899e891718744d08f1b0c4a122c317c1ed16620332312c7a31e3506e64c88989067e18744d08f1b17123c6c1ab861d134215d46e489571baa125c42c81370c4a26640cb8a350372029c05786c88c4b18744d0827b06ad16361ab861d13423c6c2c685e71bb2178c24982b11ab516364c8899d1312174431284ad0b1a071c3a6872f01e611d44c946258c3a26841ab857504f637bc2c6c991133a262419f83570c3a268478d89a703ba12144cf84f5137e180c55a43578c4a10841ab861d13423c6c2c68b891bad189678d861d1342189431787a506ae2e223d2c61d134212c478d8abf0779189625689a50c3a26844ce87a50aee18e431247a5933a26443d289890b9617444d38c33038d0d5e30e89a11e361e9c1ab84210b1a1eb63d582b11da116362c6862e86af1e9c0c8858d0c3a268478d862f09620ea43d582b1093634e42ef83ff06ad1eae2bb83a90106158c27a8d4a8f4f163478d861d134218bc1ebcdd71036178c1eb462f933218bc4d2458d8b1a1e9630e89a1095a15e431c46cb88f2264234ec6f90d9518be20689888c4b) (ReplayFast.packedGroup 6 0x27f44ed8573067e1ce206dc01b01b615cc50840db894603cc00d85f7099611b42fb860b0ee61d1c4f0882308da095c70280db0852279a079c01b13a217dc30587730e52126400d84dd13ea03cc4fe44dd8bee132e2dc8a10893317dc305877b0e82006c26589db135e126425180e309ba208e4998ae51c751ce628289fc899712f4072801b13a20a0c6f183330bee182c3b987470a0a28421fcc49312d10f7600d897c846b39fc54c401b803611c400d83dd15f2208c2fb860b0efa1be43bd87410ee61a8422283f90c5215ac44089ff1b6a065c71b82ef05ea05f44598811058e08d41f280770e72132a1fcc8410bee182c3b9861d0f1e0fe4573887a908311b4420856b13c92106236861d10820afc4c581dc908311b443848238bee182c3b986e1097e01943f989ab01c62c0c0b2481b89522aca400cd9714d91fce54f8b168a1306ac59f43dd87ba11c400d43dd87ba006c30e85f70a1211b442d8e5b0ad62bf2284c3dd07f32be415f8bdd11010f7600d846d07f20f742fb8a7f13910f7630e85f70ada0f740ee84a314fe27621fccaf90bee29fc1fc44d384ae134a1fcc2bb0606250a1eec61d0ada129c0ee42f1835e157200dc2f107f217dc00d83dd095229fc44043dd8bee29fc4f2401b85e2006c284823f07ba15ac2b48a1487bb17dc30587730c3a0f72284c2f1003617dc30587730c3a0f143cd83dd9cb6089455a42f1803606bc0718e0915f217dc30587730dc2006c0d780e309720584090859707f20bc41ee8a7f12210f7657c85f70c161dcc370801b035e038c25c81610242165c17887f307f218741ee85091cb51fce2b5856d12411426400849315c10f762fb861d163e2b1c72d42f1982a006e1fc8af9003624ec17885090bee0f72284c5f70c161dcc30e8bdd1082396c3f98509126e21cc40d89f28a1310744a185f70bd614223f9c92f0fe6206c43542f18bee0bc41eeca7f10450bc612b85f714fe27944fb85f70c161dcc3948c5d066627fc2bf85f70c161df444082f1096207dc1ee49b783ee0f5249dc01b07f22be407185f71c1229fc0c98c93135615fc497893b15fe24da4d5c065097e153e6ee8af08a131cc42a785088037006c1fc8af91356216c30e89b715fa07724dbc2bf110126ae1fc801b10b617dc57c861d0ad6396c15f8abc80370fe42fb8af90c161dcc370861d0bd6038c58680ed17ba26ac2cb8c930e6204840c98161093e077457a856d0a9e006c4db49ab8c3a26ac57b8920961b03b457c82bb0bee29fc4a140ed84ae1fd407643f988f20fe2582c2c31995206e0cb8c9287f32be41fc8bdd0bee182c073834909761dcc3708b011bc61efc40d843d021e033c581c1210b2e250a580c0e7069212ec63482571bc6043c21e80cf121304e400f43f987f22be448485f70c3a2f744dd8e5b15fb15b44e44909857e2bf4440407981ce0d243df807919910fe657c85f70c161dcc37083f90b2e324c090819312110fe625e80e70bee378c1998b1707f2250a57fc41d15392bee251891a9097039c4258aff15f5212e1648333162e212a57dc61d15f6396a57fcab515fb18a45df4afb8ad625e254ec06515392be65ee89788fc31f8447e4af78ada07721e2c4ad078922d6457856f1169126624c89e095eb187458f892f05760772578ca3d0f8601d2568cad10b2d10a600e8428905f0afc15d882e95a304fc64946cb8c121b2a0a1c6090285196e0518ad08be717cc32d40598122016210cc5cb0431067e050819e871b02641c64aef8966377a3c0c4b10f012bae00e8c2493c7014457c47dd8bd6278a211c2ad19650a0614087dc8693108c1a44a9d89422a7217bc5ed05ed0bc625282f095cf128472d462187fe3c42092c17502490866310821891e3027c7a7404782e2011a0cfc171033d22ee46e84a311e120c645d82bd10612b9649982bb12d12b8615d892a958f0aec49a480192f20aec4a145df8bbe2002560c2bf0576210a55ec867092621c255ac881057e25e247cc6030bca2ad43df48ed91f212844764ab586da14ea3ecc4270fb12a9e4ed84a510dd2a8650184a113d525c64f284a113fd212e42584a512e12a6e47484a111e92a5647084a311e92a3e3d48e5a89bb3a8c0c984dd09820202484c0e5097a0582420ca8f10820afc4844a8f85760af44254a75896215fc1ee83d300c60e843e087cc90c729d478c886295172a2c43784a710c92a2e25484ab135d0a4647a84a5107506260c4829085c736dc79282e2893315cc4d74137826e2a2c24c85e705692a2e09b849a950f15f44934a798e9a3662488c92f094e24822e3c5c7122221aa53acf1910d929c6157818914db37e413348f791ca129c47748e79392129c4f248df94da237c25388e691d723dc25088ea94db128c25088da94c725d4250896a94af00f43df8266946728cc25284ab11bd21864308871094e219a430c4a9095626d22e3c4a9094e21822a8c63f0aa10fce1f985c6946b0b4c6db4a339066128c41c48239e0e208c4ec4a29814e0802506c0bf170526ae49d84a31241174e2e98434933712a4250887a932b0a743e347b5895a1ed209ac7f5026a36a24c7c73112f125563f18532822b044408a830c92a302f470c492980c60f620b3c1a302cd045e72781168b33187c49a41d38c0a16640e98532924f019c10049158bca245248bc06f0909))))) (q (q (q (ReplayFast.packedGroup 6 0x166c3e444d3853e18ec1884433853a10cc188863b09b910ce2a581f301b618ec30982f70a8a098c27a83478bd213d42bc874d065a1592186cd9905c907760fb82b881b7036c0ee829d0c7e0d1a0eec0db03ba10cc14e863f04ce17842258f0505ef0a7417b830c8867044406d82f3853a28c20eec1dd053a134c06d85bb03ba12142568dc883bb036c29e81dc84db2ff45bc826d17a9077614e80db0c7e0924518857d021206d408887c718da179c2f284231e1a2a1c1798201079629cc717833081b7036c14e81dd188210ca0eec0db090a045614e83ce81b707741a980db1a7a121206dc11501b507760ee81151342147614e827283bb3b8408a81dc899714741b14115822a132c14e86090a5f310426944dd853a134e219848485070a0c60944cd8c0a1fda265c115053a1824242843303f60a7430484850c823b846188353158630145968273077e33821fcc07d00f602b41728ad487bb36146278362879f18ec1a3ca4b1cad0bde1338281023d0bce1a98c43079e397a002c02300420012141c793134909fe04c81a084e72b0c1c08c04844b2b0c1bf8c0a822b045424089a7090227c444484a9044a1b3450b4225883a27ea08ac115134e28242078a24829b10244e941158c760a7408a8ec304aa180436e8111020e0c441478e4b0a2a180412a87f6822b053414e863b044a2a3408a8377061631bc13388010bce17946668273043e2a5c7a5849c84e72ac4625870b093908962ff822518de095c06e87e30bd210b43a6422585223ba4112829d14e217fc31d827301ba044418887e304fe312c1b78329093909fe666853a84e70a447748225053a29c42ff82670bce179413f8c4b0939053631d829d029a31bc12b81110226041c08a83110ece331c2a2831d0f3e312c2488010829b0a0c31d829d04e6178430982670222044c083811505220532139c63b053a09ca164ceb71d4e2992148c08b0da10a0e31d829d044a045413385e104e7151430d422583220d1c6c441dd83ba120c51141dd9446036e23e8a2101b626820a6c3750021036e24080db08ea103c4fa89db13fa15bc19e8b9d14f503b670b87e30fa503ae4ae833f12cd006e075801b120103ae075847101d903ce47784a9107903b600d88fd01da13bc31381dc81db006c0768ab311f903b600d80eb01da03cc0a682f104e50536112814d11dd0896112827391aa08ee15f883c844b235415d84cd118d03ce00d80f311fa18742b58a8e81e703cc075801b044a234c15f82f11075089631484ef03bb1ea461a40f38c3a006c0798a9301d6006c0ee88d3057e0aec41d8c151189077600d87a909de03cc61a414d8fc223f419f88e481db11e4075c01b01d603b424f8611029a1dcc07380790e8e0a4451783331bc505363138bbf153503b6076801b0c3a2a4c2b588fc81db03ac00d80ed0c221dcc3a3814d15a623d20a6c6110ee61d1c0a681dd11aa0afc112883a83bb15fc0718a9d0b9e1fcc46982bb1bc223120a6cad311d103b6075846d0c5201e407640eb803603ac46f8a3308da039445d85f505920ccc58b8a94824720bc41840eb8c3a006c0798a9301d6006c091814d057e20e4419883b0a2e20d20a6c8d11196234c28b88cc824703ac00d80f308da03b600d80ed057e20dc576883a81db233c42540eb81d6006c079861d152503ae00d80eb0576048c0a684d301da053646088c3118a145c45f412381c612f46f1833308da006c3d48b1711f903ae46580eb11a503ce2b5856d11c103ae4688517119a11b4467847b162e0cec46440db954e128425488788067182c3b987750e8e0bda00dc0f30066006c06d83dd08f222144f58a1109520afc11f85f70c161dcc510856f168100ce07980db00360f740198ac101d607740a685f70c161df437c87710dae1dcc39486e10476276c49e82510586165c6158e6304e60bbc6038123037604fc3638e0305e508ee0cb8d2f14ed077656085f70c161dc436b87730dc217ac43f886f10f2210c250861f04a20b0c2cb8c2b1cc6188c1398c07017606ec37780f081d717dc30587710dae1dcc37080e7110a07741a4893d0f7e0944161859704e604840758425019d07760cb8c93128d00ce1ee801b01e6036c0ee88850066053625484a513b500ce50182bf0bee182c3be86f90ee61a840cb8db505ea29dc16082c70f4604840a68717004e00cc2d58237115e22d45a04033876a025402e86730daa19ac30587790d8208ec4f58e8500e600cc01781e083bb2c04079c0f300362742079c28300362744079801b01b617dc305877307f2132c15f8a8b03ba17443a38a11038e27aa265c74710ca21fc43784998ae614ba1fcc49908f20fe414189d087f30afc2fb860b0ee60fe44de89c3094a2d021fcc2bf01ce17dc30587730e8e12ac0ee82c908f60ccc1fc8738893317dc30587730e8e219443f85730a0a0cec23d885687f310240dc40f381e6006c4af89770bee11e41fc40f38036257c07989768853390c3b940f3803617dc4b985b912d215cc30587730e8e141419d847b12a5036e00d85f707ba182c3b986e101c6036c25f806502ca04842cb8de1128d036e00d89d107ba17dc30587730dc2036c00d80e315c604842cb80f30ae604cc4a040f38bee182c06d801b08f227ac3b987470a5e284206dc01b13a203cc236801b0bee182c3b9874701b6) (q (ReplayFast.packedGroup 6 0x1d1c282833b08f619523b1c97b057e220a32ac2a704521d8a2dcc57304772c8c32a423981ee02e42b9885b0caa08e42e6823a847315cc30587730e8e141419f87c8817303dc05c806f0ae608ec2e6860b0ee61d1c282833f13de10344ef40b981ee08e405c85898d8a006205cc57315ba2d6c05c8a18847715cc52a4239803210fc07a84af0ae62b740dbca010a2e27a207ac59101e903de0db801b078a08ec2bc82190c12258c4728867114a275439c85f7057e08dc72d823915ba30d42c48861037e272c275858108ee03dc6d041b7836e08ec47285f7186a13bc2dc89d0836f06dc39c423b8f6a0f142b9823b08ee1b2c19d85050e961de4305840b181108ee2b988610caa1f2419f85050e961de4305889f0bee08ea3e4c871057e25aa091c01b0bee2d6c11481228f7321b415e89308f6b11fc00c46c58a7e088205cc4ef017110e619f84388b9715cc2cf40338bd600cc2e685cb19dd07260e486c48b3f0cfc2cf436b84ae2a121a4c53f06d5045627c8114819f0d2406747ad857e29721f9c21707e51e7e0508c3e8917122c3d683d684eb05ac13a47679406145c4f547398ae615bc4ea429985320b3c084470b910e0c6c4a446ef8bee23ba375c57903da36fc792859d00291b7e19f833b13211b761058bf68ba7025c579459f8bd6167c3b9860b0b9621a22cfc7290ba50b46168859e8da3065c4a645d38ba61d6a366c59d05511b1e479896f10ea2b4449c46bb926a25ac4f488a90be623ba350c63d1e2d1a6e18d885c807715d42c8853f00751a4e0bd86928ce737c474685628c770afc51645538aa62b4a311c0e3035a0a7418881fb1d25174615d86de8ae32b3c4e7452f8a5e15c445845bf8bee094472c45718ae21ff22ddc57d048617122d8c29d0fe115860f187308a9315cc4d8452f8ae61ff226ec4dd109a0af4485452d943e15ac534451d93ba269a279c5ed19dd139e17f801e8887178c27c834f0885137615f82bb1089134e10d856085ff1fd417f44ad803e0ec427342a983820aa400f443389da14321fcc3ff0a590f564cd89c486d3165c1b48c2a837705ac05d81270d3606ea1b6c4a712590dae2c884f515750da60f1812109e50d9671785be863b10b41d8849a8617022c55442f3861612845c08aa084d709ac1798a12861b24fc4ba82c311f50c2e4f78a7d13d50bfe1d8833085ef0c9c1b2852c85e715bc2b989d283cb00740f2429b9852134a135c5710ade271a12cc781003d088e0f9843283cb0ec43da41a5921e0c2208ac3a71aed01061fb8562806f0b4c3d14019853a00dc00c8041012702cc0f24041806e292c02683f90226366201bc041139a00da020c037053a010431f8a67049228c4084815b02ba397c0d282230619010600c8475006e2e4401b829d003206b403780e3023e38242a5845f053500de01b8471003100de00c8475006e006407e82551796081a01bc1150aa2024c0378115053a010412c80371b32099c3c087be806f37c4671829d1a76044401b4259822a024c14e801904d63664133825908be115c08f8ebf1c7d09ae00c809306da1d32020c093022a0a7400c804104ce33340fd85e506d20f546f8851d1559010608a806f012601046f881fb19c60f52020c06f022a006430181fb04c6358c0204093822a154417b80930a920a74179409380de0bdc2a4811501260d4413584ac812715240ec829d05fe3234112809285ff07ec2bf80dd0d761f0c20142f7822a154400c829d05ee0c2c13342f78a9614da08ac11500320bdc07e4283863a0a0a17bc019022a09547618bcb0e99045600c847502290a6e1a9829a822b045417f806f05ee14bc26e829d04ce00643df845f06d6047c0d487c88a5f0bdc17f806f04c6137406e80191d1e11746c244dd86a6137228ec3fd043e0a7400c845f023e02bc0d4808c85ef0064037811505fe0a742a58ccd0dd60bdc53c82a685ef0d4c28e4115853a0bdc17f806f1b32152c1a9811485ef0bfc297829d0a92076464682f7012514be00c830b81ba098c3ec42ff849218fc14e831105fe044476142ff853a0bfc31f8311061606d40c182e504462a1a17fc63f05fe0c4226fc5131e6d13762a3826b0d96134a1e7c01d06a10bde17b8409081e228217bc8ab08162272049c6cb112d006617b829d079e0a7417b8093122e310400c42f78126137431d82f689bb024c48b864105ed134e4d18987081a265a17bc1ad01c60bda049c06f012512b636589a6853f0a7c54c43778cae392c18542f39b320894153411584e60a9a049c093022a0a7429740db937e151a049c0db01260ddc78282f286ef0bcc0da81a9022215d463685e5043615840f985b0853f0dfc5e84093853e024c14e82ff82223662008c4df00210a7e14f809301b607b46db84dd090a0bfc256802c853f024c06d829d1b3203740e0829f1cde0ddc16881ed0af2005600a8560868f095c266429f8126095c06d854b0a8a0a7c27a85ff1b3207b41a3443389a630ec00a84f9189d024e219809301b612142dcc579048d134e0e08560853709ac153409381b60a7c7368e6f053617842ee826702220ddc269829103e615e40494433886616e4782432d865a14422dcc4330b72036c2a284f50c760a7c18581b502223b0c63682910f7215e44938565074e1efa2dcc0db03e6152c0d4811118da17942bc85610a8a) (ReplayFast.packedGroup 6 0xdb60a08491171d0bce3848a9885e30d3c41083b505bf0cdc5a4421f95320a7c1c08d83179d06fe1f1809d082a1c8438386631ef506ee161865d06d103de31b8e66807b0e9401e407580ea0f5417b8c9e80eb03dc0df82f100ea26cc1ea813d0c56006c46f854d0bee182c3b987710dc21b5c0e5836d058616fc61585971cc606ec53b41cb826607b40e541bf87aa019463a8af081ef27341ea40e1826210bc76840758ed225c403a80e1094222b2070c8a900eb01d407084a113dd0386503807581c20f5464f861706063c54313862b14c608dc3b280f70f560c3466586f10de61bd43a386db05be13fc2d984eb0b9a175c17982710bfe01d40df83a5043e14ca3d5c3d50c4e18ac2508f1f19961bc43a384ff09de2a82070c3d5193e185c47687ab1536038446684a111a11eae44584a1111903861ea8c9f0c2e08dc3b280e111d51d961d480748c2f019463a860104aa0a5c3068a57074a309a070c3d5193e189c27784ff0e8e1d942d982f301c223bc25088fa89ff2a7c27f42f19b9e0bc44ae436d8c2e0db448f461789422bea070c601170a0954070421f8c2e295a07bc7ab043e03da3d5cd031ce91da624f8f0c8ecf1fd43e9475185821f2a0e5c1cb10111cfe25e80e91bc5077612b812f03ba377239ac5ef0c591c2e0f482008dbf04e425646c799a23b0c14981f319660692167c2cf1c163b0c1498e4f03e60692360c0f31b7608ac3fd42e384ae0b8a285c2570a15146e28d8cb48c93198c38443f1828a02dc028803507e2082c32446bb887a0d4235cc0531ae9195639a839c8c8307b470546258032006a2f1c2a11015173e0838d988b83264c3cc899f133a26844d384ed17bd112e29e844a8b730dfc0024335816a0cd2002c005008516de2f485a981961f0a2cfc099009114fe01a805507d232da1dec3bd139a119605c801a877b0ef421084f50c0a11921dec3bd137e16440f985c2877b059c29f80e9097a0ef22cecdd90bca03322c6c5ef15bd15666258bf107a5061e0c385588b1714647174095812a2a022acc3e1076e1e3229dc6890e0611241f78f2903291436043807b049d142e159821d05c5142603d8d968257023469881830255139e6e58cdf0401073e0e784e689a7393c32b82b289a328a449343f983e6005212ec25d07f1074e30282ff0a7e074a251c4f90e7d0dde31f86c506ed122e667828886b711cc00c434b8af20ec41a5835a888717b448940e181c21fda21dc60110be041c19843a789060062198c2550a3d0a6e258862484ef15dc0e783a70661053636f8bae81070a6c502814d1345005e6eb827701063b4446b818b002d10ae50484a313ad109e2ba84d2884b0d1408a83a7136d0fe62158a3a83c315bc25381e087b32b6c36943d7843629ca072c4bd01ca14221dec57d088637d42db855f056e378a1b3c087011216a217fc08b04560dbc29d42f1894e259a0b3c08500ca0bc425f80b9003601d41d183a705fe090c0b342ff80ea0e9c1d18065097e39d40f58167807a059a178c08505e20bfa1a5c3f90abd0bfe05c801b0aee021430487e6817302e431f8623010902e604280b90c82188a05cc06f017218443b987470696021439c8a550a0a13ac19982fe81730d2c30887730e8e2b4c05c435b896630841de42ff8af2006414e8a57039e0bfa1a5c08505ef038c0d68e0883c316342cf41cf86ce0bda0dbc425039d03de54b807481731d9c4e8409b836e272a042c0b901ee026c304801b0752021432184e110ed03de05c801b01360ea43698b5b0c161dcc370872901ee0d2c0f08c61066608e40ed86bb13363174363843a81ef02e400d809b07521b4c11c81db02862d6c30587790ea21dcc37080b90036026c07b83d706d224e44a2835b11250f5e07b814316b6182c3bc8751017225ec05c889506b625ba07bc14316b6182c3b9874711e623fc27680b90036026c1d485770a16160407b855e83c311dc0f041db875212c42bb842709a234dc6eb818b07b2018c046821b148904d6276850a81e707b4171400b8aee12c411c83a90f02002c00f81351252167205cc0190172173c2fb8b5b0f5220f423480f311de18443b98729086e034414e8d990d8a231c2e08c08817329fc037860b0ef21d443b987b50032026c05c88b7110a24044f58aa103b628842b78a4d1bd2251c199823a83b729cc11085810a7e156450c40b981360f5c314862b0172182c3b985ed03b61c2c6f28efe87af182c3b987b501720f5c3708747013615bc481857f04720ea407b89490aca09440f182ab0fea201a05cc63f049229cc05c843e87af086472d899b10e239ac4ef434b896e09ea11dc0190afe08ea11ec29d021108ee5418a7484730ea4066862f0bc6122a0f0c3a90aee1084234834b0dce3b440c586b883b707b46dc87ab07ad03de2758c610666140a05cc5930b61026e05c80f70136006c4e088e510ce258c0cb82bf14ee0b041618db91255026e05c809b0c52076c4728bc113a1076e04d862915ba02e443389cb057a13d449581ed0247095c06682b90762242204dc0f7047602e42b589d10ade15ac00c82e70172229447287390bee03d430589cb0ef2071427686c10ea214340ef81e10ed2082c04d83f10b16076c11e40b98c1203dc05c801b047215e409186431d71048e30480b901ee15cc56e82390b72006c091860b0ee6))) (q (q (ReplayFast.packedGroup 6 0x3ad20bbc7030002011405280a7012a2f3c5d280a917922a645e883e3006a087c2d585af17b22f5c1c780af179a352c28385111a0e10f46f68bd2815f0b0417488f106121f4204ac0a7174a02a45e480a515322f441f18035043e023c03f807d004a02546ce80430a0e197c33486630df61c9405785ab0b5e2f646a585a3179a15340b78f4d0e1e2f142ad8bd2815f029c5d280a917920f8c01a821f011e3b345e98491171e01440b588f100da2a045e68bd90a662f1204ac0a5066602a410f8397191a2262022c00100fe01145eb405f89ae235a022c4570712132c707400180fe00040228bd117ae0e2402f858b06ea177c628405f8712117422a8752808b01ec03e807f17aa13645d287a7163202ac54c8021015e2f2410f804517a6017c1da840d077e02545e78bd90642082c7678d911915017e03d807d00fe13645d287a7163202ac54c8021005e02bc5e483e5043e023c3af866f0cea1c1c33187250ba61bb420b85ab0462329c261870d06c22f3c283838f0a89011626c8ba500f601f403f87a7163202ac54c83e506320ee4298800984de19aa000cbd500022f440048b1900be2e94055804509922f4a022c0ab153201141f2821f011e025420a871f0cda1d7a04ac0af179202ac54c83e5043e0ed41df82f3179e2f1419080350f860ac404a817702f62e3c0628b6e8563198c6c885d28187040c5b7405f809e00d41f2821f011e05c402f8047196e1c74166841515320ed41dc83bf17a62f3c5eb8393056d017e02283e505be2a640568bc9041208145e68bc501861c7c388866d00be2f4c18c83b90735017e04782f307860ac41c3805e85e70ed41df884f06422f3a061c21f011e105420d83b5077216ac5eb80c317a50b7e0b88370808b2f640228bc9015e2e940b880ad06e22a62166c21f0c9101c632f8708808b013c01a821f041616bc32d879f0e422e9433180ab05e500260008bd1006a2f5410f80a9014e2f245d2800917a601540228bd9041616bc3cf404597aa2f4c02a80a7174a05c40548bc9014a2a6401a821f03ee2f1410286530f3e141c2d58f488013029c5d2817101522f2401a83e5043e023c004865f0cd2198c3818725150201c420a865b178a0c4c1da884f17b100260538ba502e202a45e4803507ca087c0478045082a106c32d83b50b562f5c5ec80c3178a2a04004870700e1030e427832d0f4100260538ba5014a2a6410f80091c0d01c610f80a91792196c5ec83e5011e106c2d580a515321d842838f48808b029c5d280a51532087c04787210e0e000c0548bc9014a2a6403f820b040a2f645e2855b00c60ecc18983c30ec2141c166400197aa000416f8bd3064e011458c80a91792082c1028bd9178a018c427404597aa0f9410f80710cde19d43318725008a2f2405682f280e32f5400082df17a60c9c0388a99015a02ac5e48ba5041608145ec8bc5109e0ed419b84b11692030c00f407180e20dc61f2837109bf197c263c737098d0e1e0a08b8e86e3087c38442df87ca087c26f87210e3e198c38087110cda0b7c5e480a9015a0bcc58c42df843e082c1028bd90b9a2c641dc85a1179e01ac2e98a9901560dc416f8ba486e301fc18f8387003e0dc462c85231899174e64586ec8b9b029454c8bd717b2087c0358bcf004a0edc18b870f0aa60d0a26fc21f011e10541dc83b716322f3c0548bc9041613fa000cbd507ca000458c80a50152029c5e4804515322e9410f808f000700bc390871d0cc6011c0018042808b087c047841b0cb616ac5ec8bd70a323d22000cbd507ca087c047807f009e00045b7803102f61d0c340871d0e7a10541df8bcf098a11146b2400197aa0f9410f808f00fe01f40008ba501563d9454c8bc90042137c0228a590cd20efc3928bcf0cb613fe5ec806b17ad137e54c80211792087c0478c8b0e121984334866d0e4a017432d83bf17b201ac5e744c99532008410f85d28003013c5ea83e5043e132422284df008e000427f85d317a513fe0178a990096312a26fc21f011e197c38e8415077e0ee45e78bd318960e1c76f8a9889932f540b8804f07ca023c264821f005e2a64025845f0fbd10161b68bd2843f2f5c27f837900fe137c035858b0a322f3c22f8457043e37c45b78bd5015a02940558bd3102e10140188bc916322e94250866b0df6011c38782050a9a19f45e244df89fe01fc5ec85cd179e360c6b288f909bd17362e68bd507ce023c1c08a99015a02940558bc916322e942d783bf094213645f745cd87ce13fc1bc808f100a3be45e78bd3070201541db8a99023202b4052810d174a2f2458c8b6f0942082c018816d0d6513fe1bc808f053e2f4405680a5015600d41f1837b17922c645d28bcf17ae013c178866d05f22f6410585be85f300d41f180ab174a029458c82f10cd61bec33684ff05f22f542e6871517a517360568bc901562e940528b19009e23c45e6808f0a662f1410285bf8cf205b42d9c10d16dd0be60558ba502e20be2299c55b084612342888e8889ff0ed41dc82b717a50bc625083b917a60c8417844a1866e0f560898b4885f3029458c804f01562e940568bc907c600d404783d517a60c84089810d16922dbc0a380b505e219bc33586710d1a23c4357876f032a2f340cd826905f22f521eac0a516320ee40558ba5022604345a48b6f028e009c19b80b50c99) (ReplayFast.packedGroup 6 0xb9c357819d080e1d0c1018233049e2f2204ac073179e039c242811102262e9454c80950b5602940128099008619a439281050f162f52052c073008a2f3a04ac54b17ad01ce04a83b501ce01cc0888ba5020e2dbc0898a99013212140308bd1053e0f8c1c6844917aa0d44191832506422f4c6d480170e2a062c37d84d50e3a0ffc20b8bd915621e4a04ac0e706a501ce0308bd1088a044c54c8111020e0adc5d2407182222e92030c0e719c5012e5e8831718962f4a022c38102262a62014ca99013a07fc1808bcd14a607dc5e2400f812e3cb402d400782162dba000c001000e003c5c780291632051411640298002003c5c78007014e2e9409f822c801f0004003813d0a11001e0078b19000e2e940558a99043e1dda003c00717aa05c426c808f033a001c5ea817109b20f9426386a8801f001c5ea83e50002087c04780a50152029c54c8bc9174a00bc26c800f00522f3418482e90412067c35480af00e611fc3ea402982e20a0422284c50e7a1ac40ce400f800e2f540538ba509b202a45e480a51532087c047807f16de0df435686a90d62198c29d8725181a01c45e8865b179e360c28c8bd8800f000410f800f00522e9402f8007179e012c54c8c0d004a197c33086950cda01845c78045148e330c0638b18808b011458c8001000e2f3c02580951532303432f86fb0b422f4c19387be80c3001c5e7804b1532303432f86fb02e901160038bcf0052012c54c8c0d0cbe1bec5d2836d0089012e0308029174a000403d80a5163203040038bcf014a2c640308001001e00a45d2805f148e19ac34a804b05020abc5b78ee5171d012e05680610052087c02580ca818f02a45e482e9179a0a0409380bb16dd018609e8007179e031c54c8a3f00c22c62063c13d000e2f3c000800f00522e9402f821f011e02b40528bc916320efc52386710cea1abc392875d17b219546928bcc800f00a40038a99014a0e740148ba5000e2a640528b19018e0e44056800f0002087c047807b00fa032c14082af16de2e3c67682f081972f245d28bcd06122122063c00100f604f4060c1411b2e2e3a02fc16f02da2f341408b6e807f1dfc5c740078002001c02a805117a616a45c74007800200fc0148ba5100a2f4409480a9179200bc0608b6f02da0f8c04780c70cc62a045e2800f0bce01ec02f8bcd00da2f6421182ad0c42032c7408006818f000410f808f0086008c116405f807e00a45d2880517a204a40548bc907c603045b7816d005e003c17488f10d52017c13f40c18002003c03d80c704aa0402014c177179e01fc03e807b0f4e2c640558a990002087c01483b917a60c842488b8f0eee05145a480c1003d05de03d807d00fe1e9c58c83bf01562a64014c21f19c1003e222800f179e00a454c8c0d0cbe1c0c34486fb0e1a2f442318b6f0c8a2e3c0bac491008b16845e940298052115c5e84029801e2f3c0528b1900520efc222870d0e0a1c44336804480e32a6410f87090b3e2c640548c8c801f003c1f18bd107ce13fa007c445000201c422b845b17a22dbc0078a99020a29445d28c550c8a2e3c0d582ae801f2f4400085e1043e023c03f807b00fa02b4055839117922e940b6800f041608145ec8bc505f20ab46e582211ab901c622280010bca17842f3821f00fe01f45e68177163206045d280ab0f6e2a645e4820900e205d40bc8b8f16de118c5e887090cbe1c0c75a85b717a501c654c802f009e087c047874300e108b61318b4883032f34222821f011e05bc0828a99015a2f24104845708b62f440078b6e82ef02940538a99174a041622b82df17a1033e1c28bd680ef04145b74045814a2c64055826f17490006000804517a205dc58c818100ee2f3c1df821f019e2e3c2488bd314c2111411640cf877e02ac5d28275016e0f5203bc18101562e940568bc902ee2c64027804517a20f8c01a8001011e0e4406783b507722f4c1908491069a2e3c220816b16921ba41f8868f17b201dc1798812819f06040bb8b19008a2f44000821f019e08b60558ba507c6087c04788d709ae105438f866d0941033e1c8845908b6114c655828f0d9e358c1a78821019e11ac09c82a6830305dc58c804517a2000410f807f153204a45d2822d17ae06045e782b117a6290c2228a60830301fc03e8ba50f6e2f241f18021043e023c18a875f0cde19d438387010e4a1c340c083430eba105c2fc84330e9e38aa158c321071e0d4441086bb069e290c248845b019d08b603f800100fa01145e8817702522e943db8bc915322c6410f83b507720efc5e98bcf06420ac41da800102ee2c641dc8bd3077e2f3c2488b8f16ee123403f807d008a2f440948ba50f6e2f241f180351486116422d85e916de155c0b98a4f17b104a658c8a9900420f8c10f808f03260b34058866f0d321ab43898721045a1c2432f8129082a19ec1dc819b971e12445e94129809e0f8c01a808f146e136c13783b907822f4c2488b8f028205ac0cd81290e860b1477d426f811e016c38a840482ef0114000821f011e029454c8095179e05dc021802317ae2d241c7844100c60d4a0bbc001008a2f440528a99014e2e9416f8095179e02a45e483e3043e023c03f865f0cce19a436a872502ee105c20d83b509ae09bc64687891b122f3216fc44508b60ade1c68b6e84df135c381838f043e0adc5e988d7088a)) (q (ReplayFast.packedGroup 6 0x3645a383b50731003e007809709b22f541fb8491171e00c4204840d134900c601880211692009c000805b0f22049410188531799032e04b80270772193402d40a980b204645d2810d16de05b40108b49100a032c5ea80c709b22f4c1dc80d880b32f3c523866f0d0a28fc54c80211692009c0698021169202d42d9400f8b56025c0108b49004e0164054844501962f440078bcf0232004c5d2810d17a62dbc1dc8e511b4a016a007c3e3001d032e04b80211692009c1c5845708be2f545b780a7016a1a2c3368c89148e016c06a8bcf076a10c46a740a980b216ac04b80211692009c0548bd10716312c5e983b907c2016c33586750df61c9420c80cb023220145d284d917a9032e1c58c4b17a616845e740a98b5600845a4802707c602a45e7800f877e0dec00740a980b201ce0008391009901662d580211692009c54c8a3f179e01cc38480a90cbe19a41dc872517a6004c0638bd101962f542488059171d032e3c5853b000e2e92063c383189501ce54c8a3f179e16ac04b8379053e01cc18f880517ae2f4c35e8bd51c4a0ee433786750d1a1c9420c84d7014e2fc429e80af863e1e5424240a780422d24222845f1e062dba048c0010792019c1908a56802701b4190844500422d2400980731df2117c5ea8b6f02f635f43458c550cda19943848a9902322e94236841f066d004e0098a9908da029a009c097015e2f441f180211692009c22280430cbe1c0c1ae8013018e2dbc22d8bd50122032c5d2409180422d240a384d90121032e2228bd1015e025c0108b49004e010c1f1865f0e060d740098007018f294462a8645032a2e3c061c49117a9029e6f68b19015e0c845e883e3088a0d341da8021169204640868ba516de0cdc0b680a70cd502be190844500422d241bc829f0cee0464236834d16322e9408683b5066e2dbc337868d1ca101ce057837900022f54061804d00e5030e1bc83f51896031c2228021169200041f2845f16de1a4c20884d90812030c5d281bd1631031e1bc8c4b088a0fd400083b507922c6404b83e501862dbc02680ba8187013c0108b49000202d40bd8cad1afa080c34587ff0cda0cdc5d24073953202bc1bc8c4b088a00845a48023171e030c1da83c901762c6404b8b6f028a01cc02d40c386421b0c1a640af86f23be202cc6610cda00845a4814500b1027e04f8d24814b2dbc05a819480ef11242d9402597ae33f426b8bcf004a029403b8a98814b05a45e784d700422d241c58c4b17a601541f083b702322e9408680a101b22dbc58c80310a4a04f41be8c9b0d561ac438887250e1e10642a685850b56387c5ec4025979e135c0128077012b046454c4077830e2f4c030c071189500965e784d7174a01840128a9880c30e2c62585b3179e2f4c1db83e100aa028426b802116920004018816d01b22c64292813d06fa326c35586b104061c44392808d0e1e10641fe858517b100960c38bd308fe312a010c021012a00940308bce804b02540108113153201dc1f283e117aa3be45e94021804a044c54c84d717a2025414f83e3013a01dc5e7844100420ed40df84150a0e1c843318bd70e122c641e884b70c72151a010c077179e0274010802509ae0004033834d16320c843848bd30cd20ee47c0409588fe009203bc021004a135c04a8c0d19f21e32010c0a5179e008458c8159174a05545c7816b004a135c09e80a1033a1ab43318c0d15321aac34b8ee500ed02960108b1902b22e940aa8b8f02d6014409e802509ae02840ce86ad0d62198c39280a517a200d41f18c9b02262a6414f859f083608c402240a597ae110467e4021804a04f426b80af179e044c54c8021174a02441bc8061053d02460488709014a19945ea86af0a71008608980af179e04f40128151034e06cc5c78021018502ee22f829e804302ec0b98a99012200bc0278bd700421a2406080f107c60f842228bd117a60e14625402195320084048866b0cbe389402d870917a60ed41bc829f064211bc62540c182e61a2434a87431946388410182cb04d20a8c16d8bcc815f044c09e8a3f153102a638480911af5029e381868906ba004c07840a581421c2433086650cda1abc712867b033501260678bd0800705c405087210e46000c33186af0e12012413f8b19045e0112039cda50c8901160fd8bc8804b01140128bd100e30e245eb4025808a0094036c38f17ad012e000806d04122f643d28bcc804b041c5b78111174a044c54c838d08922f541f180a1000228dc51c8bcf004a303418a8d9d0cbe198433186890cda363c58c804b171e055424484911a76019a025c38d088e11340b6802f0142014405d8ca30c8e094c278876b0bb61b647b78270808b01c40228073014a012a039c073179e025600083b500ce0efc58c404b808a00640838b6f012a11d44c9804b130a1b44428404b80e62f3c22280a7062a012a053c0e7088a044c54c8073179e009404c80430cc21bfc32f86fb008a01d40688341083a10dc393824d014e2f446258bd301522e3c1b582fb17a211145ea844f1c22123c2f8852918a214d2054c6fb0d12328c17d85fd089d029e0898a9900e62f3c01280990086197c37d871517a60e943a6404582262a6404a8073179e04f40228a3f16310116022813d02aa057c5c78f0d00a205ac4d281130142000454c802f004a3034661865f0cca) (ReplayFast.packedGroup 6 0x2f4c02a80211692000432f86630d121a547b78335179a09a417e8cc705b6149c5c7400180520fec5ea8b6f02f600ac54c809d0a0e00845a48023005e001c5d2800317a601540008d2100622f3410b83f3081607d43438b188063022404582fd082607d42738ad9061500960108b4900562a64017802900062f4c5eb806b17b20fb404e8025100a117c5ea8b6f014e02d40bd868b0d1a2d4c35c866d04162f145e481f50a622c62012c02500522f5c057847d19f900960148bd7006200a423c80248063119c67e4029800e2e9408580290057001c08c8ba480532a64014829f00422d24011800317a62f4404e80430cbe1bec38a402996de0ed40018bd3000e2e941dc8b190d2219fc09e815d171e00a40518044805305cc0108b49016a33ac0108b49016a000c5e98bd107d200d40038ba500aa06545ea818502322a6414f8023008600a4060865e800f00845a48001000e05c402b80a109b22c6401583b500ce04f40ce86ad0d1a00c45e88071014900c601f8bcf00560ed4018831f069d00ae02b8b19006200ac01782348057001c26c80a100062f4c1f5817100aa00845a4804900d2011c65b8c9b0ca21aa4346813d027e052c0a481a1171e012c5e88071053e2dbc0158e9e8097015c58c803f179e000410680a100062f4c00383eb02e2130402a8021169228dc51c831f00be2dbc05a8cad009611145ec8d650b5e16b40448bc9187236340fa875080bf031400f4049807e2f3c018804916de017c038806d17b2082c0308bc880e32f44038810d053d01c60018bd30632198c38380a100422d240a9802b1a422a62036c31f1a162cf4301852308c21f5a02fc0571632001c26c80a102e2000c5e986ad0e420684623823300890126101800709b202840b8800100922f2402f85ab00c22f64025868d0d5a32540d0404b80422d2405a803f179e00c4025800680c3015c58c821100c1017e0108b49016a00fc5e7800709b202840018bd307d605c420c87210e461a343578e5101de06540d0844504d22f4417382c71aca0c2c5e6404980422d2405a803f179e00c400384d90142000c5e983eb02e2015436e8bd900921064390868d009739440ca8445117a2f42024c021169202d401f8bcf000e1364050817104662f5c0d0806b0d5a2f443468194807f00c402b8b19000e13640018bd3030e08d2018c00709b2000c5e9803117a200fc5e7818707162a6201fc04900630de4018806d179d00c60018bd30632001c26c80a107d60edc0c3841515321c84015870702a500ae03b800797aa001c009802b00ae0a7c73f8b18805700845a48bd5007e2a6401180990086197c34a86890cc6000c5e9800717a20fa401a805500ae2c640158b6f016a05b407787430096062c0c88b8f179a0b2c6a2402b97aa00c402b8b190056001c5e88021169200fc54c80230132010c32f8663031e012c0b5805f02de2e3c5e680c51c260a1c306404b80062f4c1f4803500aa00043a18203009602345e483ff17b21ae4030c1f5178900fe039803180062f4c0038bd107d20c645e780310e3e198401f835f006a015460680a11d9a2a642df85ab0a0e080c2c38df317b100fe382803180062eb45e9402b800e2f440018bd3004200ac5a4401380da004a015c44508b63ad405d8b6e80272f3c0018bd317ae0e54007ca99181a197c37d85a0800f064c038802108ae20141fd836f0652001c25a8024800f115c1fd802100020134274811e800b14f407b400380422d240038ba5000600c458c4003800e2e940158bd502e200fc0038ba500562f5426c83e5012202841e683cb076a06841738003001e1c7420c85ab08e211d46a04003807e001c5d2802b17aa13641f2800517a202841da8013189610541c58003153100ae0028bd1000e2e940108b491df212441bc80a8800b001c5d28021169200145e780c3171e014405b816b027e00ac03080950002080c0468191179a083c10481f5179100ae1f18035014200ac2c740c38922018601f8005179e0dec1f18007174a02841da8bd509b2105439080030e0e018454c4095874200fe0038ba5000a2f3c0108b49012a00fc222845708b62f445b783e306f635ac05dcc571ca102a61c58b8f0efe2a6201fc03f15321ccc04a80070042121a01fc013012a001c5d280211692124401f4095800e2e940508005179e2f541f2817109b202440ce813d0e662a6426f8c0c812300145e786ad0d52198c0078c0d153202445e8838b189502460028bcf0d5a198c6068a990e0e2f54030c0770e19004e0028bcf06f20dec6258bd0800f004c003806117a1001e00383e300b600145e781191532303432f86890cc602740178001032a2f5424881cd171e080c0288173196d016e0108b49016a001a009c005179e003c32f8c0d0129003e2228005179e1c0c344870d17a2115c0538bd4800b00845a480911632004c0638bd1001e025c0a38145174a2e3c08c8a99053e001432f810b16de14ec061405984be376202bc021169200c60a3800f80622a6402c80211692003c05b8b8f016a2dbc3bb8379053e02ec18f837301f2384a018c07300b1003e04b80211692009c0078a9900622f4c3268e248063003c54c8059012e00845a4802700ae004c0638bd10d0616e2007c059012e00845a4839102322e940868b6f01522f441f180cb17a60c84007816d004e)))) (q (q (ReplayFast.packedGroup 6 0x13e3ed803d00a2013c3b987470eaa0274412863f0032154440a80b91b620a4c761837700ce15d401a8e9b091602540fb8a711611019e01e80b90fd215cc033405580aa013c2b98de6813b1f6c04e803d0172205204ec7730e8e20542b7806784aa3814280881909d61332029c605189a2b6c00f404b95a61d5c6d8403d905200f404e80530f621f3c3ed82bf016620346da819700961a943e286f70c020a5c17782c100ce1f92025c7bb013a1f6c134803d0f620afc02987cf105212946da81970d4e1a9437b8ea5104a18dc2be804b005e3ae440f87ef0ff218742b6873480a700f43d88053101a02ce240882880a702cc15d882900a2013c02984a51b6a053c351869f0e5632fc15585d9016e1fe41ab87c4816f1d143e240b3813a1f6a058c5ed14d502a6259825503ba1fd400f8c01065e03ea01ec829013a120401e40a5809e01540298b2101160ffc1fd81f110322ccc0eb8b1c807b02a4028804f00a612cc05281330396278c0b18b0703d200f457581a30756313a01ec03d15dd029623e80a501520154029807501621f6c3e78815103e0aec52f40b18afe0ea45a240a5901a12cc78680a4815f15e409881c1025a1b341a540a9815215f476340a980ca2034052c7ef081a209204ec3a71051026e1988099820e31da04bc9cd059e282c3b18883040e1d1425189e91036286202ec425040d00b6441861f09ae129415e8097013625ec5518551143500ae30480b9010a11940b3802b00ba00b42108cf51db60264153840900ba0214236842119ea00b42b9833316963742016c08500ba00ac0b38465017218242108cf51db6026401682a681331f0c034c1ed0af218bc2ce81890ac500b6042802b00ba02e40b3846d08ca108467a8edb0af21f0c0e0855f0aca16040f18099026a258c01689230e62238a016c05d010a12f4232802d01721824034409992b6247439888dc80d30ef4321405d82ce01a44e0816700d2277c0158bb100ea0172034c0690a2e00ac0b3898900d21e0c19e86110baa1dcc3a3850280d301a4015816708ca021405c80991306236c04e80a50be6226a04ec16711b611944d6809d081e26c204ec229137e158448d4099813200ac23286cb02860274114898c813315cc19d809880d300ac0b380b900d202a44ac8409129d02a60b380b90a2e258a034c0b900ea059c4ae80eb13be01762b985b48057017423d802b02ce02e44b180b900d225aa015c0b9005601740b3895b08f625b428b896480bb11ec02e40a1857630ac7318b050d6901a62fa849280bb00ac02e807502ce17ac3d4860b0ee61ca403480a10c3e2a4c47289b51372317420e84fc8143059c232808501720282052c09f123501a62328085017215cc0198e5b067e02a202ec16708ca021405c82bb0f52182c3b9805d0f0e01a202ec2bb014100ae015805d08d2029447d851711dd02962b980b908ca02142fb860b0ee6029415d858300d1029623280b9010a17dc03a8573014a396c054c09f0b31029603a85ca813b15cc56e4069813e24d202ec46d005602e402e8974805702e40b3896308d2027405c84650a9a059c0428075014a2d6c47289cb18f61dcc3b8877d0dae1be405086e10c3e0aec1618e631dde30ac034802b03920bb2053c257044d029630480b908ca0d2432184650af23a6c04240a19256027e12b86c0813b059c4e040998852184204bc7450109017628b896a8013025c1dc800900b902562be824909a228c2048c541050501de6468273113101860e385d500c101ce06d854a80e30d14103406d81ce01bc73c801a80d7273400d40698bda33fa033c25505661e8c72781390549018e0b7809e80c3129c21c405f885a079202dc26902cd00362cd800c80af18c42d840498c7a0122025c2570c6e012607985950b75011616b8e608087090c385403f89de13ca01ac641017100c63e082b2805f3ab431e8043005e12c401a8063026e00c4022803f091e21f43d78139174215ec12b801f1b6e1f643d285c31506151a022c02f006a07ec0224047930228240cb8888808b00c41ff802f096215ec0458043007e123c31f8ba10b8604e400f82e3150637dc2a34043805e07dc01a403f8fea36a2017c02f075200c424683a507421244258825f0f9a0ad415c87b30f5e018c5ed8ead0c7e18f43f6803f1b12181c07f825d016213ec13280b315b100fe31e825f056a1f3431f87ed18922aac30384731ac500c601884b1092a10b455f801e806b15ec201403189622afc017c3a5003d00ae0cc80a305e9008e2b7802311fa15bc4fb802b0c4e209c1cf402b8ade2792011c56f04d2008c00d80250ade25e42fb860b0efa1be42b786290053332c4594025858236e479c402385ee15bc2fb85690b56189c4f28a1113ee220420e8019053a395432c833301a2099c2f385e504ee1f1a010c1f30a15004e11b856f16821afc37881df0516332a007c1d90001001e14e801d0f8d000e3a682668003004c0018bd300022f3c015800e800300a418f8025088a0dbc59e8bf1000e2e9402d810b00520fec5ea802b153202745ec83df0a0e0084017800317a601545b7817b004600045e485af04160fcc3278bcd04d23664148402380562a6404e8bd900062f4c02a8bc51ce60844741873b1da5000601483fb17aa2dbc0bd802b153202745ec8089011600bc0038ba50006) (q (ReplayFast.packedGroup 6 0xeec31580c9094e2294582892a819322a45828934818b11cc05d40a984ae0314017804f0ae1020625981331a5a0eb4181808103d202a426781b118460b5a063c0190122295a062c52d047209aa061c5ed0aa9026e4d5800680cf026c03284bf1302038c4e68165120a04842e8854f1295011e4c088b911120afc75682390752252c3c08067008e190c0ed86d313f628743cc8207120a357c12883ae80cf08e44a58981057e15fc3508a2b0376081c4824007800e0a7400c87c704b20d1411d4037806e1e044ca4037806e0b4c0bf806715a903061ec82068177000c00b403183de00c2059cad3144501062bc8e6103da01143d2804080671bbc30540178c1201cc042802b0176005c2a581670e7202cc1a980c1035e038c6cf8bbd0a0a07ec3a58bf30ef20bac30580330bee23da060c14d002502f62b78548817701cc015847900e600644b580b702ce124c4b140b78bee2352059c07308f200aa039c073003202dc05d80b3097a03a423687a90c161dcc37088fd017a064c6498942817b2c0c0b040bb8036027c05940b7803225e2039c01912f202dc00c801b0166038c47e8025013e29dc16e81931c120d4c4f286090026272419c8c1700e615844a140b78576006400d80b3013e250a059c02911f9024e295809281630b2400940a58492283c32081ed0d9236dc51a815704ae0b4204ec63f0c45026e0c9855c812b0cf400940538906000a011c053012a16241d3852d0f361d141ad802304250256003801f00a60b3c3c0809480a70a4c761805309ea070405e891480a7001c2b380530c7e3724124871b00ae29ca029c56700a60a9432b8003003e109414982d5074e3b0c00a852f0a8607cc0898c8c80a70a4c761810900a6026c08b8289034a02f41208222813725440e040539d8613d43028053121a159408181f315a9025614986c7012a1e6a024cdb903da2fd40528926805309a40428979013609a40428ab5110202744e484ab04d200a42838269003617dc01288b303b2370c2f981c50002065c4a18261009227fa014c01b142a292434e8028813b09a40428ab5003617dc04e8a150c161df437c8029804a00a204ec269010a220455a85f7003600946e18197047e27fa04dc5f704d20214305877d0df2006c04d8ab5004a0bb204dc5f704d2021430587730dc2006c4598a0b046e28544df822903c630ac4a14055838a015204cc57d04ae0ae46e482490402055c017829d0129024e76b8b9e812312cc2bf8065074a0d141ed40638226046473f8b128027004c24080030032255c03180130bfe112c048899d0bda024c44c88d91332018c00985ff134a08dc2b78efd1232095c2f18d63081a28f44c440939332018c42c899d032e024c2528899002617fc0dc80991d4a1be40584091812201d204cc44b1349018e031899e81270afc04940638a0e000c44c88d9038a000c0318012812700644ab409188fa004a043c12f0381004e00189a70c4a269c00980030d95004e4d385750006004a008c20901460042009c99d002600aa028c7450055005e00184650aea000c009cbeb0109004600b8d0480070a5400180110a8e000c02882550c0a004a028c01100060954133854715ae02f4152401184aa18041338011051e02f4001843b054a1512008c60100220954001801309a5004600182550c02004431b8545002714543fb401180a2267412a86010006226400c8011010e01ec04481d7000a14544d285e9025630b4048857f03fe2c5441f89570026120440e409180a2004412a82670006021c0eb851500a6180400c80050a1a269428d899d11322ba431a849f02be20fc04940118c02095400c809919b20a32001c2950122004412a80030fed024e00989568123004414a809a8023024c14a825504ce181430086070bba0a5402888990226039c0838111191a1214144821d002207f41fc809080231814300860700a2006431e85c11bea0274008409380a2181c30286010bba273414a82550032392c727828503ae36dc03e808704ce37e404984270b81024e44c89a517da074411b890680a30a54028809305920954089826680a302cc3008605052a151c028829501260892059c2551956081a049c093063e081a049c09306560ca400e8255052a36146d180ed0c020dd403f804d0a8e09ca049c2950166013403f809306dd02ce12a801904e602dc05d8c510a26148463185c9031a11840e980b28177151c3cb825510be0dcc22f851e816f09cc2a282730f2e095400c8c510a2614846318ad7031a118417f80b38b9e0b82001c5e509ee000a056c4b318f1029601082dc813b0dd47178365011601fc58d406783e636da031c2a1001d015614e800e80a3044c02680ab176e02b45f68e7f165a2d4408e8a410ce21abc0318bff021a2dec0b68da71eae39fc0898b2d1c5a11445a8404f83da1b7c6ec404b8bde358201ec30710a9005e01e8a91009e005c12b804b1bb204e40288d99009607b412b8f251b7215e439781b70456032475c40518096128c06f404f802e1f3c370804f00a2165c05b401780aa1fbc0258579009e0b9c01e8609075208e475687f51da2375c0c580670c86076c46b801709aa086c05281f70ac5019e02584e11bad015640a871900aa1fe2025c81f00962052027c815009e1f6c01e80b904aa012c40f860b18f617d440c882b1005) (ReplayFast.packedGroup 6 0xc02e4045809211e40224049803a12a401240458056129400e40439b7201060488081012e00bc2be804908f6045404c804100d2011402182e2808b0f2400f8045017e016204cc57d04963852024c0810e8a00bc2be809f0091022e2048012810300bc0408097078a0b043ee8257057200bc36f808b00b6015a04bc1ed0123002c30e83c5058200bc00385ed0ad6020402bc02b007a18ec00e402f8032092431f802f0016015c1eb809103063702048c02f0016015c1eb81a9061d015e017800b087e092431f857d0b8a01fc02b402f81222f1c04b808904921adc31f857d0b8a0ffc017829a812f1b14124863f0afa17142a68d730479024653986c50a9a092431f8581047a08ac04b831106ce0a4c00382e50122026204bc0070b0215f412481ad036a249c048c1e30aa5001e0038a168117001c0544067800e019a023c007008d021e00380b2810b001c50e4083800e10aa039c0070a3901b600384dc80d7001c0414065800e09aa030c00703cd017e0038a2a80bb001c6af405b800e2dfa02ac00712c1014600389d2809f001c45c403d800e260201dc007144900d600389d68067001c4a54031800e27ea015c007141100a60038904804b001c4f84023800e224200ec0071111006e00388a2802f001c4474011800e229a007c00713d9002e51180078056005c0058a0b18f61dc436b801b1286004400389cd11fa07142d2800f053a009200dc01b0022001c00e80a5013d007600381ed0af2004400e8c1904ae376401480870dd50076003801b013e004200dc9cd00230074015801b0046001c2bc86090016150c05d82951cf2037410381c10552073c08b8d0d0021008e0038579000e006c3208017006218443b98023006a37f42e38032806b005c3088773137600ce00b85eb11020c6c4a1401d803618443b98007002e17ac2ba801d0c82008c6e4888109c6250a00ec3c500360954003804f00360a5400d8c7704aa001c2ba800b0066007427c8b8d085a0ec4256811703d6041c1448c71154a1272019c207003500c605d801b00ba001a014c08b0061006e005802b002e23f450580550051002e003800b03da13d4091400b800e006c3b2800a8037001c2bc8033048e005c00d807301ea28544e4840d13fd00ce0038017003601cc01980cf001500ce00d80171e72001c01985810b2200ac00b8a15128625e452482bb027500ce00b801b000e13d42fd81e30066263c4a14033802e23f200dc2550036001a016c0cd03da26a200dc4f5099900461c88c8c800f006c057806d002e22044ff84a5142217ac4f286110ee6001c4e482d91e160c6c55a89430c221dcc3948017060a034451380c513ed001e30883b501760de400b89ff102222043048ead000e190c4bc85ab0021001e756863f000d006e03580170036285400b87b513fe02ec016840d139100b625980651e2a031c048803c8037273404e801a805722cc00bc051002e00b4042802b078e032c4ea8017019600b405c803300b6232a019c56f002e00b404284650a9a02e406588e50bee182c3b987710efa1d1c37086d70df2027c4958e050141005e016808508ca02e404f802d0172005c01984a70b960aec05b84928067005c01680b912d60aec30f8573010a00ac1e385eb00661dcc3ad88ef019227ba00bc02d006a005c4604035805a00d430585f7118d00d63c38772805b18443b987470e5200ec04b805f005a00d4069803b0c221dcc0658739125602f410c878f0776219a01ac03b0c221dcc394874700c200d406986110ee61d1c06580d515a607e4705892481ab032c30887730e8e00b401d80350f361ca428085d501aa036201ac0d3007618443b980cb006a1e1c49540d98f0a10da069c03b0c221dcc394874701a60364030c78500c1036602f857901a6035401d86110ee61ca406585eb1d8627341ad80d10046380c34d40d5893e36bc03a40d38c3e00b43088773019617ac39c80bd05761d6c4e68860817b00b401d80cb12fe07844b14097904e018202fc0cb007618443b9874715a618443b987470932274201dc0cb136a273401680cb017a18443b987470bd6086456985011c0a13ac01d809708861d6c4ef8a8b10c6017c3b340978196095401d802d017a18443b987470a0213ac70284cd0f7100ee01680cb017a18443b987470a0213ac7028347012d00b630887750bd600b410c89cd0076034c2b983c500ea1f2432540d38076032c4da403b939a18443b9874715a600b4065849901760de42d586110ee61ca44b187eb13a221844338011138200ec73c80fd01a2380c4dc4011857e1df437c877b0e82065c71b82ef05ea0f940be8010805b034c31f824905ce15f430887730e8e0a6476182930b123bac084830102b6139401189df1c0a00b449a40d38c7e09242be86110ee61ca43a38ec30526162477580d102120c0424f815b1c06008c1ad8e0513f1011625d8de2808315fc11481ed008a010408a86730746164c20040cf8122038400f40cb82ce081c05d857f1505001e75680070c8502be23f80ba80a3014423b80ba80b709a404280e304d200ac04284b908ca09ec0d78ae3167e04c4057801e802f183c3b982690056005c02d892b08ee1e1c49a40c984d2006c1dd80c904d2006c06588e70bee1b8c1b440cb926a129c4958167128503262fb860b0efa1be413481670036))) (q (q (ReplayFast.packedGroup 5 0x440048061000e17b4011856b008e002a011c011078a015a00ec0110012003c00dc47b0091005e008800900da01141aa8017010a0044007847b0976001c0018c4308f22acc32180930015005e007847b08da01ca006c00d097611b421083a910fa00561d486e6802301bc007c00f006a005c2d5801500a1003e3ee801b0022003c04d803709620ea414e87c71002025a008c01d008a003c04d8033057a0184015801080370bdc0074017807600bc00740158f6a003e013803b004a003c00e803d004e005400b82bf005601843c786f10046006c1608215001e011401580390061006e15f801a8047017400dcccb009d005e00780450056006c2f782bf00c21e3c378882700ba332c1778023002e04fc02c401180221bf200dc027002900463a58087000d003e4e6800f011a00ca007c03d0052019c021807505760a8c02e802701c62b8c09085970dc21bc4176801b094e003c034801080870a8c02e84b301c600ac3ee803f8576187c02c8b371961009e0048033000e009402185ef078a01d40048061005600fc025809d0eda32fc01e8035096200a41d480270b2d012e021800300960aec02d807100a9012e01f80430bde0f1403a800900c200ac37e874b0afa00d41d48c5f0da60ccc4078084807f010c2f7802b007e0ccc02580350afa12c41e983a5040d016e004806d057628f402a404b8012018402e83c5006a28f402b403f878a01d4015809d007d010e003804300160024030802b067e00f415d858d00961d2c372880f010a26fc0f180c1185600a2021c03d000e0aec3ce40418ae600d2015c02b006a00b62b98006805700ac01780070ad6002c0338046805700ec2b78006804f048418e80990935007e0098ac2801300541e28007005a002c277856b00b601042f6808d008a007401e80a5005618b43538db70f46078c0908139003e1d643d687170626009c004402d8086005605080a9005a31dc12d8dd903da2cbc2bc80bf002900b605080a904b6376409c825b1cc209e40e0802c815302a45fa808d014207b42bc80af124e04543de801f02723762057c0a103da142a054cdb901430234003805b01421d2404340a5803a0afc01e40a1808a00ec00e80c3007900fe005805b007d027e54480131771027615d803c813310bc00f401583820054302802c811b04cc04c84b904ae1e8c0ee82b9003e07a4216849b092e0eac0c881b11846023204cc0990266014402087a2813326ac01a405180761034015401b80a2015411b801a812f10b424d40938da626fc2ba835901263a52009c37f002502461c080128103103c009400987c20022034c2bb1609016630f85a68093) (ReplayFast.packedGroup 4 0x1c46b861300fe01ec62583630bce365c24e400d800e120423a8113001a179c2f0861b0c62013403d88d71b2e125a006cc6d000d002e00382a11b32044c00382a1001a002c00f8c0a801f1204003400d800e0a840038475000e095c6cc800b0032000c053800d0bfe0dd45f8807f009a008403b400d9b0a09f41b18b3d011228344aa400b800e095c30c86131b3211d406e83dd000e18646cc811304ae184c05884411ac500261508007801e11ec004800d00c2009400e800b000e17b4008804100ad003600780250016000c074801d0066020c00784af0046002c00385ed006a00a42b9803e80130044004400b8022002400385ed004e00440308025001a002c2b5801b001d0036007847b003a009425d8017002211b42bb8015001a31c42ac85471835009e03c800e802f003c23d8017001e1cfc0468011003a000c16e802500f23b6c03580270a1e1cfc072804d01d212f409e835508622b2c2de8013155e2ae452d8ab70146046c08787c3013e29bc564816d016a14fc34280d6804f003c072804d00262b32012c479001d005e00b8035004a0f14008800f000e17b40048061005a006e00d8056804b005c0118011001200440368065008a003c00d801100c2001c2f6805f1871008e008803c803b00440244017803a005c007847b0a96)) (q (ReplayFast.packedGroup 3 0x1a002c00708fa001c0048f39001a3c7c04a8015180a185475680070012004479d8005001a003c186808b0102275200ac007001200340088f3b0bfe0f3c1a98ce306a2358c3e1857f064614dc00a836b1b5100560038615186d00460038475000e00340048f39001e11f478e84ed00ea3c7c04a841d086a2b14396400d8906001a004c0070906002a001ccfd17f500060048e7f000202b40264001809a001c23a80070156023c03d807d001a044c24088d70022099c0898003021a39fc00c800b05ba365c0ea80151616005c136824507de20b40008b9516ea070c3194017800620f200ac00b0032000c03188468023) (ReplayFast.packedGroup 1 0x1c150800700a6001c004847d000a120c005800105ba2ae4048801317f2000c5ff4005800e0e9c0024009874e001a002c00500a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25942 : (runProg 6 (evenMask 217) (s25942,get4 s25942 0) p25942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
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
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4618 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5846 u63 63) u127 127),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R Z2024 u104 104),(R Z7741 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5046 u63 63) u114 114) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1379,(R Z6777 u52 52),Z1379,Z1379⟩,(R u108 (R u76 Z2287 76) 108),Z3390⟩,⟨⟨Z545,(R (R Z5505 u63 63) u127 127),Z545,Z545⟩,⟨Z1642,Z6900,Z1642,Z1642⟩,(R (R Z2582 u18 18) u52 52),Z3635⟩,⟨⟨(R u71 Z736 71),(R (R Z5652 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u40 Z1831 40),Z7272,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2825,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1167 71),(R (R Z5870 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7820,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5145 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6812,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u62 Z2360 62),Z3452⟩,⟨⟨Z599,(R Z5536 u114 114),Z599,Z599⟩,⟨(R u65 Z1692 65),Z6976,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2649,Z3691⟩,⟨⟨(R Z783 u12 12),(R (R Z5704 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u109 Z1899 109),(R Z7381 u52 52),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R Z2873 u127 127),Z3963⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4973 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u86 Z1210 86),Z6718,(R u86 Z1210 86),(R u86 Z1210 86)⟩,(R u108 Z2177 108),(R u126 Z3306 126)⟩,⟨⟨(R u65 Z421 65),Z5421,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z6845 u28 28),Z1553,Z1553⟩,Z2401,Z3512⟩,⟨⟨Z654,(R Z5573 u114 114),Z654,Z654⟩,⟨Z1734,Z7059,Z1734,Z1734⟩,(R Z2713 u114 114),Z3762⟩,⟨⟨Z919,(R (R Z5737 u63 63) u127 127),Z919,Z919⟩,⟨(R u40 Z1940 40),(R Z7472 u52 52),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2926,Z4342⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z5006 u114 114),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6742,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,Z2230,Z3352⟩,⟨⟨(R u90 Z472 90),(R Z5458 u114 114),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1603 u127 127),(R Z6872 u52 52),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u108 Z2486 108),Z3591⟩,⟨⟨(R Z701 u94 94),Z5606,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1790,(R Z7178 u28 28),Z1790,Z1790⟩,(R Z2767 u125 125),Z3824⟩,⟨⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5775 u114 114),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z7616 u52 52),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u121 Z2957 121),(R Z4490 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4666,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1137 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 Z2041 40),(R Z7751 u28 28),(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z3071⟩,⟨⟨(R u71 Z331 71),(R (R Z5056 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,Z6784,Z1388,Z1388⟩,(R u109 Z2325 109),Z3422⟩,⟨⟨(R u76 Z578 76),(R Z5515 u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1653 u94 94),(R Z6922 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2632,Z3647⟩,⟨⟨(R u71 Z745 71),(R (R Z5662 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u108 Z1852 108),(R Z7297 u28 28),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2848,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4731 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),Z6003,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u121 Z2123 121),(R u62 Z3192 62)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1470,Z6821,Z1470,Z1470⟩,(R u62 Z2367 62),Z3469⟩,⟨⟨(R Z623 u45 45),Z5540,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R u65 Z1700 65),(R Z6995 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2656,Z3708⟩,⟨⟨(R u76 Z790 76),Z5710,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u109 Z1905 109),Z7417,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2877 u127 127),Z4094⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4979,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u86 Z1223 86),Z6724,(R u86 Z1223 86),(R u86 Z1223 86)⟩,Z2207,Z3320⟩,⟨⟨(R u65 Z428 65),Z5431,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1559,Z6850,Z1559,Z1559⟩,(R Z2426 u63 63),Z3522⟩,⟨⟨Z664,(R (R Z5585 u63 63) u127 127),Z664,Z664⟩,⟨Z1743,(R Z7097 u28 28),Z1743,Z1743⟩,(R Z2717 u84 84),Z3778⟩,⟨⟨Z932,(R (R (R Z5742 u63 63) u114 114) u127 127),Z932,Z932⟩,⟨Z1957,(R Z7578 u28 28),Z1957,Z1957⟩,(R Z2930 u104 104),Z4382⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5014,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,Z6749,Z1341,Z1341⟩,(R u108 Z2270 108),Z3359⟩,⟨⟨(R u90 Z485 90),(R Z5467 u114 114),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1614,Z6885,Z1614,Z1614⟩,(R Z2504 u104 104),Z3609⟩,⟨⟨Z705,Z5613,Z705,Z705⟩,⟨Z1799,(R Z7192 u28 28),Z1799,Z1799⟩,(R u62 Z2774 62),Z3830⟩,⟨⟨(R u86 Z1051 86),(R (R Z5782 u63 63) u127 127),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u7 Z1990 7),(R Z7690 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4689 u63 63) u114 114) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2048 40),(R (R Z7766 u28 28) u52 52),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z5113 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,Z6790,Z1392,Z1392⟩,(R u109 Z2336 109),Z3428⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5527,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1658 u94 94),Z6933,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2640,Z3663⟩,⟨⟨(R u71 Z751 71),(R (R Z5671 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 Z1859 108),Z7325,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2852,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1189,Z6075,Z1189,Z1189⟩,Z2136,(R u126 Z3202 126)⟩,⟨⟨(R Z386 u104 104),(R (R Z5180 u84 84) u114 114),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1487,Z6831,Z1487,Z1487⟩,(R u126 (R u109 Z2382 109) 126),Z3475⟩,⟨⟨(R u109 Z632 109),Z5546,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1706,Z7009,Z1706,Z1706⟩,Z2660,Z3716⟩,⟨⟨Z799,Z5714,Z799,Z799⟩,⟨(R u109 Z1914 109),Z7437,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u40 Z2894 40),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4991,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),Z6731,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2213 u44 44),Z3326⟩,⟨⟨Z440,Z5436,Z440,Z440⟩,⟨Z1581,Z6856,Z1581,Z1581⟩,(R u109 Z2438 109),Z3546⟩,⟨⟨Z679,(R Z5592 u114 114),Z679,Z679⟩,⟨(R (R Z1762 u66 66) u114 114),(R (R Z7135 u28 28) u52 52),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,Z2735,Z3789⟩,⟨⟨Z943,(R (R Z5749 u63 63) u127 127),Z943,Z943⟩,⟨Z1969,(R Z7590 u28 28),Z1969,Z1969⟩,(R u57 Z2942 57),Z4423⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5020 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),Z6756,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u108 (R u76 Z2275 76) 108),Z3376⟩,⟨⟨(R Z515 u12 12),Z5474,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1630 u64 64),Z6890,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 Z2522 57),Z3615⟩,⟨⟨(R u7 Z714 7),(R Z5632 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,Z7220,Z1814,Z1814⟩,(R u62 Z2786 62),Z3858⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R (R Z5788 u63 63) u127 127),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R u7 Z1996 7),Z7705,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4707 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1158 71),(R (R Z5865 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2054 40),Z7776,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u76 Z1426 76),(R Z6808 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R u109 Z2345 109) u125 125),Z3445⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R Z5531 u63 63) u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u1 Z1672 1),(R Z6961 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2645,Z3672⟩,⟨⟨Z778,(R (R Z5692 u63 63) u127 127),Z778,Z778⟩,⟨Z1883,(R Z7359 u28 28),Z1883,Z1883⟩,Z2858,Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u22 22),(R Z6411 u28 28),(R Z1203 u22 22),(R Z1203 u22 22)⟩,Z2161,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6839 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2390 126),Z3503⟩,⟨⟨(R u109 Z644 109),(R (R Z5558 u63 63) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1723,Z7026,Z1723,Z1723⟩,Z2664,Z3754⟩,⟨⟨Z808,(R (R Z5724 u63 63) u127 127),Z808,Z808⟩,⟨(R u40 Z1928 40),Z7454,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2911,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z5001 u63 63) u127 127),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6738 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u108 Z2221 108),Z3337⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z5453 u63 63) u127 127),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1591,Z6862,Z1591,Z1591⟩,(R u40 Z2463 40),Z3574⟩,⟨⟨Z689,Z5598,Z689,Z689⟩,⟨Z1770,(R Z7156 u52 52),Z1770,Z1770⟩,Z2758,Z3806⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5768 u114 114),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1974 u104 104),(R Z7596 u28 28),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z2947 57),(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5038,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1374,Z6764,Z1374,Z1374⟩,(R u108 (R u76 Z2281 76) 108),Z3384⟩,⟨⟨(R u76 Z522 76),Z5491,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1638,Z6894,Z1638,Z1638⟩,(R u121 Z2550 121),Z3619⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,(R Z7254 u28 28),Z1818,Z1818⟩,(R u126 (R u86 Z2807 86) 126),Z3862⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),(R (R Z5810 u63 63) u127 127),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u71 Z2019 71),(R Z7733 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3032 57),(R (R Z4587 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4619 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R (R Z5849 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u40 Z2035 40),(R Z7742 u28 28),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z328 71),(R (R Z5050 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1384,Z6780,Z1384,Z1384⟩,(R u108 (R u76 Z2288 76) 108),Z3413⟩,⟨⟨(R u76 Z573 76),(R (R Z5507 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1649,(R Z6907 u28 28),Z1649,Z1649⟩,(R (R Z2584 u18 18) u52 52),Z3642⟩,⟨⟨(R u71 Z739 71),Z5653,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1846 108),Z7275,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2826,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4726 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1169 71),(R (R Z5871 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),(R Z7821 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5146 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1447,Z6815,Z1447,Z1447⟩,(R u62 Z2362 62),Z3454⟩,⟨⟨Z605,Z5537,Z605,Z605⟩,⟨(R u65 Z1694 65),Z6985,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2651,Z3692⟩,⟨⟨(R u76 Z785 76),Z5705,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1900,(R Z7397 u52 52),Z1900,Z1900⟩,Z2874,Z3967⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4975,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u86 Z1212 86),Z6720,(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R Z2187 u122 122),(R Z3315 u127 127)⟩,⟨⟨(R u65 Z422 65),Z5424,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,(R (R Z6846 u28 28) u52 52),Z1554,Z1554⟩,Z2408,Z3517⟩,⟨⟨Z656,(R (R (R Z5576 u63 63) u114 114) u127 127),Z656,Z656⟩,⟨Z1735,Z7069,Z1735,Z1735⟩,(R (R Z2714 u84 84) u114 114),Z3763⟩,⟨⟨Z922,(R Z5739 u114 114),Z922,Z922⟩,⟨Z1949,(R Z7488 u52 52),Z1949,Z1949⟩,(R Z2927 u104 104),(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u86 Z289 86),Z5007,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6745,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2233,Z3353⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5459,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R Z1604 u127 127),(R Z6881 u52 52),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u108 Z2487 108),Z3593⟩,⟨⟨(R Z702 u94 94),(R (R Z5607 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1791,Z7179,Z1791,Z1791⟩,(R Z2769 u125 125),Z3825⟩,⟨⟨Z1023,(R Z5777 u114 114),Z1023,Z1023⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7636,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u121 Z2961 121),(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4670 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1139 7),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2042 40),(R (R Z7752 u28 28) u52 52),(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z5092 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,Z6785,Z1389,Z1389⟩,(R u109 Z2330 109),Z3424⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5519,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1654 u94 94),Z6923,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2634 u52 52),Z3649⟩,⟨⟨(R u71 Z746 71),(R Z5666 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 Z1853 108),Z7298,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2849 u63 63),Z3877⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4915 u84 84) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),Z6029,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2125 121),(R u62 Z3193 62)⟩,⟨⟨(R u71 Z365 71),(R Z5175 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1472,Z6822,Z1472,Z1472⟩,(R u62 Z2368 62),Z3470⟩,⟨⟨(R Z625 u45 45),(R (R Z5541 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1701 65),(R Z6998 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2657,Z3710⟩,⟨⟨(R u76 Z795 76),(R Z5711 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u109 Z1908 109),Z7420,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2878,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4985 u114 114),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u86 Z1224 86),Z6728,(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2208,Z3321⟩,⟨⟨(R u65 Z430 65),Z5432,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,Z6853,Z1564,Z1564⟩,(R (R Z2427 u45 45) u63 63),Z3524⟩,⟨⟨Z665,(R (R Z5586 u63 63) u127 127),Z665,Z665⟩,⟨Z1749,Z7100,Z1749,Z1749⟩,(R (R Z2718 u84 84) u114 114),Z3780⟩,⟨⟨Z938,(R (R Z5746 u63 63) u127 127),Z938,Z938⟩,⟨Z1959,Z7581,Z1959,Z1959⟩,(R u57 Z2938 57),Z4386⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5015 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1355,Z6751,Z1355,Z1355⟩,(R u108 Z2271 108),Z3372⟩,⟨⟨Z493,Z5469,Z493,Z493⟩,⟨Z1620,Z6886,Z1620,Z1620⟩,Z2507,Z3611⟩,⟨⟨(R u7 Z707 7),(R (R Z5616 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1802,Z7193,Z1802,Z1802⟩,(R u62 Z2777 62),Z3835⟩,⟨⟨(R u86 Z1053 86),(R (R Z5785 u63 63) u127 127),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u7 Z1992 7),(R Z7694 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4549 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1146 7),(R Z5860 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2049 40),(R (R Z7768 u28 28) u52 52),(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1421 90),(R Z6791 u52 52),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u109 Z2339 109),Z3430⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5528,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1659,(R Z6936 u28 28),Z1659,Z1659⟩,Z2642,Z3665⟩,⟨⟨Z758,(R (R Z5679 u63 63) u127 127),Z758,Z758⟩,⟨Z1860,Z7346,Z1860,Z1860⟩,Z2854,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1191,Z6299,Z1191,Z1191⟩,Z2141,(R u126 Z3207 126)⟩,⟨⟨Z387,(R (R (R (R Z5182 u63 63) u84 84) u114 114) u127 127),Z387,Z387⟩,⟨(R (R Z1495 u94 94) u125 125),Z6832,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 (R u109 Z2384 109) 126),Z3498⟩,⟨⟨(R u109 Z635 109),Z5547,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1712,Z7016,Z1712,Z1712⟩,Z2661,Z3718⟩,⟨⟨Z800,Z5715,Z800,Z800⟩,⟨(R Z1920 u69 69),(R Z7446 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R (R Z2900 u52 52) u64 64),(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4995,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1250 57),Z6733,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u108 Z2216 108),Z3328⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z5437 u114 114),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1582,Z6857,Z1582,Z1582⟩,(R u109 Z2440 109),Z3547⟩,⟨⟨Z680,Z5594,Z680,Z680⟩,⟨(R (R Z1764 u66 66) u114 114),Z7138,(R (R Z1764 u66 66) u114 114),(R (R Z1764 u66 66) u114 114)⟩,Z2741,Z3801⟩,⟨⟨Z961,Z5750,Z961,Z961⟩,⟨(R Z1971 u104 104),(R Z7591 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z2943 57),Z4442⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z5023 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),Z6757,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u108 (R u76 Z2277 76) 108),Z3378⟩,⟨⟨(R Z517 u12 12),(R (R Z5480 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6891 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z2524 57),Z3616⟩,⟨⟨(R u7 Z716 7),Z5634,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1815,Z7241,Z1815,Z1815⟩,(R u62 Z2789 62),Z3859⟩,⟨⟨(R u86 (R u82 Z1103 82) 86),(R Z5796 u114 114),(R u86 (R u82 Z1103 82) 86),(R u86 (R u82 Z1103 82) 86)⟩,⟨(R u7 Z1997 7),(R Z7710 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3020 57),(R Z4566 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R (R Z5867 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2055 40),(R Z7780 u52 52),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z340 7),(R Z5138 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1427,Z6809,Z1427,Z1427⟩,(R (R u109 Z2346 109) u125 125),Z3446⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5532,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u1 Z1675 1),Z6964,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2646,Z3675⟩,⟨⟨(R Z779 u12 12),(R Z5696 u114 114),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1893 u45 45),(R (R Z7360 u28 28) u52 52),(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z2863,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4960 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u22 22),Z6713,(R Z1205 u22 22),(R Z1205 u22 22)⟩,(R Z2162 u44 44),(R u126 Z3303 126)⟩,⟨⟨(R u1 Z398 1),Z5418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1504 62),(R Z6840 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u126 Z2391 126),Z3505⟩,⟨⟨(R Z646 u69 69),(R Z5566 u114 114),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1724,(R Z7036 u52 52),Z1724,Z1724⟩,Z2665,Z3756⟩,⟨⟨(R u1 Z823 1),(R Z5732 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1934,Z7461,Z1934,Z1934⟩,Z2917,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨Z269,Z5002,Z269,Z269⟩,⟨(R u121 Z1274 121),Z6739,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u108 Z2222 108),Z3339⟩,⟨⟨(R u76 Z467 76),Z5454,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1600,Z6863,Z1600,Z1600⟩,(R u40 Z2469 40),Z3575⟩,⟨⟨Z691,Z5599,Z691,Z691⟩,⟨Z1773,Z7157,Z1773,Z1773⟩,Z2761,Z3818⟩,⟨⟨(R Z968 u84 84),Z5770,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1975,Z7605,Z1975,Z1975⟩,(R u57 Z2948 57),(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5041 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1375,Z6766,Z1375,Z1375⟩,(R u108 (R u76 Z2283 76) 108),Z3385⟩,⟨⟨(R u76 Z523 76),(R (R Z5493 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1639,Z6895,Z1639,Z1639⟩,(R (R Z2556 u81 81) u114 114),Z3620⟩,⟨⟨(R u7 Z723 7),(R (R Z5646 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u40 Z1819 40),(R (R Z7255 u28 28) u52 52),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u126 Z2812 126),Z3863⟩,⟨⟨(R u86 (R u82 Z1114 82) 86),(R (R Z5816 u63 63) u127 127),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨(R u71 Z2021 71),(R Z7734 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3033 57),Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4650 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1132 7),Z5850,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 Z2036 40),(R (R Z7746 u28 28) u52 52),(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z5053 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,Z6782,Z1385,Z1385⟩,(R u108 Z2289 108),Z3415⟩,⟨⟨(R u76 Z574 76),(R (R Z5508 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1650,Z6910,Z1650,Z1650⟩,(R (R Z2586 u18 18) u52 52),Z3644⟩,⟨⟨(R u71 Z740 71),Z5656,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1847,(R Z7276 u52 52),Z1847,Z1847⟩,Z2829,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4727 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1171 71),(R (R Z5872 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7822,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,(R Z6816 u52 52),Z1461,Z1461⟩,(R u62 Z2364 62),Z3456⟩,⟨⟨Z620,Z5538,Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z6993 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2652,Z3696⟩,⟨⟨Z787,(R (R Z5706 u63 63) u127 127),Z787,Z787⟩,⟨(R u109 Z1902 109),(R Z7413 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R Z2875 u127 127),Z4082⟩⟩,⟨⟨⟨Z164,Z4977,Z164,Z164⟩,⟨Z1217,(R Z6721 u28 28),Z1217,Z1217⟩,Z2189,Z3318⟩,⟨⟨(R u65 Z424 65),(R Z5425 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1555,Z6848,Z1555,Z1555⟩,(R Z2423 u45 45),Z3519⟩,⟨⟨Z657,(R (R Z5580 u63 63) u127 127),Z657,Z657⟩,⟨Z1739,(R Z7072 u28 28),Z1739,Z1739⟩,(R (R Z2715 u84 84) u114 114),Z3775⟩,⟨⟨Z926,(R Z5740 u114 114),Z926,Z926⟩,⟨Z1955,(R Z7568 u28 28),Z1955,Z1955⟩,(R Z2928 u104 104),(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u86 Z293 86),Z5008,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z6746 u52 52),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,Z2234,Z3355⟩,⟨⟨(R u76 Z479 76),(R (R Z5463 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1605 u127 127),Z6882,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u108 Z2493 108),Z3596⟩,⟨⟨(R Z703 u94 94),Z5608,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1792,Z7181,Z1792,Z1792⟩,(R Z2770 u125 125),Z3827⟩,⟨⟨(R Z1044 u22 22),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z7650 u28 28) u52 52),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z2962 121),Z4514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4671 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1141 7),(R Z5857 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2044 40),(R (R Z7757 u28 28) u52 52),(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5095 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1390,Z6786,Z1390,Z1390⟩,(R u109 Z2332 109),Z3425⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5521,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1655 u94 94),Z6925,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2635 u52 52),Z3651⟩,⟨⟨(R u71 Z748 71),Z5667,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1854,Z7300,Z1854,Z1854⟩,(R Z2850 u63 63),Z3878⟩⟩,⟨⟨⟨Z88,(R (R (R Z4920 u63 63) u84 84) u127 127),Z88,Z88⟩,⟨Z1182,Z6031,Z1182,Z1182⟩,(R u121 (R u109 Z2126 109) 121),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1484,(R Z6829 u28 28),Z1484,Z1484⟩,(R u126 (R u109 Z2377 109) 126),Z3471⟩,⟨⟨(R u109 Z629 109),Z5544,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1703 65),(R (R Z6999 u28 28) u52 52),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2658,Z3712⟩,⟨⟨(R u76 Z796 76),Z5712,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1909,Z7427,Z1909,Z1909⟩,(R u40 Z2881 40),Z4114⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4989,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1228,(R Z6729 u52 52),Z1228,Z1228⟩,Z2209,Z3322⟩,⟨⟨(R u65 Z431 65),Z5433,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1574,(R Z6854 u52 52),Z1574,Z1574⟩,(R u109 Z2428 109),Z3525⟩,⟨⟨Z675,Z5587,Z675,Z675⟩,⟨(R Z1760 u66 66),Z7121,(R Z1760 u66 66),(R Z1760 u66 66)⟩,Z2719,Z3782⟩,⟨⟨Z940,Z5747,Z940,Z940⟩,⟨Z1960,(R Z7588 u28 28),Z1960,Z1960⟩,(R u57 Z2939 57),(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5016,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1358,(R Z6754 u28 28),Z1358,Z1358⟩,(R u108 (R u76 Z2272 76) 108),Z3373⟩,⟨⟨Z512,Z5470,Z512,Z512⟩,⟨(R (R Z1628 u28 28) u64 64),Z6888,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u57 Z2509 57),Z3613⟩,⟨⟨(R u7 Z710 7),Z5618,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1805,Z7195,Z1805,Z1805⟩,(R u62 Z2780 62),Z3839⟩,⟨⟨(R u86 Z1058 86),Z5786,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u7 Z1993 7),(R (R Z7695 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4691 u63 63) u114 114) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2052 40),Z7769,(R u40 Z2052 40),(R u40 Z2052 40)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z6806,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R (R u109 Z2342 109) u125 125),Z3441⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5529,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u1 Z1663 1),Z6937,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2643,Z3670⟩,⟨⟨Z761,(R Z5687 u114 114),Z761,Z761⟩,⟨(R u108 Z1864 108),(R Z7353 u28 28),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2855,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1199,Z6319,Z1199,Z1199⟩,(R Z2157 u44 44),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z389 1),(R Z5187 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6836,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2386 126),Z3500⟩,⟨⟨(R u109 Z638 109),(R (R Z5550 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1713,Z7019,Z1713,Z1713⟩,Z2662,Z3722⟩,⟨⟨(R u76 Z801 76),(R (R Z5716 u63 63) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1924,(R Z7450 u28 28),Z1924,Z1924⟩,Z2905,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4996 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6735,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u108 Z2217 108),Z3333⟩,⟨⟨(R Z462 u12 12),(R (R Z5442 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1584,Z6860,Z1584,Z1584⟩,(R Z2452 u127 127),Z3550⟩,⟨⟨Z683,Z5596,Z683,Z683⟩,⟨Z1765,Z7145,Z1765,Z1765⟩,Z2744,Z3803⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z5751 u63 63) u127 127),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1972 u104 104),(R Z7594 u28 28),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z2945 57),Z4443⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5028 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,Z6761,Z1369,Z1369⟩,(R u108 (R u76 Z2278 76) 108),Z3380⟩,⟨⟨(R Z518 u12 12),(R Z5488 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6892,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u121 Z2544 121),Z3617⟩,⟨⟨(R u7 Z719 7),(R (R Z5637 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1816,(R Z7248 u28 28),Z1816,Z1816⟩,(R u126 Z2800 126),Z3860⟩,⟨⟨(R u86 Z1105 86),Z5798,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u71 Z2016 71),Z7712,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3021 57),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4718 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z7800,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R Z5141 u84 84),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z6810,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R (R u109 Z2347 109) u125 125),Z3449⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5533,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1680,Z6965,Z1680,Z1680⟩,Z2647,Z3689⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5697 u63 63) u114 114) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1894,Z7370,Z1894,Z1894⟩,Z2864,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4965 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1206 u22 22),Z6715,(R Z1206 u22 22),(R Z1206 u22 22)⟩,(R u108 Z2164 108),(R u126 Z3304 126)⟩,⟨⟨(R u65 Z415 65),Z5419,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1510 62),(R Z6841 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2393 126),Z3506⟩,⟨⟨Z652,Z5568,Z652,Z652⟩,⟨Z1726,Z7046,Z1726,Z1726⟩,Z2697,Z3757⟩,⟨⟨(R u1 Z827 1),Z5734,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u40 Z1936 40),(R Z7466 u52 52),(R u40 Z1936 40),(R u40 Z1936 40)⟩,Z2922,Z4330⟩⟩,⟨⟨⟨(R Z270 u22 22),Z5003,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 Z1277 121),Z6740,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2223 108),Z3341⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5455,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1601 u127 127),Z6866,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R Z2477 u44 44) u64 64),Z3579⟩,⟨⟨Z693,Z5601,Z693,Z693⟩,⟨Z1787,(R Z7172 u52 52),Z1787,Z1787⟩,Z2764,Z3821⟩,⟨⟨Z976,Z5772,Z976,Z976⟩,⟨(R Z1976 u104 104),Z7612,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2955 121),Z4470⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5042 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1376,Z6771,Z1376,Z1376⟩,(R u108 (R u76 Z2284 76) 108),Z3386⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1640,Z6898,Z1640,Z1640⟩,Z2566,Z3627⟩,⟨⟨(R u7 Z725 7),(R (R Z5649 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z7258,Z1822,Z1822⟩,(R u126 (R u86 Z2813 86) 126),Z3864⟩,⟨⟨(R u86 (R u82 Z1115 82) 86),(R Z5839 u114 114),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R u71 Z2022 71),(R Z7738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3034 57),Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4662,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1135 7),(R (R Z5851 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 Z2038 40),(R Z7748 u28 28),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z5055 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,(R Z6783 u28 28),Z1386,Z1386⟩,(R u109 Z2323 109),Z3417⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5509,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1651,Z6920,Z1651,Z1651⟩,Z2613,Z3645⟩,⟨⟨(R u71 Z742 71),Z5661,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1848,Z7294,Z1848,Z1848⟩,Z2832,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4730 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),Z6001,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7830 u52 52),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z362 71),(R Z5155 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1469,Z6817,Z1469,Z1469⟩,(R u62 Z2365 62),Z3458⟩,⟨⟨(R Z621 u45 45),Z5539,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1698 65),(R Z6994 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2655,Z3707⟩,⟨⟨Z788,(R (R Z5707 u63 63) u127 127),Z788,Z788⟩,⟨Z1903,Z7416,Z1903,Z1903⟩,(R Z2876 u127 127),Z4086⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4978 u63 63) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u86 Z1222 86),Z6723,(R u86 Z1222 86),(R u86 Z1222 86)⟩,Z2204,Z3319⟩,⟨⟨(R u65 Z427 65),(R (R Z5430 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,Z6849,Z1558,Z1558⟩,(R (R Z2425 u45 45) u63 63),Z3521⟩,⟨⟨Z663,(R (R Z5583 u63 63) u127 127),Z663,Z663⟩,⟨Z1740,Z7073,Z1740,Z1740⟩,(R (R Z2716 u84 84) u114 114),Z3776⟩,⟨⟨Z928,(R Z5741 u114 114),Z928,Z928⟩,⟨Z1956,Z7571,Z1956,Z1956⟩,(R Z2929 u104 104),Z4374⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z5011 u63 63) u127 127),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6747,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u108 Z2269 108),Z3357⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5466,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1606,Z6884,Z1606,Z1606⟩,(R u108 Z2499 108),Z3606⟩,⟨⟨(R Z704 u94 94),Z5610,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1794,Z7189,Z1794,Z1794⟩,Z2772,Z3829⟩,⟨⟨(R Z1046 u22 22),Z5779,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z7667,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2963 121),(R Z4530 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4682 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1143 7),(R Z5858 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2047 40),(R Z7758 u28 28),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨Z334,(R Z5100 u84 84),Z334,Z334⟩,⟨Z1391,Z6787,Z1391,Z1391⟩,(R u109 Z2334 109),Z3427⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5526 u114 114),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1656 u94 94),Z6926,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R Z2637 u52 52),Z3661⟩,⟨⟨(R u71 Z749 71),Z5670,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u108 Z1858 108),(R Z7322 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2851 u63 63),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1187,Z6073,Z1187,Z1187⟩,(R u121 (R u109 Z2128 109) 121),(R u126 Z3201 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5179 u84 84) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1485,Z6830,Z1485,Z1485⟩,(R u126 (R u109 Z2380 109) 126),Z3472⟩,⟨⟨Z631,(R Z5545 u114 114),Z631,Z631⟩,⟨(R u65 Z1704 65),Z7002,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2659,Z3713⟩,⟨⟨(R u76 Z797 76),Z5713,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u109 Z1911 109),(R Z7434 u28 28),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u40 Z2888 40),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4990 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1233 u84 84),Z6730,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R Z2210 u44 44),Z3324⟩,⟨⟨Z436,Z5434,Z436,Z436⟩,⟨Z1580,Z6855,Z1580,Z1580⟩,(R u109 Z2429 109),Z3545⟩,⟨⟨Z676,Z5588,Z676,Z676⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7130 u28 28),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,Z2726,Z3784⟩,⟨⟨Z942,Z5748,Z942,Z942⟩,⟨Z1968,(R Z7589 u28 28),Z1968,Z1968⟩,(R u57 Z2940 57),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5017,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1361,Z6755,Z1361,Z1361⟩,(R u108 Z2273 108),Z3375⟩,⟨⟨(R Z514 u12 12),(R (R Z5472 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6889,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u57 Z2512 57),Z3614⟩,⟨⟨(R u7 Z713 7),(R (R Z5624 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1813,(R Z7217 u28 28),Z1813,Z1813⟩,(R u62 Z2783 62),Z3854⟩,⟨⟨Z1064,(R (R Z5787 u63 63) u127 127),Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z7698,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4706 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5862 u63 63) u114 114) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2053 40),(R Z7774 u52 52),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z3115⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5136 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u90 Z1424 90),Z6807,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R u109 Z2344 109) u125 125),Z3443⟩,⟨⟨(R u76 Z589 76),Z5530,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u1 Z1666 1),Z6939,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2644,Z3671⟩,⟨⟨Z774,Z5691,Z774,Z774⟩,⟨(R Z1867 u104 104),(R Z7355 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2857,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4957,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1200,(R Z6409 u28 28),Z1200,Z1200⟩,(R Z2159 u44 44),(R u126 Z3301 126)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6838,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2388 126),Z3501⟩,⟨⟨(R u109 Z641 109),(R Z5553 u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1714,(R Z7020 u52 52),Z1714,Z1714⟩,Z2663,Z3750⟩,⟨⟨(R u76 Z803 76),(R Z5719 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u40 Z1925 40),(R (R Z7451 u28 28) u52 52),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2909,(R Z4182 u84 84)⟩⟩,⟨⟨⟨Z247,Z4998,Z247,Z247⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6737,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u108 Z2220 108),Z3335⟩,⟨⟨(R (R Z463 u12 12) u26 26),(R Z5448 u114 114),(R (R Z463 u12 12) u26 26),(R (R Z463 u12 12) u26 26)⟩,⟨Z1590,(R Z6861 u52 52),Z1590,Z1590⟩,Z2454,Z3572⟩,⟨⟨Z687,(R (R Z5597 u63 63) u127 127),Z687,Z687⟩,⟨Z1767,Z7155,Z1767,Z1767⟩,Z2757,Z3805⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5752 u63 63) u127 127),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1973 u104 104),(R (R Z7595 u28 28) u52 52),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2946 57),Z4462⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5036 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z6762 u52 52),Z1372,Z1372⟩,(R u108 Z2279 108),Z3382⟩,⟨⟨Z519,Z5490,Z519,Z519⟩,⟨Z1637,Z6893,Z1637,Z1637⟩,(R u121 Z2547 121),Z3618⟩,⟨⟨(R u7 Z720 7),(R Z5639 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,(R Z7250 u28 28),Z1817,Z1817⟩,(R u126 Z2806 126),Z3861⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u71 Z2018 71),Z7715,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57),(R (R Z4586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R Z4719 u63 63) u127 127),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u71 Z1165 71),Z5869,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R Z7801 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z342 7),(R (R Z5142 u84 84) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1433 90),Z6811,(R u90 Z1433 90),(R u90 Z1433 90)⟩,Z2348,Z3451⟩,⟨⟨(R u76 Z593 76),Z5535,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1689 65),Z6975,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2648,Z3690⟩,⟨⟨Z782,(R (R Z5701 u63 63) u127 127),Z782,Z782⟩,⟨(R Z1897 u45 45),Z7377,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R Z2872 u127 127),Z3947⟩⟩,⟨⟨⟨Z141,Z4967,Z141,Z141⟩,⟨Z1207,Z6716,Z1207,Z1207⟩,(R u108 Z2173 108),(R u126 Z3305 126)⟩,⟨⟨(R u65 Z418 65),Z5420,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1516 62),(R Z6842 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u126 Z2394 126),Z3509⟩,⟨⟨Z653,(R (R Z5571 u63 63) u127 127),Z653,Z653⟩,⟨Z1729,(R Z7058 u28 28),Z1729,Z1729⟩,Z2698,Z3760⟩,⟨⟨Z917,Z5736,Z917,Z917⟩,⟨(R u40 Z1937 40),Z7471,(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z2925 u104 104),Z4334⟩⟩,⟨⟨⟨(R Z271 u22 22),Z5005,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u121 Z1280 121),Z6741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2224 108),Z3351⟩,⟨⟨(R u76 Z470 76),Z5457,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1602 u127 127),(R Z6867 u52 52),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u108 Z2481 108),Z3589⟩,⟨⟨Z696,Z5604,Z696,Z696⟩,⟨Z1788,Z7173,Z1788,Z1788⟩,(R Z2766 u125 125),Z3823⟩,⟨⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5773 u63 63) u127 127),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨Z1977,Z7615,Z1977,Z1977⟩,(R u121 Z2956 121),Z4477⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5043 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1378,Z6772,Z1378,Z1378⟩,(R u108 (R u76 Z2286 76) 108),Z3388⟩,⟨⟨Z535,(R (R Z5502 u63 63) u127 127),Z535,Z535⟩,⟨Z1641,(R Z6899 u52 52),Z1641,Z1641⟩,(R Z2581 u52 52),Z3633⟩,⟨⟨(R u71 Z733 71),(R (R Z5651 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u40 Z1825 40),Z7265,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u126 (R u86 Z2818 86) 126),Z3866⟩,⟨⟨(R u86 (R u82 Z1121 82) 86),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R u71 Z2023 71),(R (R Z7739 u28 28) u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3046 121),Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25942 ok25942)
