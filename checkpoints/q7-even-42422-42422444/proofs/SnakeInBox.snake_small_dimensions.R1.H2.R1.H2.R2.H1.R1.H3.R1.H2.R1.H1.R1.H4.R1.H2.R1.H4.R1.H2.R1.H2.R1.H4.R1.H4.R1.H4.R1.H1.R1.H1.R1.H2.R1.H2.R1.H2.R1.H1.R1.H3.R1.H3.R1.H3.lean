import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s15662 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 6272640657369000624136) (lf 155659) (lf 155659)) (lf 12953518256) (lf 3440993) (lf 1116978477548699676)) (node (node (lf 11678072966) (lf 1044923084412551188) (lf 11678072966) (lf 11678072966)) (lf 6107603027) (lf 126452897726488) (lf 9150422830154240180278)) (node (node (lf 1573025) (lf 1044926384021225508) (lf 1573025) (lf 1573025)) (lf 136904835899593) (lf 109960491647048) (lf 9150620990736868098106)) (node (lf 7583834161) (lf 1007677) (lf 900822184887795736) (lf 1117018059967332436))) (node (node (node (lf 1597603) (lf 1044942874816839688) (lf 1597603) (lf 1597603)) (lf 125907571875973) (lf 3441003) (lf 102260219002920)) (node (node (lf 10537312389) (lf 101166210138134) (lf 10537312389) (lf 10537312389)) (lf 6510321693) (lf 100064886702120) (lf 1116992771199811638)) (node (node (lf 15369281699) (lf 1044928583178731558) (lf 15369281699) (lf 15369281699)) (lf 1974503) (lf 131950455947348) (lf 1116998268757901376)) (node (lf 12416606357) (lf 3227925) (lf 1035937872303685656) (lf 1117018059967332448))) (node (node (node (lf 73735) (lf 6493947545257412608012) (lf 73735) (lf 73735)) (lf 15638077641) (lf 3408249) (lf 1116998268757737512)) (node (node (lf 837755303000948874) (lf 6272631660065350516762) (lf 837755303000948874) (lf 837755303000948874)) (lf 15369789635) (lf 100064618512438) (lf 864793389479493690)) (node (node (lf 1333091880732508168) (lf 127555698245674) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 132507057660081) (lf 128652189450336) (lf 109957605916744)) (node (lf 12282380454) (lf 3457321) (lf 837755296490520604) (lf 792724801734443046))) (node (node (node (lf 106507) (lf 909828289194442764) (lf 106507) (lf 106507)) (lf 1495245659191197764) (lf 85771235328007) (lf 128649974775848)) (node (node (lf 990879889489084556) (lf 1044926383752790048) (lf 990879889489084556) (lf 990879889489084556)) (lf 1062977070778040484) (lf 102263641866298) (lf 1080966172667183162)) (node (node (lf 3288637453) (lf 936859785516154954) (lf 3288637453) (lf 3288637453)) (lf 958565) (lf 1053928081825431576) (lf 8634103157169387765832)) (node (lf 12550750362) (lf 3522881) (lf 8486340029205837201436) (lf 693629111150755848)))) (node (node (node (node (lf 1106053) (lf 1044926382142177288) (lf 1106053) (lf 1106053)) (lf 15235326147) (lf 3375461) (lf 9150620974244193681436)) (node (node (lf 2214731785) (lf 936849887495585812) (lf 2214731785) (lf 2214731785)) (lf 2040009) (lf 85771235426332) (lf 8633941017687197483062)) (node (node (lf 11476967587) (lf 1044928583044513828) (lf 11476967587) (lf 11476967587)) (lf 1117024664621465800) (lf 1026930675532202056) (lf 900825484228100160)) (node (lf 16107577518) (lf 1933532) (lf 1026922976333217816) (lf 1117021358502264916))) (node (node (node (lf 4630585349) (lf 5682263784414951669772) (lf 4630585349) (lf 4630585349)) (lf 125357547602052) (lf 3375473) (lf 1035930175722176552)) (node (node (lf 84022336846697872777953286) (lf 127555160375318) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1810588) (lf 9060384808) (lf 1080963973644025910)) (node (node (lf 30239724216359) (lf 101166210334758) (lf 30239724216359) (lf 30239724216359)) (lf 1892527) (lf 9328918618) (lf 1053947873035288640)) (node (lf 12349489300) (lf 3227927) (lf 136347495596056) (lf 1117021358502264928))) (node (node (node (lf 1122439) (lf 6272631652368769122316) (lf 1122439) (lf 1122439)) (lf 1663051) (lf 3506553) (lf 1026930672914726952)) (node (node (lf 18143888236557) (lf 6272640667264605274138) (lf 18143888236557) (lf 18143888236557)) (lf 15772442819) (lf 100064618610742) (lf 8855301948771138011194)) (node (node (lf 129205167022243) (lf 101166881488944) (lf 129205167022243) (lf 129205167022243)) (lf 958563) (lf 1035953267681312868) (lf 1080973869248577608)) (node (lf 16711688377) (lf 3522861) (lf 1116978477548240924) (lf 96764875489328))) (node (node (node (lf 1269899) (lf 127552744570892) (lf 1269899) (lf 1269899)) (lf 53331750412361) (lf 9060024344) (lf 1080989262411497512)) (node (node (lf 4228128799) (lf 1044931881311010848) (lf 4228128799) (lf 4228128799)) (lf 1892455) (lf 1053944576715079738) (lf 1053944574500356154)) (node (node (lf 4228243499) (lf 127557308121158) (lf 4228243499) (lf 4228243499)) (lf 7986798647) (lf 5637472280) (lf 9150639012831959007304)) (node (lf 4094124061) (lf 3457357) (lf 8486367050803601473564) (lf 127552475807752)))) (node (node (node (node (lf 1597573) (lf 828759097586614280) (lf 1597573) (lf 1597573)) (lf 4899512387) (lf 3506533) (lf 100061195714600)) (node (node (lf 10403094675) (lf 720660604922314774) (lf 10403094675) (lf 10403094675)) (lf 12765696388745191309338) (lf 85771235786780) (lf 900819987072614454)) (node (node (lf 12013854883) (lf 1044931881579446308) (lf 12013854883) (lf 12013854883)) (lf 13355992207350703931434) (lf 1117002668079775816) (lf 8633977051981774651456)) (node (lf 1499315) (lf 3514795) (lf 900825483422728216) (lf 136347495694426))) (node (node (node (lf 11074084997) (lf 7674512144379207122956) (lf 11074084997) (lf 11074084997)) (lf 1646665) (lf 3482023) (lf 900825483422728232)) (node (node (lf 18143619768329) (lf 114361557975062) (lf 18143619768329) (lf 18143619768329)) (lf 1585320401323032608) (lf 9328918568) (lf 8855464076158700388406)) (node (node (lf 1035923583015338118) (lf 936849888703545382) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 24696987696) (lf 131950455947354) (lf 8855464081656258527296)) (node (lf 1499191) (lf 3195163) (lf 128649974775832) (lf 8855491123045232099428))) (node (node (node (lf 40134926082057) (lf 6272640659568023879692) (lf 40134926082057) (lf 40134926082057)) (lf 13624688778) (lf 3375485) (lf 125351037141032)) (node (node (lf 88521223397525) (lf 765696603209416730) (lf 88521223397525) (lf 88521223397525)) (lf 1603345245797105732) (lf 1035927978913873974) (lf 900822186498523194)) (node (node (lf 1053944578863022218) (lf 127555160555568) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1007715) (lf 1080990363466727526) (lf 1035937872303833160)) (node (lf 33539064422427) (lf 3359035) (lf 8412535038512355262492) (lf 114361558327376))) (node (node (node (lf 106501) (lf 5903651739295679725588) (lf 106501) (lf 106501)) (lf 7584096337) (lf 105562176487448) (lf 1117024657037197352)) (node (node (lf 35736342732825) (lf 936849888300892192) (lf 35736342732825) (lf 35736342732825)) (lf 127558852821158) (lf 105562176651328) (lf 1035930175722487866)) (node (lf 1450159) (lf 206716307161204) (lf 131948911853592) (lf 131948912263252)) (node (lf 35738356244535) (lf 3473749) (lf 8633977032190565351452) (lf 6272613635771236352008)))) (node (node (node (node (lf 1335435) (lf 101164197134344) (lf 1335435) (lf 1335435)) (lf 55531042054213) (lf 3424615) (lf 1053942375476805672)) (node (node (lf 1220629) (lf 101165807435798) (lf 1220629) (lf 1220629)) (lf 761947) (lf 1053928084040663068) (lf 1035927976699134006)) (node (node (lf 1351717) (lf 6494019617145101828134) (lf 1351717) (lf 1351717)) (lf 15906726117) (lf 9328918612) (lf 1026926274868314176)) (node (lf 12550856883) (lf 3211535) (lf 1116998268757737496) (lf 1117021358502264922))) (node (node (node (lf 11074183301) (lf 936825693675896844) (lf 11074183301) (lf 11074183301)) (lf 44535120437257) (lf 3424627) (lf 1026926274868150312)) (node (node (lf 50031738724379) (lf 936859778536783894) (lf 50031738724379) (lf 50031738724379)) (lf 6778806339) (lf 136348502523944) (lf 9150639002936354357302)) (node (node (lf 22542605918217) (lf 828759099868315690) (lf 22542605918217) (lf 22542605918217)) (lf 16175145169) (lf 125353386082400) (lf 9150620994035402981440)) (node (lf 101167352135846) (lf 3227943) (lf 1117018059967332376) (lf 9150666050922397696102))) (node (node (node (lf 109960357789828) (lf 1044928581433901068) (lf 109960357789828) (lf 109960357789828)) (lf 5436432397) (lf 3473789) (lf 131948912263208)) (node (node (lf 88521223348365) (lf 936849887898239002) (lf 88521223348365) (lf 88521223348365)) (lf 128108474425509) (lf 1116992772475125814) (lf 9150485882748046737466)) (node (node (lf 4093992997) (lf 909834889216999492) (lf 4093992997) (lf 4093992997)) (lf 111830139851395718072385586) (lf 1117024658043895920) (lf 1026930672914923592)) (node (lf 94905178115550791936065562) (lf 3375425) (lf 837755298235498524) (lf 7674476113383164837896))) (node (node (node (lf 10470137994) (lf 6493974571253223391252) (lf 10470137994) (lf 10470137994)) (lf 16107839688) (lf 9328869400) (lf 837769592691966006)) (node (node (lf 87045020344130017658339344) (lf 6272640672762163413028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 136905372803303) (lf 1116998270033264704) (lf 8855464078357723643962)) (node (lf 1450033) (lf 1007723) (lf 100062001020952) (lf 128649974775892)) (node (lf 1441187619047702560) (lf 3391835) (lf 1116978477548650524) (lf 1044923083607244808))))) (node (node (node (node (node (lf 286731) (lf 828753600028393480) (lf 286731) (lf 286731)) (lf 12953452704) (lf 3473761) (lf 8855464061865049227292)) (node (node (lf 1140957193) (lf 828753600833699860) (lf 1140957193) (lf 1140957193)) (lf 12544308438262509879364) (lf 128652189450264) (lf 864791189650931766)) (node (node (lf 12886220956) (lf 6494019616045590200356) (lf 12886220956) (lf 12886220956)) (lf 136905372803273) (lf 109960223260744) (lf 8855491099955487916090)) (node (lf 62126769446953) (lf 761917) (lf 102260219002904) (lf 1080990361923141716))) (node (node (node (lf 7158066364012550996100) (lf 127552476200968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 125357748953282) (lf 3457387) (lf 102260621656104)) (node (node (lf 85771907383428) (lf 936839987327189014) (lf 85771907383428) (lf 85771907383428)) (lf 761941) (lf 102263909990440) (lf 1026920777310273590)) (node (node (lf 15369281669) (lf 828759099599880230) (lf 15369281669) (lf 15369281669)) (lf 1974447) (lf 136348502523988) (lf 1116998268757950528)) (node (lf 12013838485) (lf 3277077) (lf 1053952271081603096) (lf 1080990361923141728))) (node (node (node (lf 188423) (lf 828747003226963980) (lf 188423) (lf 188423)) (lf 14027399305) (lf 3424633) (lf 109956800512040)) (node (node (lf 102264984453258) (lf 6493992588950267789338) (lf 102264984453258) (lf 102264984453258)) (lf 15369789603) (lf 100064886947894) (lf 8412580091001303466042)) (node (node (lf 1333091880732491784) (lf 909820588183765034) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 132506789224625) (lf 131950455947360) (lf 1026930672914825288)) (node (lf 12953526455) (lf 3522857) (lf 864776894657396764) (lf 936839990213214246))) (node (node (node (lf 221195) (lf 936849886958714892) (lf 221195) (lf 221195)) (lf 1495245659191148556) (lf 109960223064075) (lf 131948912312360)) (node (node (lf 990878240020267148) (lf 6494019613846566944800) (lf 990878240020267148) (lf 990878240020267148)) (lf 1044961022799544484) (lf 102263910301754) (lf 1116994970223018042)) (node (node (lf 1351112876781551652) (lf 127557308973136) (lf 1351112876781551652) (lf 1351112876781551652)) (lf 958549) (lf 1080949679992307736) (lf 8855464086054305038408)) (node (lf 102816283967642) (lf 3547567) (lf 8633913981795782049820) (lf 765686706262425608)))) (node (node (node (node (lf 1138821) (lf 6494019600652427411464) (lf 1138821) (lf 1138821)) (lf 15235375299) (lf 3391845) (lf 9150638988642703196188)) (node (node (lf 5435957257) (lf 7453367392674450538516) (lf 5435957257) (lf 5435957257)) (lf 2031816) (lf 819740903416971292) (lf 8855301946572114755638)) (node (node (lf 12013838499) (lf 828759099465662500) (lf 12013838499) (lf 12013838499)) (lf 1925227) (lf 1035937874518523976) (lf 900825484630753344)) (node (lf 131954281685166) (lf 3162371) (lf 1053944574500093976) (lf 1117024657037197396))) (node (node (node (lf 1409392645) (lf 6272559594774731063308) (lf 1409392645) (lf 1409392645)) (lf 125357748953220) (lf 3408241) (lf 1053944574500093992)) (node (node (lf 10256632915856606773254) (lf 12348538902) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 53332555735073) (lf 9060433960) (lf 1116992771199860790)) (node (node (lf 56628540153895) (lf 882806693175001126) (lf 56628540153895) (lf 56628540153895)) (lf 131957100691630) (lf 125353654517850) (lf 1080969471202164800)) (node (lf 101167016476820) (lf 3277079) (lf 6443188248) (lf 1117024657037197408))) (node (node (node (lf 1368199) (lf 6493992581253686394892) (lf 1368199) (lf 1368199)) (lf 7181295691) (lf 3539321) (lf 1053952271081603112)) (node (node (lf 15944730714125) (lf 828753601236353050) (lf 15944730714125) (lf 15944730714125)) (lf 15772442787) (lf 100064887046198) (lf 9150449853951027707962)) (node (node (lf 837765199679471754) (lf 936849889374634032) (lf 837765199679471754) (lf 837765199679471754)) (lf 1007735) (lf 1053967666459263076) (lf 1117002666804412488)) (node (lf 136352328261814) (lf 3359031) (lf 6863008536317934354460) (lf 127555160940592))) (node (node (node (lf 1400971) (lf 792714901499068436) (lf 1400971) (lf 1400971)) (lf 62128917192783) (lf 9328459800) (lf 1117018059967332392)) (node (node (lf 4228112411) (lf 101165807681568) (lf 4228112411) (lf 4228112411)) (lf 56631493189671) (lf 1080966174479351866) (lf 1080966172667232314)) (node (lf 4228243495) (lf 2039929) (lf 6040125464) (lf 6443188308)) (node (lf 532541) (lf 3375445) (lf 8633941003393546321948) (lf 5903651732698609958920)))) (node (node (node (node (lf 1204359) (lf 1044931879700398088) (lf 1204359) (lf 1204359)) (lf 55531042021443) (lf 3539301) (lf 100062001020968)) (node (node (lf 12013707411) (lf 738675003700232214) (lf 12013707411) (lf 12013707411)) (lf 1810525) (lf 85771235835932) (lf 8633977046484216512566)) (node (node (lf 15235080355) (lf 882806693040783396) (lf 15235080355) (lf 15235080355)) (lf 15772442795) (lf 9060434004) (lf 8855337980866691924032)) (node (lf 1532083) (lf 3383707) (lf 105559559241752) (lf 1080989262411497562))) (node (node (node (lf 13221568645) (lf 693631310174011404) (lf 13221568645) (lf 13221568645)) (lf 44535120453701) (lf 3506545) (lf 105558753935400)) (node (node (lf 18143619751945) (lf 909834881834975254) (lf 18143619751945) (lf 18143619751945)) (lf 1859683) (lf 125353386082344) (lf 9150611981338590085174)) (node (node (lf 1035927981061849222) (lf 127555698212902) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 202317723467824) (lf 131950724382810) (lf 9150611986836148224064)) (node (lf 34638307581975) (lf 3440925) (lf 131948912312344) (lf 9150639028225121796196))) (node (node (node (lf 79791760533807327459983364) (lf 828753600296828940) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15705137290) (lf 3391869) (lf 131948912214056)) (node (node (lf 88521223397517) (lf 7453250302382673575962) (lf 88521223397517) (lf 88521223397517)) (lf 1603345245797105700) (lf 1053942377691824182) (lf 8412616119798322495546)) (node (node (lf 3288686629) (lf 1044949474571059248) (lf 3288686629) (lf 3288686629)) (lf 1007699) (lf 1117019160485757030) (lf 1053952271081750600)) (node (lf 34638576050203) (lf 3391803) (lf 8855256896282189807644) (lf 6272523563778688778248))) (node (node (node (lf 237581) (lf 6272586620770541846548) (lf 237581) (lf 237581)) (lf 62128917192777) (lf 109960223064088) (lf 7084387493895012302902)) (node (node (lf 53328528777241) (lf 1044942876427452448) (lf 53328528777241) (lf 53328528777241)) (lf 132506789404901) (lf 105562176700480) (lf 1053944574500405306)) (node (lf 11745452199) (lf 25233924212) (lf 136347495235608) (lf 136347495645268)) (node (lf 1581121) (lf 3490133) (lf 85768350105628) (lf 6493974564656153624584)))) (node (node (node (node (lf 1597579) (lf 936849886690279432) (lf 1597579) (lf 1597579)) (lf 6778691653) (lf 3457383) (lf 1080963973643681832)) (node (node (lf 46731190542357) (lf 882793492458504214) (lf 46731190542357) (lf 46731190542357)) (lf 6241869853) (lf 1080949681804935196) (lf 1053942375477051446)) (node (node (lf 55528088969251) (lf 828755801064947750) (lf 55528088969251) (lf 55528088969251)) (lf 16175177957) (lf 126452897726548) (lf 1035933474257272896)) (node (lf 12282388643) (lf 3244303) (lf 109956800512024) (lf 1117024657037197402))) (node (node (node (lf 13221666949) (lf 6051225687487578062860) (lf 13221666949) (lf 13221666949)) (lf 14027399365) (lf 3506547) (lf 1035933474257109032)) (node (node (lf 85231410240267290920763402) (lf 6272613645666841002010) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7181492323) (lf 136348770959400) (lf 9150666024534118629430)) (node (node (lf 26940786663433) (lf 1044931881982099498) (lf 26940786663433) (lf 26940786663433)) (lf 16175145137) (lf 125353654517856) (lf 9150639008433912496192)) (node (lf 12349530290) (lf 3260711) (lf 1117019159478976536) (lf 9150666053121420951658))) (node (node (node (lf 109960357789828) (lf 792710504392294412) (lf 109960357789828) (lf 109960357789828)) (lf 5033730061) (lf 3506557) (lf 136347495645224)) (node (node (lf 121506840682637) (lf 6272631663363885400096) (lf 121506840682637) (lf 121506840682637)) (lf 125909316706469) (lf 900822189384204346) (lf 102260621869114)) (node (node (lf 2885984269) (lf 936856486981271620) (lf 2885984269) (lf 2885984269)) (lf 1859763) (lf 1117024658312331376) (lf 1053952271081799752)) (node (lf 102816351084699) (lf 3408193) (lf 837755298638151708) (lf 6493920521460625080328))) (node (node (node (lf 81605370723245044590002182) (lf 828750302298767380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1966289) (lf 9060483096) (lf 8412553067204515938358)) (node (node (lf 87046200935750735069642768) (lf 6494001601647080685604) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 136904835915977) (lf 109960223162440) (lf 9150611983537613340730)) (node (lf 62125695688745) (lf 1007707) (lf 1053942375476805656) (lf 131948912312404)) (node (lf 11806208975238779502624) (lf 3473755) (lf 1035913683048071196) (lf 6272631650169745866760))))) (node (node (node (node (node (lf 286739) (lf 747672309632122888) (lf 286739) (lf 286739)) (lf 4765294659) (lf 3490145) (lf 9150611967044938924060)) (node (node (lf 2214731789) (lf 1044926382947483668) (lf 2214731789) (lf 2214731789)) (lf 12544308438262509879316) (lf 131950455947288) (lf 864791190456238134)) (node (node (lf 2886000675) (lf 765702100767555620) (lf 2886000675) (lf 2886000675)) (lf 1117024664621465828) (lf 109960491696200) (lf 9150639005135377612858)) (node (lf 62125695639569) (lf 1711434936395464764) (lf 102260621656088) (lf 1117019159478976596))) (node (node (node (lf 872488965) (lf 7674755336560062316552) (lf 872488965) (lf 872488965)) (lf 109964384813188) (lf 3539307) (lf 102261024309288)) (node (node (lf 30238247673875) (lf 909820588183601174) (lf 30238247673875) (lf 30238247673875)) (lf 6241820701) (lf 105562176487464) (lf 1035927976699232310)) (node (node (lf 125355399856260) (lf 792724798580326438) (lf 125355399856260) (lf 125355399856260)) (lf 1925351) (lf 136348770959444) (lf 1026926274868412480)) (node (lf 12416491669) (lf 3162391) (lf 1080973869248479256) (lf 1117019159478976608))) (node (node (node (lf 319495) (lf 693631312589963276) (lf 319495) (lf 319495)) (lf 15638012041) (lf 3449251) (lf 109957203165224)) (node (node (lf 1286173) (lf 738675005445144602) (lf 1286173) (lf 1286173)) (lf 15772475619) (lf 100064618561590) (lf 8486367067296275890234)) (node (node (lf 1400875) (lf 101166881423408) (lf 1400875) (lf 1400875)) (lf 1085497268139327664) (lf 136348502524000) (lf 1035937872303784008)) (node (lf 16711622839) (lf 3391789) (lf 85768349745180) (lf 101166881873968))) (node (node (node (lf 352267) (lf 127555697999884) (lf 352267) (lf 352267)) (lf 5436465223) (lf 9060483083) (lf 136347495694376)) (node (node (lf 990879889489035404) (lf 828755800662294560) (lf 990879889489035404) (lf 990879889489035404)) (lf 1062975421309026468) (lf 1026922978950807610) (lf 102261024571450)) (node (node (lf 1351112876781551628) (lf 127556502732868) (lf 1351112876781551628) (lf 1351112876781551628)) (lf 8121147495) (lf 105557411561496) (lf 9150611991234194735176)) (node (lf 4362575931) (lf 3162439) (lf 8855274910680699322396) (lf 792708304429301768)))) (node (node (node (node (lf 1204357) (lf 765686707604766728) (lf 1204357) (lf 1204357)) (lf 124258371535043) (lf 3424613) (lf 9150666010240467468316)) (node (node (lf 1543675923) (lf 7674728321559367811092) (lf 1543675923) (lf 1543675923)) (lf 12765696388745191374922) (lf 837755301926486044) (lf 9150449851752004452406)) (node (node (lf 15235063971) (lf 792723698531827748) (lf 15235063971) (lf 15235063971)) (lf 1630370142498865226) (lf 1053952273296474184) (lf 900825485033406528)) (node (lf 16107700401) (lf 3195139) (lf 1080966172666970136) (lf 125351037239386))) (node (node (node (lf 9463472261) (lf 7231790286609372577804) (lf 9463472261) (lf 9463472261)) (lf 12027628456416746422278) (lf 3441009) (lf 1080966172666970152)) (node (node (lf 18143619768341) (lf 107764488110102) (lf 18143619768341) (lf 18143619768341)) (lf 193520556802128) (lf 9328869416) (lf 8486529194683838267446)) (node (node (lf 88859811120685952352403462) (lf 101166210400294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1974385) (lf 126452897726554) (lf 1116998268757999680)) (node (lf 11946721428) (lf 3522841) (lf 125351037239320) (lf 8855473108646722584676))) (node (node (node (lf 1122313) (lf 738667308863750156) (lf 1122313) (lf 1122313)) (lf 7181262915) (lf 3187075) (lf 1080973869248479272)) (node (node (lf 18143888187405) (lf 1044926383350136858) (lf 18143888187405) (lf 18143888187405)) (lf 8634112179769926238370) (lf 1026920779659116598) (lf 900822185693216826)) (node (node (lf 1053937981793255562) (lf 127555698294832) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 974947) (lf 1117018060974129252) (lf 109957605965896)) (node (lf 1531963) (lf 3408183) (lf 819740899725983772) (lf 127555160989744))) (node (node (node (lf 1663115) (lf 101165002047508) (lf 1663115) (lf 1663115)) (lf 6510223433) (lf 100064618266648) (lf 1117019159478976552)) (node (node (lf 4228112407) (lf 101165807747104) (lf 4228112407) (lf 4228112407)) (lf 1612353544697692198) (lf 1116994971498381370) (lf 1116994970223067194)) (node (lf 11879702699) (lf 206716307161204) (lf 6442778648) (lf 125351037190228)) (node (lf 4362575901) (lf 3391829) (lf 8855301932278463594524) (lf 6272586614173472079880)))) (node (node (node (node (lf 1597575) (lf 101164197068808) (lf 1597575) (lf 1597575)) (lf 5704851525) (lf 3359079) (lf 1026920777309929512)) (node (node (lf 12013756563) (lf 765696601867108374) (lf 12013756563) (lf 12013756563)) (lf 6510321755) (lf 85771235885084) (lf 100062001266742)) (node (node (lf 12013887651) (lf 127554355183652) (lf 12013887651) (lf 12013887651)) (lf 1062978719843958954) (lf 9328869460) (lf 9150485886046581620800)) (node (lf 1466531) (lf 3178761) (lf 1053947873035026456) (lf 1117018059967332442))) (node (node (node (lf 11074117765) (lf 882782497342144524) (lf 11074117765) (lf 11074117765)) (lf 40136939708425) (lf 3539313) (lf 105559156588584)) (node (node (lf 1261025489527668744) (lf 936856480001851414) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 6913040483) (lf 128652189450280) (lf 8855473083357955145782)) (node (node (lf 1035927981531652230) (lf 1044942876830105638) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 202317723467824) (lf 136348502523994) (lf 8634112159970596012096)) (node (lf 11437512784544503578662) (lf 3211553) (lf 136347495694360) (lf 9150666049822886068324))) (node (node (node (lf 9195012228) (lf 7453232280287582666764) (lf 9195012228) (lf 9195012228)) (lf 128656485138570) (lf 3416479) (lf 136347495596072)) (node (node (lf 86322065875085) (lf 7674611231267590848538) (lf 86322065875085) (lf 86322065875085)) (lf 13134604253569890156580) (lf 1080963975187660854) (lf 8486403096093294919738)) (node (node (lf 4094042155) (lf 114361557975102) (lf 4094042155) (lf 4094042155)) (lf 811091) (lf 1117021359509012586) (lf 1080973869248626760)) (node (lf 94905178124558541550665770) (lf 3440955) (lf 9150404801462079504412) (lf 7231754255613330292744))) (node (node (node (lf 85771370446980) (lf 828747003763834900) (lf 85771370446980) (lf 85771370446980)) (lf 53331750363153) (lf 9060384792) (lf 837769591886659638)) (node (node (lf 53330676293661) (lf 127554086813728) (lf 53330676293661) (lf 53330676293661)) (lf 136904835916005) (lf 105562176749632) (lf 1080966172667281466)) (node (lf 1433771) (lf 16712016057) (lf 900819985864507416) (lf 125351037239380)) (node (lf 35738356162593) (lf 3539285) (lf 1080949679992766492) (lf 828750301493461000)))) (node (node (node (node (lf 1335443) (lf 7453367386077380771848) (lf 1335443) (lf 1335443)) (lf 55531042021381) (lf 3359083) (lf 1116992771199516712)) (node (node (lf 10182728842672787832836) (lf 127554086502422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 6510321749) (lf 1116978478823964700) (lf 1080963973643927606)) (node (node (lf 6778331173) (lf 7453250308979743342630) (lf 6778331173) (lf 6778331173)) (lf 1974507) (lf 128651921014868) (lf 1053947873035190336)) (node (lf 12282388627) (lf 3178773) (lf 109957605818392) (lf 1035953265466703968))) (node (node (node (lf 13221798021) (lf 6125012663782550487052) (lf 13221798021) (lf 13221798021)) (lf 15638012101) (lf 3252619) (lf 1053947873035026472)) (node (node (lf 85772310036618) (lf 828750302701420570) (lf 85772310036618) (lf 85772310036618)) (lf 15504023779) (lf 837769595577647158) (lf 864793388674187322)) (node (node (lf 26940786647049) (lf 909828291207708714) (lf 26940786647049) (lf 26940786647049)) (lf 16174948529) (lf 126452897726560) (lf 9150666030031676768320)) (node (lf 101167352135846) (lf 3375401) (lf 1117021358502264856) (lf 101165808132128))) (node (node (node (lf 13422895238) (lf 1044931879968833548) (lf 13422895238) (lf 13422895238)) (lf 6241738765) (lf 3539325) (lf 125351037239336)) (node (node (lf 720662262378037388) (lf 1044925284241145888) (lf 720662262378037388) (lf 720662262378037388)) (lf 128108474179749) (lf 102263910203450) (lf 102261024522298)) (node (node (lf 4093992973) (lf 127556503666756) (lf 4093992973) (lf 4093992973)) (lf 1851570) (lf 85764591550488) (lf 1080973869248675912)) (node (lf 12550815914) (lf 3440961) (lf 837755299040804892) (lf 828743704423596040))) (node (node (node (lf 1433739) (lf 7231844334202947633172) (lf 1433739) (lf 1433739)) (lf 16107839688) (lf 9328918552) (lf 8633913996089433210934)) (node (node (lf 12886220956) (lf 828753601907441700) (lf 12886220956) (lf 12886220956)) (lf 136905372803301) (lf 109960491597896) (lf 8634112156672061128762)) (node (lf 4362477609) (lf 1007675) (lf 1116992771199516696) (lf 136347495694420)) (node (lf 1441187618913386528) (lf 3375457) (lf 1053928081825988636) (lf 828752500516749320))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7674593206973476683784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 13624713411) (lf 3514795) (lf 8855473069064303984668)) (node (node (lf 5435957261) (lf 1044931880505704468) (lf 5435957261) (lf 5435957261)) (lf 12544308438262509764628) (lf 136348502523928) (lf 8412580088802280210486)) (node (node (lf 11208532131) (lf 7453250307880231714852) (lf 11208532131) (lf 11208532131)) (lf 1080992019110461640) (lf 1026930675263766600) (lf 9150666026733141884986)) (node (lf 12886352046) (lf 1941725) (lf 102261024309272) (lf 1080992560946430036))) (node (node (node (lf 1409359877) (lf 1044949471886704648) (lf 1409359877) (lf 1409359877)) (lf 1026930679425286276) (lf 3285391) (lf 1026922976333217832)) (node (node (lf 30238650343447) (lf 101166881308694) (lf 30238650343447) (lf 30238650343447)) (lf 761885) (lf 109960223064104) (lf 1053942375477149750)) (node (node (lf 30239321546787) (lf 1044931881713664038) (lf 30239321546787) (lf 30239321546787)) (lf 1925295) (lf 9060483162) (lf 1035933474257371200)) (node (lf 12349489316) (lf 3211543) (lf 6443139096) (lf 1080992560946430048))) (node (node (node (lf 581639) (lf 6272613637970259607564) (lf 581639) (lf 581639)) (lf 1044949476249731208) (lf 3473785) (lf 109957605818408)) (node (node (lf 18143888236565) (lf 1044925283838492698) (lf 18143888236565) (lf 18143888236565)) (lf 15504007363) (lf 100064886997046) (lf 8633941019886220738618)) (node (node (lf 7181131819) (lf 882806693846089776) (lf 7181131819) (lf 7181131819)) (lf 974965) (lf 136348770959456) (lf 1053952271081701448)) (node (lf 136902151184567) (lf 3457325) (lf 1080949679992406044) (lf 101166881923120))) (node (node (node (lf 1155211) (lf 909804095509348364) (lf 1155211) (lf 1155211)) (lf 1712209) (lf 85771235328024) (lf 1035953265466703912)) (node (node (lf 2214846487) (lf 828759099197227040) (lf 2214846487) (lf 2214846487)) (lf 1062977070777794724) (lf 1035930178205564986) (lf 1026922976333479994)) (node (node (lf 3288719399) (lf 1044949475913236548) (lf 3288719399) (lf 3288719399)) (lf 8121147447) (lf 109955994943512) (lf 8634112164368642523208)) (node (lf 499771) (lf 3211591) (lf 9150422815860589019164) (lf 101164196741128)))) (node (node (node (node (lf 1335429) (lf 1044928581165465608) (lf 1335429) (lf 1335429)) (lf 1613893) (lf 3457381) (lf 864791188308672552)) (node (node (lf 1812127763) (lf 7674755343157132083220) (lf 1812127763) (lf 1812127763)) (lf 12765696388745191374874) (lf 900805696709787676) (lf 900819986669961270)) (node (node (lf 11476983971) (lf 7674638258362913259556) (lf 11476983971) (lf 11476983971)) (lf 1630370142498865194) (lf 1080973870792310856) (lf 8412616123096857378880)) (node (lf 3959873587) (lf 3482023) (lf 1116994970222805016) (lf 128649974775898))) (node (node (node (lf 10000343173) (lf 7453151215494289850380) (lf 10000343173) (lf 10000343173)) (lf 12027736546106405347334) (lf 3457393) (lf 1116994970222805032)) (node (node (lf 13745439023113) (lf 12348604438) (lf 13745439023113) (lf 13745439023113)) (lf 193520556802080) (lf 9060483112) (lf 8634103147273783115830)) (node (node (lf 819750800901554310) (lf 909828290939273254) (lf 819750800901554310) (lf 819750800901554310)) (lf 24696987728) (lf 128652189450330) (lf 8486529200181396406336)) (node (lf 12349374612) (lf 3162395) (lf 126450683084824) (lf 9150621013826612281444))) (node (node (node (lf 22541666164741) (lf 1044925282898968588) (lf 22541666164741) (lf 22541666164741)) (lf 7181393995) (lf 3219847) (lf 6443139112)) (node (node (lf 85837127663781805736280084) (lf 6494019610548032061466) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1876069) (lf 1026920779927552054) (lf 900822186095870010)) (node (node (lf 1053944579064422538) (lf 1044942877501194288) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 974931) (lf 1117018061242564708) (lf 1026930672914874440)) (node (lf 34638710399003) (lf 3424567) (lf 819740900531290140) (lf 114361558278224))) (node (node (node (lf 139277) (lf 127553281114132) (lf 139277) (lf 139277)) (lf 7583965257) (lf 102263641554968) (lf 1117021358502264872)) (node (node (lf 1318945) (lf 909828290536620064) (lf 1318945) (lf 1318945)) (lf 15638257831) (lf 900825487650652224) (lf 1026922976333529146)) (node (lf 11879702695) (lf 206716307161204) (lf 128649974317080) (lf 128649974726740)) (node (lf 499741) (lf 3424597) (lf 9150449837458353291292) (lf 6125039683181291503624)))) (node (node (node (node (lf 1204363) (lf 882806691161735176) (lf 1204363) (lf 1204363)) (lf 6778593349) (lf 3408231) (lf 1035927976698888232)) (node (node (lf 97866870849683) (lf 792721498568917014) (lf 97866870849683) (lf 97866870849683)) (lf 6241869909) (lf 1026906486276390940) (lf 1026920777310175286)) (node (node (lf 15235113123) (lf 1044942876695887908) (lf 15235113123) (lf 15235113123)) (lf 16175177963) (lf 9060483156) (lf 105559559405632)) (node (lf 1466515) (lf 3260681) (lf 1080969471201902616) (lf 1117019159478976602))) (node (node (node (lf 13221601413) (lf 909804095509020684) (lf 13221601413) (lf 13221601413)) (lf 44535120453641) (lf 3359091) (lf 105559559241768)) (node (node (lf 1269787) (lf 15569829910) (lf 1269787) (lf 1269787)) (lf 7181475939) (lf 131950455947304) (lf 9150620988537844842550)) (node (node (lf 26940786663461) (lf 1044946175365038118) (lf 26940786663461) (lf 26940786663461)) (lf 16175177905) (lf 136348770959450) (lf 8855473088855513284672)) (node (lf 11437512780695877238806) (lf 3244321) (lf 1080989262411497496) (lf 9150639029324633423974))) (node (node (node (lf 109960357789828) (lf 7453250294686092181516) (lf 109960357789828) (lf 109960357789828)) (lf 5436432453) (lf 3441021) (lf 6443188264)) (node (node (lf 121506572230805) (lf 1044928582373425178) (lf 121506572230805) (lf 121506572230805)) (lf 1603345245796859940) (lf 1116992772206690358) (lf 8633977048683239768122)) (node (node (lf 3288686605) (lf 107764488126532) (lf 3288686605) (lf 3288686605)) (lf 811059) (lf 1117021359777448042) (lf 1117002666804461640)) (node (lf 94905178124558541550665754) (lf 3473723) (lf 7084387479601361141788) (lf 7453115184498247565320))) (node (node (node (lf 9463480452) (lf 6272613642368306118676) (lf 9463480452) (lf 9463480452)) (lf 1712328) (lf 9060433944) (lf 837769592289312822)) (node (node (lf 53330676293657) (lf 1044949473497317408) (lf 53330676293657) (lf 53330676293657)) (lf 128108608659657) (lf 1116998269764829248) (lf 1116994970223116346)) (node (lf 1433767) (lf 16712007864) (lf 100061195714584) (lf 126450683084884)) (node (lf 1441187619047702576) (lf 3359067) (lf 1116978477548601372) (lf 7231844327605877866504)))) (node (node (node (node (lf 1597587) (lf 7674728314962298044424) (lf 1597587) (lf 1597587)) (lf 125907571876035) (lf 3391851) (lf 864793387331960872)) (node (node (lf 10537312403) (lf 765702099425329174) (lf 10537312403) (lf 10537312403)) (lf 794717) (lf 100064618266664) (lf 1116992771199762486)) (node (node (lf 55528088969221) (lf 7674611237864660615206) (lf 55528088969221) (lf 55528088969221)) (lf 16175161519) (lf 128652189450324) (lf 1080969471202066496)) (node (lf 12416606373) (lf 3195157) (lf 1026930672914726936) (lf 1053967664244621408))) (node (node (node (lf 1105927) (lf 6272586616372495335436) (lf 1105927) (lf 1105927)) (lf 13490495625) (lf 3375481) (lf 1080969471201902632)) (node (node (lf 102265051635850) (lf 6125057707475405668378) (lf 102265051635850) (lf 102265051635850)) (lf 15772459235) (lf 900819990092513334) (lf 864793389076840506)) (node (node (lf 1333091880732508196) (lf 936849888971980842) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 132507057856721) (lf 128651921014880) (lf 109957203263560)) (node (lf 12349530278) (lf 3424553) (lf 1117024657037197336) (lf 936836691275677728))) (node (node (node (lf 1138699) (lf 882806691430170636) (lf 1138699) (lf 1138699)) (lf 5436383245) (lf 3383707) (lf 126450683084840)) (node (node (lf 990879889489084564) (lf 828753601639006240) (lf 990879889489084564) (lf 990879889489084564)) (lf 1062977070778040516) (lf 102263910252602) (lf 1053944574500307002)) (node (node (lf 4094042149) (lf 114361557975110) (lf 4094042149) (lf 4094042149)) (lf 991349) (lf 1035913683047514136) (lf 8486529204579442917448)) (node (lf 12550815898) (lf 3506497) (lf 8412553052910864777244) (lf 1044916486537379848))) (node (node (node (lf 1433735) (lf 7674566191972782178324) (lf 1433735) (lf 1433735)) (lf 16107839688) (lf 125353386082328) (lf 8855274924974350483510)) (node (node (lf 1319068) (lf 747687702794911780) (lf 1319068) (lf 1319068)) (lf 132506789388489) (lf 109960223211592) (lf 8855473085556978401338)) (node (lf 7583703081) (lf 1007709) (lf 864793387331960856) (lf 1080989262411497556)) (node (lf 106115288670369) (lf 3408225) (lf 1080949679992864796) (lf 1044925282630533128))))))
set_option maxRecDepth 524288 in
private def p15662 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c51380551449289e51480691126289a514c06d001601ac00c8069024a109c2ab8537028e093c4694a2780da002c035801900d2289c09284270aae051c4684a278976002c0348055118a2896036806b00d204742a784270aae051c3f68139119122fe0a388c8912722fc0d988928fc306cc3f081391125288e07f8202944310ec1c7832e87af108c1eb442f885e10ea50fc43b081e0b4250ec06700d601a441f88bb019a21ca50dc293091628661b38a1786be0df40f3836e936f26dc1484a15817214ba509c427062a0494508c35b035921d615b82d290870f4c1e6438b80ce01a445e8843019a21d2082c1050715283e1c88284941b0e3c21d4a0b850227064e0838c941327441414a0786be0db4220840b07c60d441694a0582e6043c09849a5820e2694501c1910375085e32882170c85045608a8117822e0d72500c3f913ff0ffc15749fd820e04c24fdc1ff030d219e12b825f10cd27e60b689f78212052a4fac2d712ee0db24f9c2b7017527c601e844e905b096412b882c93df0d7c4b881eb134527b60f58181130527ae19889e9871e111a4f3c40508ad2796163835c93c70ad416949e185fa0dda4efc091018127760e281ba93b70c5c1c4422b880e1082111c223002208aa4ecc43b13af0e3c19a49d5840e08924d6c2fd1359274e1ad82e493a30fcc22b49cf852a0aba4e6c3ed08160b441aa828293970bfc16f49c9832606b24e3c43b08460b524e2c1910355270e4c6836c93830fbc14249bf88820db2200c3ff08020fb44dec443050a0d3c1b649bb81ee0ac24dcc2c30582008a4dbc41d08a126d61a6836c93670c8c04049a7934e07e24d8c44312e126be1c2834b06d926b615f82e09357064c0ee49738212053222fc36d08bb110c21043d587aa110c1b6444d856e0b5204ac09503260302054c0ed036602a2213c31908990ec601b807685970b2c213416984860172032c06502d20ec222dc191034d0916122805c88b326640fb445580160152229c2bf05bd0cee0b8833b03110d061a0838880c7074c0758062808f0814023444f8412089a226c2bf062911161fb83fd05590cfe19f8388887b2684228410d821a049221cc3e107090eee1fb822c87570e141f081f8841308241ae431186ea072a017c02f00a90c3e22b8405055902ae1dd83ab01550c3601a807680a7010402942d586f20c42148c379061d0a361bc830c845f0dec148422d86f60a3205dc36105a9018e03180ba808f011c116412d808e08ba022c045025902ae02180aa8153010c054428786c60a1a142c363050907561be81d4851f0dec147443186f625ca0ecc37d03b1075e1be81d685070d8c14142d786c20b5a168c36105a10b4e1b082d28833111421c440d888a10621e7c445079d0efe22283be880f111420643e388aa114a1e2c45507890e8621e83a0871711341c543e187c60f821e4c3e307910f0e1f183c2875b0f8c1d64405880e10121f9c40707e5108e2188422883710c420d43e988620fa2207c431081d107622f841c882b117c20a4007889e001a1c2c45d0709115e22d838488a7114c1c2445188a20e1221dc45907090e3622b838486b310ec1ac4007871a001a1c5c38b000d269602589a4932701ac4c9499180d62642128c06d04a104be025812e8267012c0994131809604c209ac04b0269052e035814a829b01ac0a6497b80d625ea0a8c06b02a10176024805c80f3019c03c40bd80d202f2060c0690181015e0198056884f0b2401143c788620f1a03bc06700ed0ebe0758045036626aa0a7c44d075d0166035814e806301240188058805b00b402a43a3806201521ccc4270745094e036825284ab01b412a407b800e01ec1cc838c8763074c03d83b1017526ae04780a8933b012c4ce49a983d605f40fe43d388aa0f4a03ac06700e9269e22183dc934b05bc097436f86de268e1c2844108aa114a1e0c43107810dc61af8281052e0dc21c8c39107e526760b7899c87f311541fc4443888a110a1f6c45507d90f460fb839387260f4202dc03100b50ee621e83b88753010c03d83a90155268622f83d092fb00bc4c3443786b20e144be8436933f0d644cf840880eb00d403a439b873601ea1f2c06d01010ea61d4843d07350e9622683a4876b11341f243b187620e662278398817f01a405f40f981f202741da839f889e0e7a4cfc45f086d107e22a841e933b041c097442f86620e3e1c7842e818701a406141138222044c1ae4371850a0fcc1b88391872211224cdc36506d9033e05c80ce932b26541e843df832206a21ecc40507220f7c0fc439387260f624ccc3d90797117c1e54997855a0fb422a83fe887310e41ac43b387660fbe22283ee87ef117c1fb499588be10fa166c01d003e0b324c9c11702ea05324c8c1730299263e1b682ad131b110c22284009317003400f822480b70124122805a8757109c1d549898326069a11fc385081a111422b410d821604341ae40558092015202bc049047e015a4c3c04900b12616036820704a1260e1c281f708a611541ed498182460484011497f85320dec127828d070a0fdc4bec45f08a1053e0ba814e92f7043c0a5497986be0dbc16989778882102e22a840a92eb058c1c283c7086211624b9c295051d0dce1af837292e30d7c4b7c36706e125b60c0833492d70df40c781f103ca07521b6c35f06d9) (q (ReplayFast.packedGroup 6 0x47448943598a4a01b400d800b00d609c41ac8557084e153c114821b12b50d660a3893e861f14942a3801b00160d64288424b80be019c00d800b051209dc112824b0a321414294829705020854141885f07d60fdc116825912b5092e0f3805f05120c3c00d800b044a09dc1be845704961404140838a88af13f428a826d052a0ab41ff87cf07c50e2e14e836300ce01a4518845701de0fcc06e809905090c3e1be838b092a079c1448491053a0d8c187826d091d0e2e02f801700160a2407f80a3071602e429484610a2a11e4280831d01e6026c299827d04e621fa230c017001603fc051849288ab0a24183443d887a20e412b8834887b096412d88b487ab01f400c812e878b09c4187435984ee0894125c26d042a256a0b3c1670996059c02f824b092a14641528a188683086c168424b8a32132c0c7836706be0df4036806b04960e1c149852905020d042a08147049e24f21a0c06d00d6109c18a853b0566086c155c359049b0fcc141424b89960d9c033806901c6026428c83710a51076618d838882cf059c0ec8a19053a0a5428a41d983ce0d7c1be848b09860a7422b83f3080a0a74033806903fe03bc0ec80dc83ff0a7415741d98132131a0b3c1e706fa0a84064c35f018f0f8c220837280e3051c4a0406f88560cc202fc1c909b201f400c805f097a04bc03784e312e2110426e83ed06ce01b4033806912e20a74224840509be0a041b882830132037407782b104ae097c433883703662152037c4a306ce0d7c036806b091a07bc27182a112e211041f1837909d2109c272811d140d017e0e484d9114a017c0378167018e12242a58489001607fc02a82ab00e1031e06481a501fe031c50d40c9819201f400c812f001601ac47c824b03b2240a125c06900d6230403e8019025e27ec41d40c980fa0064097806d00ce01ac12684550192200448e8851027a248448c81890686096448f40c980fa019c035813904961f8c3e989fb101a1fc40d980c90915093603e8067001601ac034883f1192058409c88cf11ae1fb40c482ff130d076609d80550ff5059e037805f0392136445281d902ce0064005812503ce01ac126811d120909362678367031e0f520b3c0190016049403e812f00d601a40b3811d092e133c02a852b01721f844644167801601ac484833b00aa059a0ecc1e706fa1224250818f049a0764155c0b909590936149835f087901be02f81c909b200640368067001601ac0a3806f049a109c092833b0556074c434815b12290aae00c800b024a01f4097806700d20aac25084cf023a231a155c2ab02b6224c46242ab906620f40d9884480df017c0e484d9114a01ba126c29303ce0df4269406f828e0e1c033824d03a601bc41581a51426268a126c38700ce01a442088c3034a284c24c84830a3e026c039882880bf072426c824d00bd01c603e8019025e01ac03488951192233c46887ed036601c2126c8a501fd092e09c81371015059e03e8019025e01ac47c890314521fec038c13b094101be0ad815310b5017e0e484d9114a079c1af834108ce017c08c81a5018e122c4b78441078a058c0bc820280bf0d04233884700be152c0f3837d00d6122c244849509360d9c0bf836d06de238c22382ab13ad017e4238341096a119c03e8019025e01b4033805f00d60e2418d89a30fd611ac4818a15120e212447c88db113e059c24584610912092c126806f00e2039c047812700f5211e1a0846700fa0064097806b03120e2418d87eb08d620ee5148a15091511ae033806b023a1224258846b01e601cc42347eb892e152e4a180c6896b01f425a446780fa051c233854b096b276c0c484b48a97051c4d144b593b612d41b38a25091512d6036806b084e26f4425852a88cf01b4005806b0032049421389a2868301b4005806b003201a41a0814708ce21044618125034a109c02a848309321504079889110e202bc3f5446780fa019c005801900d206241c483170636126425a81251076152a1a0c07d00da019c0358069107e225446984671182058446781890682096446a446780d601a445d81a5018e21cc05684669083019c034815b02a62102415c84d02ae2432269c4d30a5f0d9c1b7c35f06dd124e249852f028e031e0358a1d018e03240658876818f2874033806b1056031c4234a1580ce01ac42480c911b5212e03389bd092614cc256807302fe047442549bd83ce0df41af829906dd20ee039811d10750f561ea81d49347285424c48a580fa006409781e706fa0d7c0338069145628bc1c389a3137a03740778a13114a28c622b8405055d2296036806b099614a44528540942701b4005806b0032284a4dec37d013226f2517ca2b03ce0df4033806901c602644d189bd86be115c1c683f31379268e1af84c3134625ba515c2a3053e1462514c905113e06cc47c44c7850a0a042634a258172131a26cc4ed144a136424e80b90a6d250e00b800b0145136626c807d003228a4097853700da002c0358019024a109c2ab88a5828e093c4528942945328a41c382930a4a14dc1b18281145628b404c81ad05060d6c107821b05ca153a516c281050928ae0f3837d13a1229645281b3123928a60f3837d00ce01a407180990a8e14941b1829d141614da513c2b7028e093c16a48c380ce01ac034883b1182055c4614a2589b201f400c812f0976) (ReplayFast.packedGroup 6 0x1d7a2a0c2a3054e0a7c2f9453b81ea0eaa299c3f3050d0bce15e82f305c114ae4e882868a53013c281451f86f20adc169c23f05a514661bc82b70845145607a85608a23270c15744ff83e213fa277c04f09dd0b7e1f984108417082c10382de88bf0d9422f83588a1f0ad450f450b84e61222283c41f08560cba27dc2bb09f50ff61fb83fc887310e40fd4505931a0dca20cc41908420b5227fc9a712e113ee1bc89c689d703d424444e784560b4a1c5c0f50e7903ae153838a80cb03ac032446384ce118a067c1e9019d139618d89ac89bb0c4c4c944d382e625ea265c2710559131e083812e897f04744f144bb82de04d225bc107026512ce15f831905c112b619a89e906e512960c981de88c708dc231449b84361e1224cc1090249033e14d80ce88cf0d9415a846706d9125610c882089170a5c14082828913279c158447187c211a60c081eb03f9118e4b2823912d10f9e0a3896a87230e441b9426b801201da10ec2591039084e412825b0fb1081614b8a2c825b12b44044129856a0b42052c23512b5013e118828b000f11c4003804f06ea0294094823100fe012c0248015001204b440c892d09be089c17e84b70316122a096c23100fe012c0248015001208dc1198803102e089c17e84b705ba062c24c412986ea012411880150012040423d849b046e08cc1128816824f137c40c40a589860a240038101009e0dd40258489097e237c44c81b311d5013e0038471009e040414480a50a06122427d81ff053a0ffc1f6812709fe28b4057889c824f122408084a4814b04040528009009200544118233044a2082052c237116e02c447a404f88e202941448472800f07241bb804f000e11c423d8127060609c42424127802a002423982370472134c17e822712ad013e003804f05f6012c0248803037e11a2027c00708e611c40258049002a00240278803102e089c0df8494809f11c4024804e814b09b423d40078986001a027c233103100fe02484ba800f13641ba84710092005400484dd092a013c1448227000e140c28b81290a71001e1448015001211c424a822706ea001c2538049095204a42594007892a084c17482f9000e12fc13984d4800f00540048227009200fc09387e7102e20640528265040a08cc096846309f6141c1f3821d000d084e00a8009044e012405384cb042604ac40b88190466142a109c049097e04a610c8816814f131c254404f88e2136426e849506ea00540048289044e137c28184fb0a0e12fc231808b00fe00fc253812b0252049c027813b0a160be4287826b09ca084c03d8189114d01ee05380a500f5139614e88ad139a02c44ff44df846e08e44ab4495892a12dc25744dd89b20dd4238828909be137402580150012089449544dd8096228405880af09b9137e02580491005137646f888301fe036426dc25f10a5071e0e3837689b307241bb44d388f609cc24244b786020bf42538273096d130e0e281be892b0bd417e8495098609cc26a812b0aa1133e0258049100a23fc09e8924892b0bd41808494899713340958548898f146c09584c089871324095853c8903132429e812b095d11a6234848108d912ee25a84bb0fba012425ec0ad0fcd12ee25a80490fe912d625a80b1016621b225ac87b015e2262055c0ab008912b609b8812894b01243fc4493816202cc43744898a0611cc07b84ee88e3124c1ba8289039211c2240c12b090111c6252848908e212d413b8473002a00242568969046a08944b344b5809203dc281805104ee209a238c4ef08e2014413b84ad8092209a244c10111ee09f447b833d091112960808469095e129407b827711ed1226025804909121fe2250c04b03320702249c2890925126e02488af103202c447644998ffa04dc4084497827604e4485449386ee005400481bf09260be417e822704ee012c024895f1262206c4ad8235094e125625f812b0a15124e025804904fa22c4498881b12aa06cc236849f00a212fa248c9d3034d123e025848d857a0bc2245c049103204ec4a441bf809606fa0fcc99903f11226474813b11c1044e089812e8907082c1ae4479807608a2235c0f7134e0dca211c43b08460a321fdc42307f5119e220840b05a1118610c8457856e0b4222ac29d043227321c5c1ef071501c615e807087ab0b8416f803d13a90e2e039826388760fa4131435985760a3210fc21f0442008a187c30706ed092e20983c3027d057622a837680bf04ac499401b85f60dda00cc01b02ba13ac02f84bd00fa0064251817f025e06240b3c8a7124606cc4a2415d80be006c0b384ed06be12f412584e312e20c3c220835907c6019c035894102ba21921acc379063a13a2187c29d09b9092e02f801b097a01f400c812f0946092c095832109cd092e0368067001601ac00c891b10a624bc0ab815b124623f41a1812505ba24c412b892a82cf006c25e805f001600641ea837702ce139c125816709ce01f4036806b061e109c195430f89ca13ac03e800b0032128c0c4812502fe047409588fa84970bf427281250946047409588fc82cf138c03e800b00320bec17c82f50946136c275818904fa1394092817f023a09cc487407185ee0b7a00dc01b04f6017c19e82008037017c0b3824b061e151c036806b06b2156c00d842705fe01c42ab401b8976149400d800b0032153c11481250436))) (q (q (ReplayFast.packedGroup 6 0x79c0b140c7818e0c942d840c7818e16b42d384c30b5511f61be81e906dd031e25685b506420d7c26784c908fa164c0c681eb0f9a031c15185a688fb11f425685b5064216cc26781c309e911f6264801508fa0c84267894d0fea063227ac57913d625c2270c195034d12b614483210b66167413784cf09c212b42da44e1899e0c842d9859d04de09fc264895306ee13560e4818c899f0c842d9817f0ad9132619085b305ee0bd42b684c90b69132e1378334899321bc2ce41b5825606d209ec735028e1b12096c13d025a1ffa09ec13d027604e4488413d920204f449344c3852e0eee14082b704360b4412783ba895f0da4095807a87a325ac0f883d0822b0d8c15283e280a704540a54025804a014a0ebc18f03ad0ae615c87e50fb505ce2fd855f01ee17a2087c10f02e604ba247c177026902d605a82868913070c1ef448183d20f8a23dc1c308b5119e283828c88cb00f448542eb86fa03cc0f48488857302cc058886a84bb0a7c265423984e213520dac18f0369061611a896682f70a74288411f815e02b43fc4015895e005448c411b941e0db203dc18f03e206d200ac04f0a0601ec00a82ff0a72046c29e84670436145a00ac11b0a7a0d944df811f00f6046c0258015122612042938251126e093c18e853e823f01ec20f811b0a7a0d7c03f804b001213d40c381eb02fa01dc49389510f9a217418e82eb07c6097429f411b864201ee48c817b0992013c281811f0a86123c29c804906ce0db4223838f06620cbc1338247041e11ec4fa807b023505ee2a1804b098606442a2817b0379047e2708543009e140c17d8545023e2454264417b838608e427a411f8a861384027850305f61514247853906ce0db4220844708160e3c198847b00f614a408dc179023204dc267407b8a860d9c1b68447071e0cbc1988441083e1384232826500f60c9429f825711a101ee0bd818506ce0db421f83cb0882102c4fa82d10236047c09b8357057201ec0db452990ea0c9429f448f89c2123c17b8528891f123c270c4e11233151402782890a0513862a1853d06ca0db4223838f09c2139c27a44e180fe0cac29e836506da111c20d84411226120417682b50a720c6421f83cb09920d5c0da835506a20fe4221835f07120a4c293828f016e129427081cf0719245611c84f51227070c0df423986e6060c4f5407b808601ea014c2390052014a43bc03b1316028a41ac0f1019d1ff643b836c8767060c4c1429b80760892067c29b0502026c14283b3019d1fd61008171010100ce019898681c301a403380e08fcb02cc05687e48fbb0a8c41a44bd82461ff20b1c14702c512d625a87f5097a1f7212ec25d0519242e036890a80fb01f40c3490f82120542486c1930351242e1038022920f193c0958776905307ac41448f983220d723fec981033a027c0d4449791f21ff424b88fc91ff027c011419d832a065c011419b8336067247cc8ff11f106760ce8022826305dc098490581ee0a7c13682b0920706bc0d68191039523fe09e8137100523ee0ce835c91f3248c24b881091db00ec11281910411024e049835c91c71bc402f862491b7040406e48d784de276246ac1710315234e138812b1261234615b828c9193086c2f9c2a30be51dbe14c876e916b072c0d3451f866e080a16fc2df09150fee14683fb045d10c605b843082bf0db42b0844082b30d840ac83e308a2147c215841d0662054c45a415982be10ac205841f10ea056445a4409823a10241b948c783261372204c97710e90fce1f9848a85bf0b7c4f943bb87761022462c40b00dd230e20389e2918305f432743ad838a0eb245dc2710911139e0c1833082bf0adc198815502be139c45a41fd830207ac0fe48b7940210c245ac2b7052108fe1bc823f08ad22be2a5864c915b0aec452c36902560bb244fc3fb0519226608e82d6821b028408642d78436122c16f82d68fc3086c3f0489582ee044a449c2d906b906260c4820290df09bc437486986be05360f58868822f064c4d58175022e0532448c183095921fe0c9835c90f705d40a64145828a26aa222c271088921de4f4833490db06044364445852a1114116454b83d603dc2a5838490e705fc198487184e221be0bf84ac90db07ac4ec4869830210ba433c0a1024606b2432c93500ae202242dc21504da265c245485584e209b43a44851849e08ba426c1810661212e11082e2885310542144849830205fc31b48478636272a422c177025d20ee15e82e285e70c6c17941fd81ee07f21f4c2a310750986140824f042a09b4141826107d20fc2218c2810861210603b80e2907b003c010822490770a7c14c876a90730af41ae4835853e1d02419c37b06f21dba34cc36706ca1a62415c17f13b120a60be81f6904b1e44140877c88e7013c239481d85760a420f0c06900d60782070c10101c1037e08080de9033112c4d744dd83ba13741ae480d84e209b43aa480b8332077a402c19903b917ce1bd85f290030f8c1ed81fc8ff70a6414f87908fe30a9c14f86008fdb0a9c2e247eb82fa260a3f1c775097e193a3f0c457049b0934208478f852e0a743c747d984360fd23e9c03d044d17ce14083f48ac3086c4e645338a6610422adc415087d154615a836512f1153e0b883448a970f844d443f586c628221d6c2f906ed02d61fa83ad016915261bb82f90606) (ReplayFast.packedGroup 6 0x10140bd807e816f03bc291829d0a6a129405b88b68013061400a8523053a00fc0778013001214d406182af07fe0fb410280991081061601f80ef030a049400a4185830a03b42604185802a25c4224840500ff273c289403f807e0e2403f851f031105be025804906aa0d5c14281b7015a02bc3f7415b8502056a09dc17f0ff904161598535050214e207ec523091614d2027c38f109900fe027803f06ea03f2027c04900fe013c0c3804b007e04b40d2813b02de04140be8184837323743fc813911c102ce02480ad01661fa20c2c049102602bc454416f807e11cc14480fc81db012c076404f809e129c0b78289097105be01f836b01f9049628281fe807f00fc23a803f000e121c00a81bf020a00fc236836712e211041f6816f0132243423781e5024905be01f820508ed049614e847706f60dba01fc105024a00fc0b781bf098105be4b88449080a005413c8512807f04040828125007e026400a82a308022162092c101000e041429181250029053e0d98526824b00fc04c885907fe0fb4102853482170c0c1bb410589de0a2427b801509e20e4427984ef051213dc1b98449080a11041fc848b05020a541168257055903f602580ed039503ee1b0850e81cf039c413818512d103e61ad80e9912a0bc2029c31502ea014a073c4630abe208a069c1ef0b9503360958808819710a4198402b80560cba054c2c3020e0b8204ec3c902c5025606e8117018502364b0895b04b6218a044c36106c61e02042c6bb0e7a07c43834075887a1f3441b825f1171018e33881810c81018614f87ec8083134c0dc402b84ae0a32013c99b08ba2072012c025004e01d40d74027835e2224431802b116202340128027129605bc498804112aa02a41d3839f013a032c03088d8804f009c0128179040203f2030c095035101061d1839a804f222445888f1004a24341ef81af004e01d4431402781ce02b404687cf0fa200ac0668085013a03e403083a103e60edc07d85d7053e1fd44c14025804a01040d74025835e009447883df018a222440d8027016602244aa88b100c303a4046809d01f20e740fa83a5129602a44ce8930804b0494012404180b6258a012c8891036009c1ef80c511620e6c0468025013a018c46c40259112009c062808d013a0e641cb839d008206a40d783df121a034c4318061004a1fd4085894b12b627e44ce8211127e04144984125874606ba031c39d074a053c4aa83af00c624c4087893e8217042c01e812505ba258a3fac08d005602741ce83a502ae24fc2698931015225520e1c1c30fe92216151821b0a660d02067c0f3019d210e1b0848088b307c422c84ae83f307e425741d783ae210c257488186c208fa04bc35b012d14ee150853a90df1bdc15085e68a570a7c15385fe83af07c40eb4263822a0ffc1b1821504da14ac15880cd04c521ae440811f113917f607b80f10bb9145628a87290bfa03c42d845638b66165c07a856287171eac1c5860c8e6b0784281400584ca0012041c31b0e690096041802488a70c64229485b86ca0dba155c3630555214614c885090330d7c40c415986f205622f5c29d10b5098614b8260824f049c4af45158a2a03cc07b85ea8a2b14542ca443986fa10e20afc29f02bd150e14f854290030d840c1880090bb09cc51040eb841e03aa0dac3690369216607b81fe90af0d8c4e04561854615820adc36302b5213e04d811a90970ad445243b383da0eca0e3c2f5038d149e2938814907f0d841b18742844f00ec113483185fa0c6c170482f85461f82416c8a10162200a40fc1c508b5011e18c80468fcb10b420688a485df0bbc24745d783d6079c2eb452b86c614aa10ec21d103d1f3621e88b2801f003c00e80a2842f085c3e682150c911f6e01d844e8f9b086c10b448186fa120239ac2ff05c10f5e0a3881c83ab0a441eb81d4817b024405e43fd93a606b21c9c2af07fa08b20fdc1f112d60e4c0fd400d803a003409246e993720b8a2fdc271065d0f4650882e287730af417b884a875302840d642a5832211ec0e18201134a06e20adc2a5013627020a9c15b10ba213c0a98858873722c444480af103509e607b89ce82b709e449d815b122109e60b08157121105be0b7899d0912061a076c191038102ae0b68186808f0afc1724045848209e200bc013002e0202002c233008d000e0f283d0800303b402181b300020e6c1d483b9000a0112000c001000602aa2f4c37906f60df437445c5905a22322e1c5c3111e096c41845c384be095c417449b89361eba114c03d045113ae0f684ea8b6b05a4096455d8aba16d407b80f30b8516d631b80f10b8915762b6856501ea157209dc8870fbe04ec44245ab897e190a2d3c1c90e11157e11b82331041151e0a389388a8b0a7c45d454384e20ac229fc1e7028e06041e8453d92e226544b544e9828e01b4033806b00d201cc42b883f049e02e4274443983ca10e2292c1e109da151c14a837b00ce01a427c810103ca037404c852506c6282a29cc24f113e08b228cc3610a3114a64d0896a8a4f23ac05888aa8a2f0a840f4837d01ea2002275c2a109d51446035806d084d0fee06385ae8117267c1684029811600a212ac24f05320fea105c20b04a9141e0e289e08a0707243fa41db83b6137227ac1f106fa07944c144cf8436115a264c9eb06d912b608e887482c7)) (q (ReplayFast.packedGroup 6 0xbc60f581e70d910bb608b87a70e561aa416686f485af0df41bc8702859b051c29e425184a2109a049c093014505de0bb832a85970df41bc86c682ef05dc0e042c9853e0a8c3bb428d8cc60a74329417382e603c407a85ae850b00c401982e683eb07d416088f885070b34049427b83ce1b0a13cc1e70d8909ae16688fa84b707bc2eb425587d20dba126c297053a1b92072c04901c9024604880a282f707c40bd4213828e1062046c08d0426096412b885e8427256412f886080130024109825704be1f5a071c0c301c505be1938080805700ac22b40fb828e000a03fc0fb02de01fc1454247801e06b20b7c16f01f6078410e4007800e1ba211fc00707c908e60038464843f001c4dc421d800e26ca108c0071215080e00384bc833b001c0ce419b800e066a0ffc007043d07d600389808103001c0404023800e008a0efc41f082d05be0b787090e921d042cd80f70c8609c40c18335086607562028542830b064c4ee416f830a1c4c0b7870e833303d42344185907e06643ae81850b4906660cc87dd107e086c03881eb10da17cc138874c83870b241ae41998ec61d64138859f01ee150c201838f0c92060c1994185853a01c4457417b828e07520b7c1290e19046e1c1821b02360412094c2a3043627341ff825c824b0a8c10d815f02370d341a7824d05a104162b089be81f703ec094811b01f6041418e817b000e05bc092417b85461d3c3b0828102f60aec29c417b8392152204ec4bf023a05f404e8412820b03ec41f81050e7e0c743a3817b06421d120bdc6cd0e12093c0f2829900e2166c3a080f708a213ec1d583f703a62142082c0fb107e05ec18e8185020a1c2c0f2875304360a8c11f41858d9e130c36b417b86421b4c387874f05461d7c18e87610576093c0f280710845046e07d8321023505be26182d7023a192a08dc0070236049628089b28237046c18e81250253001c27e89b2824b04942618768824b0a0414c87e10ece0d940bd411b8e9e1d0c18e876102360c843af411b85020aec14c8538820b04940f288c881f703ec41f811b02de041439f821b0ea60a8c0f3823e820b05bc0cc8105049e0a6428c4105820a05bc0cc84c30e92093c07d811b04a6061413f81290e8106fe42a874083330a640b780fb020a046c11180710e8e086c14083f5000e1d1c286825303ca07a438885f103920b5c08c81af034e02841ad820d033905be07d8105023620fc3a1876102de1d3c140897e82df001c28481e50a061c3a094c27112c1046e36b86d30d9a130c367410581f6041439f86cd0e8e1d0c14c824f0a321cfc3a387430e96046c15b8255000e13f438481c30d1e093c0e8844d1362108208dc24f0532079428c4105800e20fc07d81050236086c15181290a021d5c3a9823f03ca1c2c0e1869106ce05ba094c0fb020a046c09481250986001c286876903861a4c1b3817b82be1d6a094c2a3107e01c40f2843b071a103c221821b08ae0d044da8768824b0a0415187e10e21046e3a787610ec6093c14084450eb1041615186d70da60eec36740fb81f60c9408d817b0236041410d82a300e204943a8828103ce0fd2092c21b0252103c223812513361d5a0c4c27f12cd0416151810482371b4c08d86cc82f71cfc3a5874503ce0d9414c817a830b07942d340b7816e266a0bdc07106dd05be0af874c824b0fcc20840fb864a01c407d8325107e0a64092816f0d9a079c3a280710876103c2d5416f8532086c038848b07e20fbc20781290daa079c1c64125864a20fc3b181250e1e07241874125853201c443682710eb1046e36c86d506ca057c36840fb8d9e1d3c39f875104360a8c0f380fa81170ad4045410580e21b4c3b2875f01fb079c42d40ed8436143a065c30907a902ce1ae80a7800e0b2a038c0a706f60de43a98071062626aa053c37b06f21d4c18e8755064a1d44053870b06ba0dec03881990d2219141a8818301962292053c37b01661d5c1bc87530e9a0dfc1a5831d0eaa13241b681790892080c20280a68167001c39a807080ff001c39a407186fa0dec367404b87b20ac2024c007014223fa004c21d0fa9001e0038008802b0d2c1a9811a8027093c22f4009801212a40098009002a0a042554015802a0a740768373093e12ac220836707da0fe4141822d04ae263a009c4b900130a2c00985230a6a0a04004829300920fac1f683f707fe012c116824f063a1552025c01504ba1562024c013090e0054291853501da135c0048293070e012c02480fd040a083c10d854d00e2154c095807f04f615641388807015e228a03fc52305fe211c22981050aa9004e076800905260054024801308da0d9c23a847712e211041f6848b041e02dc10d848508fe0bfc1238267131d004e004807f002a03b414980130982131428282ad055e08e419084d106ca057c1b884cd05fe02ca009c971089210140098293014f03bc157401392e2111c20d8367002602dc2908321014e146c18e82ed0576147205bc449080a0972009c9710892101421f83cb088e106c22083ed002602dc296832104ba14c205bc367052604ac0b782ec802725c422083f907da081404c8013032610c40ef40138026030c13580dc80ff0aa4004403f848224ca004c00901fe00fa004c015007e03bc004807f0942130409284d680ff002401f80ef002a02dc1b389710892) (ReplayFast.packedGroup 6 0x1c8a243c37b06fa1612242c53f0f311116371869f0e421e2c218844488ef11dc399415b8112096c21087f107e6056c461838c89071cec30587050f321e2441a85bc88ff0c7402c42638fe217bc396872104c61c5223bc6fb03e21aca23ac557093a13b4274853688e3118c2948450809716e435987a10df61ed413881f101ee0794025442988521e2c464879a87571e5437d8781050211c2155c4210ff61ccc34687390e421b2c391821b056a0da40c782aa862b10f41d58315010911ce2598116817702ec4f982b50f6d11c60f2885688db11b4237c37d06f21c12236c43d0ff6022421d8315081e03dc3d087a9099e1df2235c7a10f521df4412882e82d7051c0b544698b1e16fc2be85990a7e16f2232c6f703e21aaa231c1ed03ca179a18ac47107090ae615c88790fe602bc44b40a7882a1142011c0a70046120c18a8461864e052a209c37306be013a164c34b0592154414c434b869609ec20980c8869711841a6834b06ca09e4169446186da281c220840b04f6278c13c404f88860e341bd837d0822013c35f408b8502086c045445f86fa0dec20886bf0bb60664372415f86f60df41a584130db6057c372445d84e213aa01bc03700ed0d5e1be835687d704f413d8125076d0a1e07b804a81e3086c14340758b3203c42f7400987d60024057807488971ed44f68732888b060400143f38b721e043ca86fb0c0a20d4399411f87e6047c3ef407780ee038a21ec1e703d61b2a219c78b052e1e6a218c789028e1b8a214c73d03ca1c1a213c5250a6d108e3be82710f15084602383190422014a078c0f301e21cb2169c36105a510861bd837d0dd9104e1bd837d0dcd10461bd837d0dd50b7e3c5879b05be1ed20f7c77f040a1e4a0adc6090b761e143cb81ef02b50a763da87b9053a1e2a200c21b0f150ff613889d887ef18343c5879b0e0e16fc06787aa811b01b4033808c852b0a0414a43e58b0603cc2ec433b83ce07bc2f3420185160f9419d820087eb0aa41c4433b86760dda1bfc37f0cdd08de47b823711e90fce249886a87e30c5c1a243eb8b861714445432b84fe0caa136c26d04de198a1f2c1c90515047e08f87e8812709fc073403b8076024a1eac949128e08d44084091807602421d2c1a106b90cae073807e824f00ec01e81ae814b049c19580a510350e464be8031035d0dfe127865a86ab086429984608657137c119881682e305c419543338512182c3dd8333118e1c12199c5bd0f5203cc3c4836306fa07a42a242d186c610ec207821905a20d541fa42cb8fca17ea14ec2b511090a0e33a8679024a19ea0fec0f509fd0776102848b0132083c1fe416785ee0dfa09ec1eb0665043e08b86dc804f009c08786190d1215ec1b9844b07c226a407b86a6821f009c1b581cb06ce0db422583e1027a16542b7817d105207c42c5810f03ba26ac0b68166827b009c09e811703fa0d9c1b6844b07c226a441480f703e21bca0fec1eb0c5607c42358660827b0d9c01382830e39009e0138379059604f414e81eb03fa032214ec379053a0de40f58409074a032209ec37903d6032409e829303b20bb61b984410c2a158430842cb804e183c165868b06e60b360bf89ea8597183c1bc84090d0e0a7608b832f0596032209ec373088e0e3c426861a822303c41ec402786ce0db4223838f004e044427382ed004d044609e83970599009e14e813d06ce0db4223838f08820dac013828b05ee0f541bf8111024222d21c1c1e703f50c3e13886dc85970a4c0ec413d86d60a2c1b581cb053a0bfc08b837906ce0b2c487812112820dfc25b8933027a0bb402f827905920c3a176c1eb06f20e0c297413d827a04ac0a3861e85970c6c1b5811703960d7c2488903041e02640ec829306da11041f683e3050e0eda087c10f13550a7614e837905960a644f742cb86ce0a741bc83910e310a761f2836706da11042058875023a041431941fd86e6111c225838f07c207f414e884d0d5107f60fe869c85071ca408b829d05960ebc1b740a38506028a166c11706f20d9c17681fb0599009e20f837906ce045c01383eb03f61c9c1eb86c087d71c6c1eb86bc804f0bc413c802702aa0cc21c8c2a307220dba1f2c36703d60de412a43d98bda03dc2ff41d783ca075a1eac2f7091902261af808887270de44db42eb85420baa14ac295072507ee14e836e82d707940fd400182d60002101c20303390eee0f781e70bb10ee60f781e70bc50ede0f581e70d790ebe0f581e70d8d0e9e37081e50e3d0056064801510650d4e1a980c8859b1c7c34e8787059a1b82027c04f088d0e9634b829d0d450e863c7876e83fb1a542bb81fd0d0509361d0878f028e09321d0c76f028e1b6c14a86dc83b7076c252435386fa0d2c1a983790bc61b7c427858a873f079c0f785c085570a04155439d83ce07bc2ef43998e56079437a4397822e0bc21c8c11704f5091e090824687070a8c14f864e86ff2114246437182460ee21abc1e5069d09e60f58278861f0c3c1b7435186fa0de4315429985460a643b6427b83d609ea1a7c36f069e0d9c1b286990fb21ab20ffc1ff108d0cd60f781e70bc10cce0f386c0833b069c0d780a10339012602481ac835301240ce81a8865f07ac0f3867283bb064c4c4897303b9091e0ca82468427063c109431381ea26a2187c37d06f21bf2181c1e70a5d)))) (q (q (ReplayFast.packedGroup 6 0x6344a640538cda18bc32a81e501d9013e003801d0ff6109c21081cb057e0c64101835d00a6063421e8021003e06540d180cb0472114c120802508460d8c02784c10e7a02143f5404f8ce20534320401d839612ac03a830502be0fa41a7804f074e00741cc8357024a1cc2027c075009e057c0e584ab060a0fa41a780b900be1a1c08d868280bf0d9c02f871b020a1cba05cc35711220a0c13888e280eb013c0e5800709560afc288831904060d740298021003e0fa40ca80cb0472114c1208413027a0bc419788d304f1013e1af83e900ea0e04027837280eb01d431d80fd0c3d01d60f580c880e71c8c2578796800f001c19080730032087400340738172009c22585e90396001c05f82530206075c03a847f08e201cc24f40cf8e0218bc34086ed0e0a04ac127892e81730c74003408b8d561e943c887a90256093c0a3891c80eb1b2c2f386ed0e0a03d42314073820601d445e88e50f7a02e40e9853b0e45007637f862d00be19fa003c08b07ee001c0458421003a01cc067816a83ab11e411481ac819f08041928333019e17e42fb84c30c09033e2a0808903d2033c0ea838d080e115c10d827105d616a20eac32508d5033e3d087950f02033c2dc416b8bce1bdc37186fb0b1e03cc2b083ff0a85022e00e808b06e611040998541011205ac1b381fc82d704cc1be854106de11f426885f5024a180a045c01d011615040b5837d06e6032422081e907ca15842e8416b86fa1504181408b850607544b88449080a0d9c08283b280e70074039808b0f16183414e85be8117001c00e8305081a01cc0b58211017e088404585d50d561a7c35080cf0af908863cb85bb0f0a182406787a48117063c1be80890fe20da409588cd044217e42fb808b0c0908861be822082d702243f8866d0c5e1724335865506fa05aa110c1e901720f143c842118d020b2c37d41fd8902174a099c6f50df204943704073803a057c2a0834f073a046c1dd4063849e09c4233401d800e08041238167026600740a880bf00c603ac03987b90f761e6c35d87070c1a04ac05c88be80e703ac03980a78d6e0f1c35c407381d60cec05380fb067611bc3f881f9078e05fc0a387850c1201cc1b1843a83f31e240efc363095103ee3d487a50f22093c0ef40eb88de19b430e862f0cde195432d837f06d20aec1b182810425018e0038201048e059c03140d385ae14ba031c01d00c603ac19a83b90972079c06940eb8bd215040644063803a0d442a0835f073e137a00ec31907e9001e003806301f607e439e400780c6001c19281fd089600742f7873b0e660a9c440821b0e41007600381fd00c60c94237844b0fe2135c044838d09a6101c00e81830926088435984cf0d3d00762e4845d0cc9001e0fe821101f617bc27c846f0896018c396827104c61c840b382f706e20d8c00e812101d6001a07dc2a103fa084407d42a188e20846192806283fb018c0fcc325004d06661b183fc82d707a407640638332009c03186bb0e0e19c439e838b0f7605f40b540638332009c03181f908ca1ce20fcc199004e03ec031419984b606640fe80850f721aec38386710e7a0e2c0fc41fd8332018c0c6825b0fe207f436587390e5a1a341be812b02fe09c44ec83610f8202a439941fd8332018c0c187f10926075c108842101ea0d8c18a4063831a199430e862f0b92018c32081f1054203d43e48438833306640fe835f04b614ac22183dd071a0df437a86c906261792221c35f0886266c3d186ff0c0e129c39b41fd84b618fc31686630c3607f42e3419984b606642a080c906fa129443886c0894b06340e584a4833301840cc44df871a110c297899b0c2d135e31785e70dee21bc38386fb0d9603d440044d38c1619bc11086b883ab1bbc33d85df0b1225c407981d50891134637a81e90bfd0f8617b80f88333096c064881906fa0f8430f86250332170222fc25b019220641f0845e899b0adc264c11d05a5131639d817f0a8d13060bf84bf86621f1450644bd831a19bc31785c900c6196c0a380b9119d12ee357869b024a1a9a1acc2b70576199a0efc35903be22b225cc9710ab622b2053c6e306c6029a165c7010dee1c1c15a82ca814f11bc380870510de029c45644ab826612dc27044858d3e03b435b43e58d2e210c2e64309808e12cc11e830887671b8436e83e50a8508860f883b28423121439041d783ae1bda03ac0f500e9075e39687910cca180405c81d6832b065c0ca835b063a12cc023821104420c22254c17f07f9129e0be851688cb0f1c39d40fb8fe2111407d836308c902a618c813305de02a2242c4850bed103625d8a228177047420680ba845708ac513440d897e126a1e3c17f066210ac216841f081a0f5c456868080e70f1c0398164894b060c3e344a18cba041432741ff843e07fa24fc5ef01f705f407d41d78d561e940eb86f688e3009c1a886410fe211c224ec0270d1a1ce4456873a88cb009c2378315071603d423283b28923124432040fb8bce175407d860a88e319bc32a861d0c5e051c1b18470892717dc2f385d506c613d2248c6650caa1724317806306c6145a242c7730d3e1e1432a86e30172075a14ec09b053911de127878682eb05d44fb4463849e23ba1d5c7fb08420eac3994037806e038a225c4630bde07a4365443388ee112a14bc44508660a5c35086ed090a) (q (ReplayFast.packedGroup 6 0xacc1a5843d0842014c169806300bd004e071803500ed003e0c888670242003c00f846104a10046003800b032206b4008880b100a035c06880d5022e07840a481c301c900460038191035a026423d806b002200ac00980890ff611bc21e838d07560fbc078804f0ca9004e0058007032206b4050809f08f6004c213821e805701ac0038191035a026423d802b00b20acc2f483e901920edc442827a80b3001c0c881ad074a069a015c0070022002c0c881ad0142027c23d8013043e01f401182ff0515004e18d808311da0b92008c06b012e0c14003819108f606b404c85e900ea0acc02c8011087a1fec1d582d3023a004c33740118bd206341b98441088e0e3c0158299049a0e84204893b051a0604008402b883e102c2f480c9072e0ebc015827a812f001c23d806b001606440d680a1013e17a403a821f084e038414980c9072e079c09e8871094501d647c800680d70c74003847b031a0c241828023000e064400581ad013e0284059404f811210ec20780ba804701ac03a400f86321444011400b8016001c40580bd001d007650281c0801f001c00589c9100a06440e08a05004204244c8400b80160c84007800b009e0c94487800d000e0a9419280c1012d003e00583210016013c192801d13be003c0a8800708f6025e2f4808904b6150421d840f08be0fcc25e84ad09050216194808080eb019c0a9404f800e064441c800b8016013c0838130809f002c00e800f0261002e027832300ea021404b80a30016020204bc04f05520762045c8e911c204dc46e4085863a013e03a80070322013c039c1a50379013e03a804f000e0a94007815104b6277c2a085e9010a12f41fb817f066201cc21540858a82117a027c075009e001c1528541010a117c1f9811d092101d600e80750232001c24480858592056a03ac007003a064400c848904b615041a9800708ea07d447c80bf012d013e15f803b008d012e10481d480430b141ae401d800e12244814019857e0d72003c0071356076c003401382b219c2003c00700ea004c00c8321084203ac010801d028e0224025824f009e1acc3d78781031e0aec1b482810831013e11580ba80971e5435087970ee6158420b884a803b1e243d988990f310066029802100321eec3da8401023a0b7a00cc7fb0842079c0448063009e13340fc4007800e0064100801300ea0874025801c80e7107c1f1836306921e242188290803b03ac00e80a70d7500760758421010a079c039808b0f761e2c00e87b881171fec21080fb03f205fc1e381990f0902163838701078e1c1203ac007003205ba039c7fb0f361dcc0ef879080c71e843da827103ce20aa02fc6e30dda226437d40538ff6108431786550cb619ac14081e70fb1004e02983210026014c192805f00c601cc25d837308821124205840508ae086c03a407380c6004c029832500be04941b3836d08921014220841f07f20fa42f4836f04ba04cc3b8878708ee11340e8822e80c7014c009832500be0dcc220856106e6110420f876b0ef2093c468405f86e61124202807306ce018c1b98449080a021422083f907d209743c987b10502017a042c25d0efd018e1f487750f1a0db4140844107f20c943cf805f849e08b2029c00700320874009805f00c60dcc224840500e6014c092807584ba1a72029c6a506ca014a039c6b104ba1a8a031c36706da111c224841b080a018c4258073020a09743c14073820a1dda031c449080a10fc1e5844107da0d9c0af83e900c6063c039825d03de16dc3d6812b036e02b41574073887e0f2c22083f906ce0fa43ba878d0f3a0a041b781b5039e0a3a031c13310e21bba02fc2ed06ce0db4250805f020a1124202825d0ca5017e1b68447071e17ec3344053820a1a52009c0070402004c025c2bd07c20d72009c053000e00641f48013043a012c02f86b503ce034a02fc36503ce17a412a404b8032087400986ff06ca0fa438186eb0dc2093c140836d08820fe411640138bd20fa4025805f00e6004c0bf8062802719dc009867c80c70d9425c87fd04e21bca02fc62b0c52189431182bb00c5014e029837d07d2012a029c053063a02a402f86ff00e721c4378405f863a0c6415f836500e6017c20886eb0cfe1bd409581fb1336110422383ed0782077408c817506ba04fc0cf8155123501ce1b286e1061e04ea02fc2cd1335014e1f4805306fa017c181861680bf014c1f48365142d014e18e86290c4a02dc316404b83ce0322013c3e3079a12ba010c6e30dda1bec2618704803b0aec140824f06d20d8c10940118c7618dc319861f06ca0e0a003c04b064200740138007039617a425582ab04a6033c00881e501121fec1f1838d079a0fbc0108485095e01cc3c2849b0915008635984af0f5d00460f280890ff619b430e86550cb619bc1ac8369031e0a0421b4007800e072c025801d004e109c1018021003e00440ff828a809f1ea426686648097001c025801d004e17a40e587fb009e0224213828b00a60674487818d086610a402f86cb098a1902029c2c700a6094c11e820c80bf11b42344053858e03a2027c0070096007401381cb084e080c01081670515012e00e81cb004e11141b1843d08d20a5c25585e901d60f8c20b805904a61274067831501ee022a00ec31d064a00740278089060a1fec21081cb0556012c21480530306) (ReplayFast.packedGroup 6 0x168415d830b0726051c08b8580813f08040e4810a813b0a240444097812e0a24044856d0ad217ac2b5406582061574032400d8ae2003403486630ca6027431f8905042a0ffc1f6848b0cb1003600682890ce1027600680750ce1020e0418200813725f43ed827d0149021e0858086812b0bd441d4089840218c42b3864707d203dc100863103d602240388a3081130d8c321408793c201fa037c89300fd003e138800e80db0df4001811500dd01261f482d10005007e024801e809b12ac026404f800e0a24043809500da18942c3804f05fa0c6c3688051050a02243ff4095813a1bd4312806d0da2060c2c3805102860f0c21a84ca80db026c08c804f09c60804006800b0dee20c440f86250da21bd404a86c100060d8c1f4813d04fe01b204dc1190bba080436081ed0c4a003437b800306c60fa402786d101360c6c40f827f0dea0254036409b8bba003437b82010d8207b431283e900061b4404f820f0b0e026c02885fd0169027e027804705ce1bcc1bc800306c60fa402782fd0c4a1bd40c1842e813b0804360407990220dd4409406d84de189433c86f10256060c46b848f0f85013e37786250402001c027800300da158403c406d812a01b2027c1c50da2189437780030432161c028808f12ba205c02d897d009d023e0e28191024e113a03cc4170cf201e442586f080f3003437b82f9011e01e204ac09d012a1bba04ec6c105ea0c8437a81830b0e063414486d10056014440940958d821bd40c18003118a0d0415b83250de501b603686c0811f0ddc1678231011e000c10c8587012a189402887ff00ae245a04ac11d0c49023e36886ef000608642c38031033e189402889f11041022617e8377038a0a24368862505fa161c02880310cf20c8437884b7019901b60368087801a1bda036c6f5030601b403cc2890da101b637a86f10cf204ac265842d077e0504028858680cb23d447982350ff10136095800480870ca42634041838a253201fc289000d000e003800300ea1c5a001c03f0d2a010436e81f106fa07ac1f488c100861dec4f6800303ee0d1c0a383dd0ef20f3c192890700f5010e01f869500821b740c781eb063a0c843bc8777057605ea020c00700821dec01f869503e6193c0be804306460c8409a8907030e249a021c64f02fa00fc34a82fd05f21dd43bb8907023a092c3f1404180820604196803f03d607cc1f4864f031a010c00b869506c21dd417a8907091e1f02021c3e903d6193c19681f3031a060408b80430f9601da021c119023a12cc3ba403f807e01061bd876a807f010c36e8007007e1dec1f481c5008100fe01f831d0ef1010e1f4837d00861dec02688690ef90136021877b03020df40f581f307d207140c684be80870df4003864f03d60fa428383ad0eea1ddc15a84c8807f001c01f80430c9e141c1d68775013a1dda01fc04307d21dec026803f0ef901360c0814706f207ac1af8451070a0dbc4ec841d07920d3416a825902c9010e185810e808306040f581f31312063408c87c500ed00fe3bd8181028e07340f9818d008100e6190848e800b010c002892f04b2095c036885280530bf41114005807e24c44c2892b007200141ca8029009a200a002c985000a24aa026c09f130a24ac12f8043926200fe01f8276800b0ed4002892c8073010c498807904fe01e40268853008624c449983431246055c0b0891b007223f2026c04d11be019406d8043126201e413f833f126501e6021803f1261019602680ff11bd010e032807900850196021804d11be03644418065100602bc450406d876224aa032c02d008701b402688df1142136c4958057100602bc44189290086214c07f80c501a2232c0478087125a0994032891b02da08fc044406d90a6248c05180a110a6136c4958923007a0254497806d040e055c48d81090351028e0b088fc8143136c4958057100624cc11e88a1015e21dc441404d809a200c02b892b00ba090c498825f013f00b4429404d809a20b201dc35b0075025e0068572812b0964429408984b224ba042c00b106101060c881c5008224e2041c30109b1006e0e4801b040102060e2815c80c7018c2b14077828a25d203ac289040101ce16e822280d7069408f40698eba0804389874905460d8c32680710a961692033c2370ff1018e1ec80f302221caa02cc1ad00b203e202fc0f7146101660038375035d013e0e289c48073001c01c804f022e014e15f887e809f04240294039893209dc01c8201021202ac027805382960c7c487404f822e24341ba83f0809305fc0be8596806b18cc31c863d098618d2019c36106c61942015c97d006200cc1e8401d87be00e400e88f880430bd41bb401f8ae206042b2401d8582066c0dd4017941a21ca00ac633040a18d2009c185000d00460f98172801f0a7c4ec400d86d6001a005c35b05820b0c0244007801a001c1928116800f003c0038191001601a415280170132109c006802107d220e400a83eb0879003e042800d800e0644006801d1009003600381910022004c19189fd00e6001c006800f04d6001c244800b00260c8c0618081002f019c46d400f80260c8c00b800e8027001c006819102ed003e003800d0016004415281f500ce040404a400d800e064426e831d000e002c008800f021a001c0058011001e003424481190322004c149808906ba))) (q (q (ReplayFast.packedGroup 6 0x12d400b82dd001d00661c881930206003404b80890aba09cc25a81a30076011c12d8351008a01843df850a802b0074004818d0022001c1bb8301091e000c44981ab12fa125c1f48103001a025c044855d096a09cc04c82b100270ffc20183ed071e25b400a4011800e0714501400f808a0292001c009000e003c008801300ea071439285930c6e0ddc04082fb00fe01440e28003011e116c10c805b102d004e0038075000e004c2478011001e1c942c986370d0a1c9c095800506ea000c025805104322192009c011001e001c00d80c70e4a18dc00c837507d2000c009819f051201fc4f8803100a21252009c00700360c94394872500b202640094019801e00440638019000e006c31b868506ee001417d807f00a2009c02c897d0fce04040a74027801e001c00d8637018e00441bb82fb00fe014400c8685000a016c3f381b310290066003801900430bbc1bb4019800e006c392802707d2000c02c8099064a1ca4009c35500950046003801300220ca400c84c7025e0254144883c8033004400382f50919004600e80130022003c0048007091e006200ec083000d006639586370d0a1c9c095800506ea212449340138026001a008c009000e006400980108033006c0c640118012001c26a800f000e0ddc18082010c6e1a140268726801f00240f988d5001e001c0088013838a116c00381c50042064409081310379004600788c7009e079400980070022123c00e801906ee05f4014812d034a0ae41fd84590af100a602b802f07a2048c02a4019803a001c008848f001e004c1228375092e046400c817d00f2229c05888e68023001c00782f5091a0ca4089400f918e013c0f2837d000e00a41ba83e9001e0464008801d074601aa013c007038a010c247401d83e60402008c01d07f5003e01488c703e6012401c803f005a0404008800f032e06b2008c00700520dd40e28049091e004c0f98101118e014c045800306c60fa402781e506fa00240088063030601b401385ce80a7002446a403f800e07142478375002607cc004812d02e20c9c0c540398052068401f807f12fa00e2024c0070052071402c8049051225f2024c029000e0124025c28900fd012600381c500b2068411880398fb600d6118800706ea00e2014c01303e60024003837700520bec01a845b05de01644be803d831a125a01ac00706ee00a417d805b0026031c03f805103e600240be818d00f100a6003800902b900762d682b505a5004e0f98009000e003400e865f0026184c1f4800306c600a41bb8035057a0c94424866103d613d41bc804f00ee0e9408c8058806b000c1f4801d0cbe001c32e83250cc20de40f582d1013900a600e865f000e0bd417d865d01120094027837d03ca0122012c00705f60bd41ba80090326026c4864013803a197c00381c50026013c1bb802106fa079417d865d0092022200ec4b10012001c17480250c2607140ae801d08b5009601288c7009d00960f881e503e600240068025109207da012c1e506fa0f6c1f4800306c60f8a007c0c301b90026003802506ea0c840038025038a123c04f8029001e002401a8389007e088c19b803d00ba088c081812d012e157410b8052807b003c03f80070052002404f897d025a019201ac0290551003e003802505fa002418d82e700ae0714179848f10620b0c1ad82b3013e00a408184e510f600d40bc803d0096019c0dc8515023e003c0a38291084a0f240b189210272203a033c103023e025a02fc55d00cd012e18d82fd05ce0a2443b403d939202440f14035800e00940e2800906360bf4173834504760bcc2478057025a025c04f8029020621dc08f40298012001c04f8029010a0bf403e8022805300a40038317022e00d4144805c806b00f4003803500960a2403f803984ee039a01ac007004a06840cb8387013e030c06f4029800e00941ba8007004a071401c8009005200d42da8344806b001c04f833d0a9e061a014c007063a045c2f483890526027c04b8033006a07ac02f8028807b00941ba80068053000c32b865d09861982004c03f04ee001c01281c5007e027c0cf8031007a0694014830d002e01fc037831b063a082c004403d804a067c0038209051200f4112405391361fdc057887c808307c414340298622039a012c00702160e44003802504ce042c1bb82fd044602940434025804a001c19c8376804b001c0858087005200944be80a48053001c085802906ed003e02780410b160c7402980070b1a003c03a857e801f07ac0c08487001d014e1b18582808316140038289002e09842c1402783ca009a00cc57905fa0c0417a85b30b5e025c1b4812b0402164c0c1813f077a0f2c20a807b115a013c02985b0802f01042d18017063a01a200bc0070402164404b81830082168c0f580170b0200642ba8459064a168200cc32d031a164404b81830082168c0e2819100e2253400c830680e3010419285a2802f005c0098574802f0cb40c68591036207ac04b81830082168c038807f064a0c642d080a9071204ac14987c1002d01060208575012e0284034887308560f4c100859107ce028c2c04041812e0284034817f000e01fc05385a105ea071c0c68040814f025c050806910e610ac20f83d7103a05142c040a38616045a050c0a7014602841008590814f0d8c2cd40a3853e1672050c1eb0642) (ReplayFast.packedGroup 4 0x24015809505c60634005c48f004609fc096800b001900560038001039200240d2818d06ea0014018810104fa0ae40738016800b0004002819f13e2004e16d835c800b0014007c209053606b2006c10300be0222002c0110002000c247805706b606840cb81930186088c003800106ea072400482e1031a0e1c09680df012e040c15c4003800e0dd407c89e510721f4c113805880030044004800706ee003c00d82f505f601fc0098015001a000400f818d07aa01cc24b40018022001c1bb800f0026003417a82fb00fe01443f38015000a0ba40018019103609a413a800110290066007800706ee0bec004827c801b001c1bb800f05ea0bec03f80110036000c004800d012e09cc1f4803300420064313863903ca010430a40198012003400c801c8043001c1bb82f505f6009403f401d84e6188430f845507fe26ea00cc009001a0df442e81e5025218ca00ac021000d004e00382fb00b625f402c400f800e00240ae80070022123c1bb8003001200741808391001e0b740d7809907d2063424b800d011209b400982ac801f0074008800f000e0ddc1808009008a0e442478003031a02940448017011a125c10182d91126068c10684b50736092407781bf052a2032007c01d0012001c008848f06ee0c0400a83910006006401e81030346)) (q (ReplayFast.packedGroup 3 0x2240bf8068800700140bc80110002001c1ba81c900120054001835b0342065c02c848f001600ac17182e104fe04b41c380370019002e11180110002000c0d08059001201fc003848f000a05e41ba805d025a085c13681888007001c00081c9002200140bc83750016003c02b80030fb6113c24783a9025a019a007c00b000e00041ba800900ba0caa005c011000200140bc800706ea0724004802b001e025400582e2802b0004003837508e627244be80010326001c1ba800900fe1f6c0494005800a000400383750392005403f801702d2014c4a9894f0466254200bc0350001005600a8005000e00041ba81c90022) (ReplayFast.packedGroup 1 0x38289000e00041ba80090006067c018800513e20caa002c0010006067c0188005000e0dd400480130126)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15662 : (runProg 6 (evenMask 217) (s15662,get4 s15662 0) p15662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h22 h28 h38 h52 h64 h72 h76 h84 h90 h94 h95 h106 h107 h108 h127 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u38 (R u22 Z2792 22) 38) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u105 := (R u111 (R u108 (R u107 Z2216 107) 108) 111)
  have u99 := (R u111 (R u108 (R u107 Z2220 107) 108) 111)
  have u75 := (R u111 (R u108 (R u107 Z2222 107) 108) 111)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u127 (R u111 (R u107 Z2433 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2439 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2446 107) 111) 127)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s15662 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6806,(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3760,(R Z5040 u112 112)⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R Z7080 u52 52),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,(R u57 Z2089 57),(R Z4030 u76 76),Z5429⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R Z7499 u52 52),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112)⟩,Z2706,(R Z4484 u109 109),Z5579⟩,⟨(R u22 Z1197 22),(R u62 Z3183 62),(R Z4814 u76 76),(R Z5777 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6861 u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1754,Z3805,(R (R Z5105 u84 84) u106 106)⟩,⟨⟨(R u90 Z483 90),(R (R Z7217 u28 28) u75 75),(R u90 Z483 90),(R u90 Z483 90)⟩,(R u62 Z2364 62),(R Z4132 u84 84),(R Z5486 u109 109)⟩,⟨⟨(R u90 Z899 90),(R Z7576 u52 52),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u127 (R u119 Z2856 119) 127),(R Z4578 u106 106),(R Z5615 u106 106)⟩,⟨(R u90 Z1317 90),Z3415,(R Z4844 u76 76),(R Z5841 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u108 Z1861 108),Z3859,(R Z5125 u84 84)⟩,⟨⟨(R Z650 u109 109),Z7308,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u121 Z2541 121),(R Z4330 u106 106),(R Z5514 u112 112)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R Z7650 u28 28) u52 52),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,Z2920,(R Z4660 u112 112),(R (R Z5665 u106 106) u112 112)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z3512,(R Z4907 u84 84),Z6405⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6995 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R u38 Z1945 38) u54 54),Z3898,(R (R Z5174 u84 84) u112 112)⟩,⟨⟨(R Z702 u94 94),(R Z7421 u52 52),(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z2608 u122 122),(R Z4394 u112 112),(R Z5548 u106 106)⟩,⟨⟨(R u22 Z1088 22),(R Z7754 u28 28),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4747 u76 76),Z5694⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3619,Z4974,(R Z6748 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6816 u52 52),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z1695 65),Z3775,Z5049⟩,⟨⟨(R u7 Z339 7),(R Z7132 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u108 (R u107 Z2276 107) 108),(R Z4052 u84 84),Z5439⟩,⟨⟨(R u65 Z843 65),(R Z7510 u52 52),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2717 u84 84),Z4492,(R Z5588 u106 106)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4820 u76 76),(R Z5784 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6885,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1763 u102 102) u106 106),Z3826,(R Z5110 u84 84)⟩,⟨⟨Z514,(R (R Z7246 u52 52) u75 75),Z514,Z514⟩,(R (R (R (R Z2396 u102 102) u106 106) u109 109) u112 112),(R (R Z4150 u84 84) u106 106),(R Z5491 u112 112)⟩,⟨⟨Z922,(R (R Z7588 u28 28) u95 95),Z922,Z922⟩,(R u127 (R u119 Z2869 119) 127),(R (R Z4624 u109 109) u112 112),(R Z5634 u112 112)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z3425,(R (R Z4866 u76 76) u106 106),(R Z5848 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1871,Z3863,(R Z5132 u84 84)⟩,⟨⟨Z654,Z7320,Z654,Z654⟩,(R u121 Z2550 121),(R Z4342 u112 112),Z5518⟩,⟨⟨Z1067,(R (R Z7690 u28 28) u99 99),Z1067,Z1067⟩,(R u57 Z2935 57),Z4674,(R Z5669 u106 106)⟩,⟨(R u90 Z1433 90),Z3534,(R Z4919 u84 84),(R Z6497 u95 95)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7007 u52 52) u95 95),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z2035,(R (R Z3978 u76 76) u84 84),(R Z5180 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z7442 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2613,Z4408,(R Z5562 u109 109)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7825 u52 52) u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z3033 57),(R (R (R Z4758 u76 76) u84 84) u106 106),Z5703⟩,⟨(R u62 Z1510 62),Z3675,Z4986,(R (R Z6762 u52 52) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6829 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u38 Z1713 38),Z3782,(R (R Z5092 u84 84) u106 106)⟩,⟨⟨(R u65 Z418 65),(R Z7173 u75 75),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z2319 u47 47),(R Z4084 u106 106),(R Z5446 u109 109)⟩,⟨⟨(R u65 Z851 65),(R Z7520 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2744 u54 54),Z4508,Z5594⟩,⟨(R u121 (R u90 Z1265 90) 121),Z3337,(R Z4826 u76 76),(R (R Z5821 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6896,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1818,Z3830,(R Z5115 u84 84)⟩,⟨⟨Z551,(R (R Z7252 u28 28) u75 75),Z551,Z551⟩,(R (R Z2480 u44 44) u64 64),(R (R Z4164 u84 84) u112 112),Z5496⟩,⟨⟨(R Z966 u84 84),(R Z7592 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z4638 u109 109),Z5640⟩,⟨Z1341,Z3443,(R (R Z4885 u76 76) u112 112),Z5857⟩⟩,⟨⟨⟨Z161,Z6959,Z161,Z161⟩,(R (R (R Z1919 u102 102) u103 103) u109 109),Z3873,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨Z679,(R Z7334 u95 95),Z679,Z679⟩,(R (R Z2581 u52 52) u54 54),Z4350,(R Z5525 u112 112)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7716 u52 52) u99 99),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u57 Z2942 57),Z4698,(R Z5682 u109 109)⟩,⟨Z1455,Z3589,Z4960,(R Z6551 u28 28)⟩⟩,⟨⟨⟨(R u38 (R u22 Z266 22) 38),Z7053,(R u38 (R u22 Z266 22) 38),(R u38 (R u22 Z266 22) 38)⟩,(R u38 Z2044 38),(R Z3998 u76 76),(R Z5190 u84 84)⟩,⟨⟨Z770,(R Z7448 u28 28),Z770,Z770⟩,(R (R Z2663 u99 99) u123 123),(R Z4430 u106 106),(R Z5567 u112 112)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z4765 u76 76) u84 84),(R (R Z5765 u106 106) u109 109)⟩,⟨Z1554,Z3712,Z4998,Z6781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z6841 u28 28) u99 99),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1726,Z3787,(R Z5098 u84 84)⟩,⟨⟨Z440,(R (R Z7192 u28 28) u75 75),Z440,Z440⟩,(R u62 (R u38 Z2356 38) 62),Z4108,(R Z5468 u106 106)⟩,⟨⟨Z864,Z7567,Z864,Z864⟩,(R u126 Z2803 126),(R (R Z4564 u106 106) u112 112),(R Z5611 u106 106)⟩,⟨(R u121 Z1274 121),Z3384,(R Z4836 u76 76),(R Z5833 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6912 u75 75),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1831,Z3837,(R Z5121 u84 84)⟩,⟨⟨Z609,(R Z7278 u75 75),Z609,Z609⟩,(R u57 Z2515 57),(R Z4182 u84 84),Z5504⟩,⟨⟨Z973,(R Z7633 u28 28),Z973,Z973⟩,(R u119 Z2910 119),(R Z4650 u112 112),Z5645⟩,⟨(R (R Z1389 u95 95) u123 123),Z3501,(R Z4892 u76 76),Z5866⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z6980 u52 52),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,(R u38 Z1928 38),Z3877,(R (R Z5169 u84 84) u109 109)⟩,⟨⟨Z689,(R Z7357 u28 28),Z689,Z689⟩,Z2590,Z4364,Z5530⟩,⟨⟨(R u22 Z1081 22),(R Z7742 u28 28),(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R u57 Z2948 57),Z4722,(R Z5687 u112 112)⟩,⟨Z1472,Z3614,(R Z4969 u106 106),Z6726⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z7071,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R Z4020 u76 76) u109 109),(R Z5424 u112 112)⟩,⟨⟨Z779,Z7489,Z779,Z779⟩,Z2697,Z4464,Z5574⟩,⟨Z1182,(R u62 (R u57 Z3129 57) 62),(R (R Z4806 u76 76) u112 112),(R (R Z5770 u106 106) u112 112)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3735,(R Z5034 u109 109),(R Z6791 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z6808 u28 28),(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),Z3761,Z5044⟩,⟨⟨(R u7 Z335 7),(R Z7097 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z2157 u44 44),(R Z4036 u76 76),(R Z5433 u106 106)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z7501,(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,Z2709,(R Z4486 u112 112),Z5581⟩,⟨Z1200,(R u62 Z3193 62),(R (R Z4816 u76 76) u106 106),(R Z5780 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6867 u52 52) u99 99),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1759 u102 102) u106 106),Z3806,(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z7222 u75 75),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R u62 (R u38 Z2365 38) 62),(R Z4136 u84 84),(R Z5488 u112 112)⟩,⟨⟨(R u90 Z910 90),(R Z7578 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u127 (R u119 Z2860 119) 127),(R Z4582 u106 106),(R Z5630 u109 109)⟩,⟨(R u90 Z1322 90),Z3417,(R Z4845 u76 76),(R Z5844 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6922 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u108 Z1862 108),Z3860,(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z7309,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R u121 Z2542 121),(R Z4332 u106 106),Z5515⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z7654 u95 95),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2923,(R Z4662 u112 112),(R Z5666 u106 106)⟩,⟨(R u90 Z1421 90),Z3515,(R Z4908 u84 84),Z6431⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6996 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R u38 Z1950 38) u54 54),Z3927,(R (R Z5175 u84 84) u112 112)⟩,⟨⟨(R Z703 u94 94),Z7423,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z2610 u122 122),(R Z4396 u112 112),(R Z5549 u106 106)⟩,⟨⟨(R (R u22 Z1098 22) u54 54),(R (R Z7761 u28 28) u52 52),(R (R u22 Z1098 22) u54 54),(R (R u22 Z1098 22) u54 54)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4748 u76 76),Z5695⟩,⟨(R (R Z1498 u94 94) u125 125),Z3620,Z4975,(R Z6752 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6818,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u65 Z1704 65),Z3776,Z5052⟩,⟨⟨(R u7 Z341 7),Z7146,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R u108 (R (R Z2294 u76 76) u106 106) 108) u112 112),Z4064,Z5440⟩,⟨⟨(R u65 Z845 65),(R Z7512 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2719,Z4494,(R Z5590 u109 109)⟩,⟨(R (R Z1233 u72 72) u84 84),Z3317,(R Z4822 u76 76),(R Z5786 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6889,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1764 u102 102) u106 106),Z3827,(R Z5111 u84 84)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z7248 u28 28) u75 75) u95 95),(R Z519 u43 43),(R Z519 u43 43)⟩,Z2469,(R (R Z4158 u84 84) u109 109),(R Z5492 u112 112)⟩,⟨⟨Z926,(R Z7589 u28 28),Z926,Z926⟩,(R u119 (R Z2874 u103 103) 119),(R Z4628 u109 109),(R Z5635 u112 112)⟩,⟨(R (R u90 Z1338 90) u122 122),Z3427,(R (R (R Z4876 u76 76) u109 109) u112 112),(R Z5850 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u38 Z1874 38),Z3864,(R Z5134 u84 84)⟩,⟨⟨Z657,(R Z7322 u28 28),Z657,Z657⟩,(R u121 Z2551 121),(R Z4344 u112 112),Z5519⟩,⟨⟨(R Z1070 u86 86),(R Z7692 u28 28),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u57 Z2938 57),Z4680,(R Z5670 u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),Z3572,Z4952,(R Z6525 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7042 u75 75),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z2038,(R (R Z3980 u76 76) u84 84),(R Z5181 u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z7444 u28 28) u95 95),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2629,Z4412,(R Z5563 u109 109)⟩,⟨(R u7 Z1146 7),Z3071,(R (R (R Z4760 u76 76) u84 84) u109 109),(R (R (R Z5761 u106 106) u109 109) u112 112)⟩,⟨(R u62 (R u22 Z1515 22) 62),Z3707,Z4987,Z6764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6837 u52 52),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1720,Z3783,(R (R Z5095 u84 84) u112 112)⟩,⟨⟨(R u65 Z421 65),(R Z7174 u75 75),(R u65 Z421 65),(R u65 Z421 65)⟩,Z2348,(R Z4092 u109 109),Z5450⟩,⟨⟨(R u65 Z853 65),(R Z7523 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u119 Z2758 119),(R (R Z4558 u106 106) u109 109),Z5595⟩,⟨(R u121 (R u90 Z1268 90) 121),Z3341,(R (R Z4831 u76 76) u112 112),(R Z5825 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6901 u75 75),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1819,Z3831,(R (R Z5117 u84 84) u106 106)⟩,⟨⟨Z557,(R Z7266 u75 75),Z557,Z557⟩,Z2507,(R Z4166 u84 84),Z5497⟩,⟨⟨(R Z967 u84 84),(R (R Z7595 u28 28) u52 52),(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z4640 u109 109),Z5641⟩,⟨Z1358,Z3454,(R (R Z4886 u76 76) u112 112),Z5858⟩⟩,⟨⟨⟨Z163,(R Z6961 u28 28),Z163,Z163⟩,(R (R (R Z1921 u102 102) u103 103) u109 109),Z3874,(R (R Z5154 u84 84) u106 106)⟩,⟨⟨Z680,Z7337,Z680,Z680⟩,(R (R Z2582 u52 52) u54 54),Z4356,Z5526⟩,⟨⟨(R u22 Z1077 22),(R Z7725 u52 52),(R u22 Z1077 22),(R u22 Z1077 22)⟩,(R u57 Z2943 57),Z4702,(R Z5683 u109 109)⟩,⟨Z1461,Z3591,Z4963,Z6719⟩⟩,⟨⟨⟨(R u38 (R u22 Z267 22) 38),Z7056,(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,Z2047,(R Z4002 u76 76),Z5418⟩,⟨⟨Z771,(R Z7466 u52 52),Z771,Z771⟩,Z2693,(R Z4438 u109 109),(R Z5568 u112 112)⟩,⟨(R u71 Z1167 71),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z4766 u76 76) u84 84),(R (R Z5766 u106 106) u109 109)⟩,⟨Z1606,Z3713,(R (R Z5014 u106 106) u112 112),Z6782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6843 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u38 Z1729 38),Z3789,(R Z5099 u84 84)⟩,⟨⟨Z453,(R Z7194 u75 75),Z453,Z453⟩,(R u62 Z2358 62),Z4112,(R Z5469 u106 106)⟩,⟨⟨Z868,(R Z7568 u28 28),Z868,Z868⟩,(R u126 Z2809 126),(R Z4570 u106 106),(R Z5612 u106 106)⟩,⟨(R u121 Z1276 121),Z3385,(R (R Z4839 u76 76) u106 106),(R Z5835 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6918,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u108 Z1855 108),Z3840,(R Z5122 u84 84)⟩,⟨⟨Z620,Z7295,Z620,Z620⟩,(R u57 Z2518 57),(R Z4184 u84 84),Z5506⟩,⟨⟨Z976,(R Z7641 u52 52),Z976,Z976⟩,(R u119 Z2911 119),(R Z4652 u112 112),Z5648⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),Z3503,(R Z4896 u76 76),Z5869⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z6983 u95 95),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u38 Z1931 38),Z3878,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨Z693,Z7399,Z693,Z693⟩,Z2596,Z4376,(R (R Z5543 u106 106) u109 109)⟩,⟨⟨(R u22 Z1082 22),(R Z7743 u28 28),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R u121 Z2962 121),Z4724,(R Z5689 u112 112)⟩,⟨Z1490,Z3615,(R Z4971 u109 109),Z6737⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7072 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R (R (R Z2080 u72 72) u102 102) u103 103) u112 112),(R (R Z4022 u76 76) u112 112),Z5425⟩,⟨⟨Z780,Z7490,Z780,Z780⟩,Z2700,(R Z4474 u106 106),Z5575⟩,⟨Z1189,(R u62 (R u57 Z3130 57) 62),(R Z4809 u76 76),(R (R Z5771 u106 106) u112 112)⟩,⟨(R Z1630 u64 64),Z3738,(R Z5037 u112 112),Z6794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6811 u99 99),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z1663 1),Z3762,Z5045⟩,⟨⟨(R u7 Z336 7),(R Z7105 u52 52),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z2159 u44 44),(R Z4038 u76 76),(R Z5436 u112 112)⟩,⟨⟨(R u1 Z823 1),(R Z7503 u95 95),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2714 u84 84),(R Z4488 u112 112),Z5582⟩,⟨Z1201,(R (R u62 (R Z3194 u54 54) 62) u64 64),(R (R Z4818 u76 76) u109 109),(R Z5781 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6869,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1760 u102 102) u106 106),Z3809,(R (R Z5108 u84 84) u112 112)⟩,⟨⟨Z496,(R Z7232 u75 75),Z496,Z496⟩,(R u62 Z2367 62),(R Z4138 u84 84),(R Z5489 u112 112)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z7581 u99 99),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u127 (R u119 Z2862 119) 127),(R Z4584 u106 106),(R Z5632 u112 112)⟩,⟨(R u90 Z1328 90),Z3422,(R Z4846 u76 76),(R Z5845 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6923 u95 95),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u108 Z1864 108),Z3861,(R (R Z5130 u84 84) u109 109)⟩,⟨⟨Z652,(R Z7311 u95 95),Z652,Z652⟩,(R u121 Z2544 121),(R Z4338 u109 109),Z5516⟩,⟨⟨Z1023,(R (R Z7688 u28 28) u95 95),Z1023,Z1023⟩,(R Z2930 u128 128),(R Z4666 u112 112),(R Z5667 u106 106)⟩,⟨(R u90 Z1424 90),Z3528,(R (R Z4914 u84 84) u112 112),(R Z6493 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6999 u28 28) u52 52),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1984 7),(R Z3947 u112 112),(R (R Z5176 u84 84) u112 112)⟩,⟨⟨(R Z704 u94 94),(R Z7424 u28 28),(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z2611 u122 122),Z4400,(R (R Z5559 u109 109) u112 112)⟩,⟨⟨(R (R u22 Z1100 22) u54 54),(R (R Z7801 u52 52) u99 99),(R (R u22 Z1100 22) u54 54),(R (R u22 Z1100 22) u54 54)⟩,(R u57 Z3020 57),(R (R Z4755 u76 76) u84 84),Z5696⟩,⟨(R u62 Z1504 62),Z3642,Z4976,(R Z6753 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6820 u95 95),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1706 u99 99) u105 105),Z3778,Z5054⟩,⟨⟨(R u1 Z389 1),Z7147,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z2316 u47 47),Z4068,Z5441⟩,⟨⟨(R u65 Z847 65),(R Z7513 u95 95),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2740 u54 54) u55 55),Z4500,(R Z5591 u112 112)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u86 86),Z3319,(R Z4823 u76 76),(R (R Z5817 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6893,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1787 u43 43),Z3828,(R Z5112 u84 84)⟩,⟨⟨Z547,(R (R Z7249 u28 28) u75 75),Z547,Z547⟩,(R (R (R Z2475 u44 44) u47 47) u64 64),(R (R Z4160 u84 84) u109 109),Z5494⟩,⟨⟨Z943,(R (R Z7590 u28 28) u99 99),Z943,Z943⟩,Z2878,(R Z4630 u109 109),(R Z5636 u112 112)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z3439,(R (R Z4883 u76 76) u112 112),Z5854⟩⟩,⟨⟨⟨Z141,(R Z6950 u95 95),Z141,Z141⟩,(R u38 Z1877 38),Z3866,(R Z5135 u84 84)⟩,⟨⟨Z663,(R Z7330 u52 52),Z663,Z663⟩,Z2556,Z4346,(R Z5522 u106 106)⟩,⟨⟨(R Z1072 u86 86),(R (R Z7695 u28 28) u52 52),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u57 Z2939 57),Z4686,(R (R Z5680 u109 109) u112 112)⟩,⟨Z1447,Z3574,(R Z4956 u106 106),(R Z6527 u52 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7043 u28 28) u75 75),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u38 Z2041 38),(R Z3990 u76 76),(R Z5185 u84 84)⟩,⟨⟨(R u7 Z722 7),(R (R Z7446 u28 28) u99 99),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z2635 u52 52) u55 55),Z4416,(R Z5564 u109 109)⟩,⟨(R u71 Z1158 71),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z4761 u76 76) u84 84) u112 112),(R (R Z5762 u106 106) u109 109)⟩,⟨(R u62 Z1516 62),Z3708,Z4988,Z6767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6839 u28 28) u95 95),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u38 Z1723 38),Z3784,(R Z5096 u84 84)⟩,⟨⟨(R u65 Z430 65),(R Z7176 u75 75),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u62 Z2351 62),(R Z4096 u112 112),(R (R Z5466 u106 106) u112 112)⟩,⟨⟨(R u65 Z854 65),(R (R Z7537 u52 52) u95 95),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2770 u125 125),(R (R Z4560 u106 106) u109 109),Z5596⟩,⟨(R u121 (R u90 Z1270 90) 121),Z3351,(R Z4834 u76 76),(R Z5826 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6909 u75 75),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1822,Z3832,(R (R Z5119 u84 84) u109 109)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z7267 u75 75),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u57 Z2509 57),(R Z4176 u84 84),Z5500⟩,⟨⟨(R Z968 u84 84),(R Z7610 u52 52),(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4642 u109 109),Z5643⟩,⟨(R Z1363 u28 28),Z3470,(R (R Z4887 u76 76) u112 112),Z5860⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z6965,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,(R (R Z1923 u103 103) u109 109),Z3875,(R (R Z5155 u84 84) u106 106)⟩,⟨⟨Z683,Z7338,Z683,Z683⟩,(R Z2585 u54 54),Z4358,Z5527⟩,⟨⟨(R u22 Z1078 22),(R (R Z7736 u28 28) u95 95),(R u22 Z1078 22),(R u22 Z1078 22)⟩,(R u57 Z2945 57),Z4714,(R Z5684 u109 109)⟩,⟨Z1469,Z3593,Z4964,Z6723⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R Z7058 u28 28),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,Z2048,(R (R Z4010 u76 76) u106 106),(R Z5421 u106 106)⟩,⟨⟨Z774,(R (R Z7472 u52 52) u99 99),Z774,Z774⟩,Z2694,(R Z4442 u112 112),(R Z5569 u112 112)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R u108 Z3117 108),(R Z4801 u76 76),(R (R Z5768 u106 106) u112 112)⟩,⟨Z1614,Z3715,(R Z5018 u106 106),(R Z6783 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6857,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1732,Z3801,(R Z5100 u84 84)⟩,⟨⟨(R Z461 u26 26),(R (R Z7200 u52 52) u75 75),(R Z461 u26 26),(R Z461 u26 26)⟩,(R u62 Z2360 62),Z4116,(R Z5470 u106 106)⟩,⟨⟨(R u22 Z877 22),Z7572,(R u22 Z877 22),(R u22 Z877 22)⟩,(R u127 (R u119 Z2853 119) 127),(R Z4574 u106 106),(R Z5613 u106 106)⟩,⟨(R u121 Z1277 121),Z3412,(R (R Z4842 u76 76) u112 112),(R Z5838 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6919,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u108 Z1858 108),Z3854,(R Z5123 u84 84)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z7297 u28 28),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,(R u121 Z2535 121),Z4316,(R Z5511 u106 106)⟩,⟨⟨Z982,(R Z7646 u28 28),Z982,Z982⟩,(R u119 Z2914 119),(R Z4654 u112 112),Z5650⟩,⟨(R (R Z1391 u75 75) u123 123),Z3508,(R Z4899 u76 76),(R Z6309 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z6990 u52 52),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,(R u38 Z1933 38),Z3879,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R Z699 u94 94),(R Z7409 u52 52),(R Z699 u94 94),(R Z699 u94 94)⟩,Z2602,(R Z4384 u106 106),(R (R Z5544 u106 106) u112 112)⟩,⟨⟨(R u22 Z1084 22),(R (R Z7746 u28 28) u52 52),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),(R (R Z4733 u76 76) u84 84),(R Z5690 u112 112)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3616,(R Z4972 u112 112),(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z7074,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z4024 u76 76) u112 112),Z5427⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R Z7491 u28 28),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,Z2703,(R Z4476 u106 106),Z5577⟩,⟨(R u22 Z1193 22),(R u62 (R u57 Z3131 57) 62),(R Z4811 u76 76),(R (R Z5772 u106 106) u112 112)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3758,(R Z5038 u112 112),(R Z6796 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6813,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u65 Z1692 65),Z3763,Z5048⟩,⟨⟨(R u7 Z338 7),(R Z7126 u52 52),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z2162 u44 44),(R Z4042 u76 76),Z5437⟩,⟨⟨(R u65 Z840 65),Z7506,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2715 u84 84),Z4490,Z5584⟩,⟨(R (R (R Z1229 u72 72) u84 84) u86 86),(R u126 Z3207 126),(R (R Z4819 u76 76) u112 112),(R Z5783 u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6876 u52 52),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1762 u106 106),Z3823,(R Z5109 u84 84)⟩,⟨⟨Z499,(R (R Z7238 u28 28) u75 75),Z499,Z499⟩,(R u62 (R u38 Z2368 38) 62),(R Z4142 u84 84),(R Z5490 u112 112)⟩,⟨⟨Z919,(R Z7586 u52 52),Z919,Z919⟩,(R u127 (R u119 Z2866 119) 127),(R (R Z4622 u109 109) u112 112),(R Z5633 u112 112)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z3424,(R (R (R Z4861 u76 76) u106 106) u112 112),(R Z5847 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1867 u99 99),Z3862,(R (R Z5131 u84 84) u112 112)⟩,⟨⟨Z653,(R Z7318 u52 52),Z653,Z653⟩,(R u121 Z2547 121),(R Z4340 u109 109),Z5517⟩,⟨⟨(R u22 Z1032 22),(R Z7689 u28 28),(R u22 Z1032 22),(R u22 Z1032 22)⟩,(R u57 Z2933 57),(R Z4668 u112 112),(R Z5668 u106 106)⟩,⟨Z1427,Z3531,(R Z4918 u84 84),(R Z6495 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7003 u95 95),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z2030,(R Z3976 u76 76),(R Z5178 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z7434 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z2612 u122 122),Z4404,(R Z5560 u109 109)⟩,⟨⟨(R u7 Z1135 7),(R Z7810 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z3022 57),(R (R Z4756 u76 76) u84 84),Z5698⟩,⟨(R u62 (R u22 Z1509 22) 62),Z3644,Z4977,(R (R Z6754 u28 28) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6827 u52 52),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1712,Z3780,(R Z5089 u84 84)⟩,⟨⟨(R u1 Z398 1),Z7158,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z2318 u47 47),Z4076,(R Z5444 u106 106)⟩,⟨⟨(R u65 Z849 65),Z7517,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2741 u54 54) u55 55),Z4502,Z5592⟩,⟨(R u57 Z1248 57),Z3335,(R Z4824 u76 76),(R (R Z5819 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6895,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1790 u43 43),Z3829,(R Z5113 u84 84)⟩,⟨⟨Z548,(R (R (R Z7250 u28 28) u75 75) u99 99),Z548,Z548⟩,(R (R (R Z2477 u44 44) u47 47) u64 64),(R (R Z4162 u84 84) u112 112),Z5495⟩,⟨⟨(R Z964 u84 84),(R Z7591 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z4636 u109 109),Z5638⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z3441,(R (R Z4884 u76 76) u112 112),Z5855⟩⟩,⟨⟨⟨Z155,(R Z6957 u52 52),Z155,Z155⟩,(R u38 Z1879 38),Z3868,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨⟨Z675,Z7332,Z675,Z675⟩,Z2560,Z4348,(R Z5524 u109 109)⟩,⟨⟨(R Z1073 u86 86),(R Z7710 u52 52),(R Z1073 u86 86),(R Z1073 u86 86)⟩,(R u57 Z2940 57),Z4688,(R Z5681 u109 109)⟩,⟨Z1450,Z3575,(R Z4959 u112 112),(R Z6549 u28 28)⟩⟩,⟨⟨⟨(R u38 (R u22 Z263 22) 38),(R (R Z7051 u52 52) u75 75),(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,(R u38 Z2042 38),(R Z3994 u76 76),(R Z5188 u84 84)⟩,⟨⟨Z758,(R Z7447 u28 28),Z758,Z758⟩,(R u119 Z2646 119),Z4422,(R Z5566 u112 112)⟩,⟨(R u71 Z1161 71),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4764 u76 76) u84 84),(R (R Z5764 u106 106) u109 109)⟩,⟨(R u62 (R u22 Z1520 22) 62),Z3710,Z4989,Z6780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6840 u28 28),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u38 Z1724 38),Z3786,(R Z5097 u84 84)⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z7191 u75 75),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,(R u62 Z2354 62),Z4100,(R Z5467 u106 106)⟩,⟨⟨(R u65 Z856 65),(R Z7544 u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u126 Z2800 126),(R (R Z4562 u106 106) u112 112),(R (R Z5610 u106 106) u112 112)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3355,(R Z4835 u76 76),(R Z5830 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6911 u75 75),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1825,Z3833,(R (R Z5120 u84 84) u112 112)⟩,⟨⟨Z599,(R (R (R Z7276 u52 52) u75 75) u99 99),Z599,Z599⟩,(R u57 Z2512 57),(R Z4178 u84 84),Z5501⟩,⟨⟨Z971,(R Z7621 u52 52),Z971,Z971⟩,(R u119 Z2908 119),(R Z4644 u109 109),Z5644⟩,⟨(R Z1365 u28 28),Z3471,(R Z4891 u76 76),Z5864⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z6976,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u38 Z1925 38),Z3876,(R (R (R Z5165 u84 84) u109 109) u112 112)⟩,⟨⟨Z685,(R Z7341 u52 52),Z685,Z685⟩,(R (R Z2586 u52 52) u54 54),Z4362,Z5528⟩,⟨⟨(R u22 Z1079 22),(R (R Z7741 u28 28) u99 99),(R u22 Z1079 22),(R u22 Z1079 22)⟩,(R u57 Z2946 57),Z4716,(R Z5685 u109 109)⟩,⟨Z1470,Z3594,Z4966,Z6725⟩⟩,⟨⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z7070,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,(R (R (R (R Z2078 u72 72) u102 102) u103 103) u112 112),(R (R Z4018 u76 76) u109 109),(R Z5423 u109 109)⟩,⟨⟨Z777,(R Z7481 u52 52),Z777,Z777⟩,Z2695,Z4462,(R Z5570 u112 112)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R Z4803 u76 76) u106 106),(R (R Z5769 u106 106) u112 112)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3733,(R Z5019 u106 106),Z6785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6858,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1741,Z3803,(R Z5102 u84 84)⟩,⟨⟨(R u90 Z472 90),(R Z7203 u75 75),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u62 (R u38 Z2362 38) 62),(R Z4130 u84 84),(R Z5471 u106 106)⟩,⟨⟨Z880,Z7573,Z880,Z880⟩,(R u119 Z2855 119),(R Z4576 u106 106),(R Z5614 u106 106)⟩,⟨(R u90 Z1316 90),Z3413,(R Z4843 u76 76),(R Z5839 u112 112)⟩⟩,⟨⟨⟨Z88,Z6920,Z88,Z88⟩,(R u108 Z1859 108),Z3858,(R Z5124 u84 84)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z7307,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,(R u121 Z2538 121),Z4322,(R Z5513 u109 109)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z7647 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2916,(R Z4658 u112 112),(R (R Z5664 u106 106) u109 109)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),Z3510,(R Z4901 u76 76),Z6329⟩⟩,⟨⟨⟨Z194,(R Z6993 u28 28),Z194,Z194⟩,(R u38 Z1937 38),Z3881,(R (R Z5173 u84 84) u112 112)⟩,⟨⟨(R Z701 u94 94),(R Z7413 u28 28),(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z2607 u122 122),(R Z4392 u109 109),(R Z5547 u106 106)⟩,⟨⟨(R u22 Z1087 22),(R (R Z7749 u28 28) u99 99),(R u22 Z1087 22),(R u22 Z1087 22)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4746 u76 76),Z5693⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3618,Z4973,(R Z6746 u52 52)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z7077,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z4026 u76 76),Z5428⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R Z7494 u99 99),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112)⟩,Z2704,(R Z4482 u109 109),Z5578⟩,⟨(R u22 Z1195 22),(R u62 Z3182 62),(R Z4813 u76 76),(R Z5776 u106 106)⟩,⟨Z1649,Z3759,(R Z5039 u112 112),(R Z6804 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15662 ok15662)
