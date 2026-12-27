import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s25578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053941275965161512) (lf 155653) (lf 155653)) (node (lf 15503646887) (lf 8855464088253328293964) (lf 15503646887) (lf 15503646887)) (node (lf 14430150867) (lf 7010438369321756573716) (lf 14430150867) (lf 14430150867)) (lf 3449251)) (node (node (lf 918828892453707908) (lf 1117019159478976552) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3959857203) (lf 9150639028225121796196) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930329) (lf 7305703371390492999706) (lf 136904298930329) (lf 136904298930329)) (lf 3211591)) (node (node (lf 100615582834835) (lf 8486322028001467220020) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819316918) (lf 1130517865746268182) (lf 12819316918) (lf 12819316918)) (node (lf 6778560549) (lf 7969885249331675054128) (lf 6778560549) (lf 6778560549)) (lf 774702701744554008)) (node (node (lf 88521223397525) (lf 8412670160794827784246) (lf 88521223397525) (lf 88521223397525)) (node (lf 14027366537) (lf 1130512370872401982) (lf 14027366537) (lf 14027366537)) (lf 974899) (lf 1080949679992406044))) (node (node (node (lf 1597603) (lf 954865381221548072) (lf 1597603) (lf 1597603)) (node (lf 10994520700901422022666) (lf 9150611997831264501844) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 9003002018649834291348) (lf 7010456384819777716246) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178773)) (node (node (lf 5436219409) (lf 7527091331768779194412) (lf 5436219409) (lf 5436219409)) (node (lf 134152566751396) (lf 1130488177992351752) (lf 134152566751396) (lf 134152566751396)) (node (lf 1826911) (lf 7969786161343779700768) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 48930482233367) (lf 963869282344288308) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235342531) (lf 1130534358689366042) (lf 15235342531) (lf 15235342531)) (node (lf 1974503) (lf 8781623061066245931070) (lf 1974503) (lf 1974503)) (lf 8412490000317058220056)) (node (node (lf 6375596055) (lf 9150593966940080570422) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 1130517869235929162) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 9224480056518695862450) (lf 819740902544556060))) (node (node (node (lf 11074183301) (lf 1053958868151468072) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 1026938371241181270) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061472918) (lf 7674638250666331865110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 8412670155297269645356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1130491476795719692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 8781587015776552484896) (lf 53332690018385) (lf 53332690018385)) (lf 3391845)) (node (node (lf 88520954929289) (lf 8855446060660679245876) (lf 88520954929289) (lf 88520954929289)) (node (lf 15369609413) (lf 1130512369127571492) (lf 15369609413) (lf 15369609413)) (node (lf 876645) (lf 8781623070961850581072) (lf 876645) (lf 876645)) (lf 837753102030815256)) (node (node (lf 2886000675) (lf 1116992771602710582) (lf 2886000675) (lf 2886000675)) (node (lf 121509793800333) (lf 8191029983444245594120) (lf 121509793800333) (lf 121509793800333)) (lf 16577781975) (lf 8634085118581622439964))) (node (node (node (lf 614411) (lf 131948912263208) (lf 614411) (lf 614411)) (node (lf 1564843) (lf 1080990361923141722) (lf 1564843) (lf 1564843)) (node (lf 136903762043093) (lf 8191291199919214952470) (lf 136903762043093) (lf 136903762043093)) (lf 3178809)) (node (node (lf 117108257235077) (lf 9150593961442522431532) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 1130496974890811412) (lf 1531963) (lf 1531963)) (node (lf 8302034753247350751392) (lf 8191327237512327004198) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359103)) (node (node (lf 85232590957988797898440714) (lf 7527109351664846848054) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 14430036163) (lf 1130511270018580522) (lf 14430036163) (lf 14430036163)) (lf 69826438324303) (lf 8855446045267516456984)) (node (node (lf 99517413499013) (lf 1026922978078392378) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712209) (lf 7969930263337716285448) (lf 1712209) (lf 1712209)) (lf 1720444884563640382) (lf 94564040146984)))) (node (node (node (node (lf 155659) (lf 837769590141796392) (lf 155659) (lf 155659)) (node (lf 22542605918217) (lf 9150666036628746534988) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 7010483405318030360596) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 253959) (lf 128651317035048) (lf 253959) (lf 253959)) (node (lf 12148170915) (lf 1117018060370149476) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275530) (lf 7674728324857902694426) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342663)) (node (node (lf 100065759912082) (lf 819754096684089396) (lf 100065759912082) (lf 100065759912082)) (node (lf 401441) (lf 1130491477735243802) (lf 401441) (lf 401441)) (node (lf 1892455) (lf 8191327243009885143088) (lf 1892455) (lf 1892455)) (lf 954846689523728408)) (node (node (lf 121506840682637) (lf 8412679167994082541622) (lf 121506840682637) (lf 121506840682637)) (node (lf 1777873) (lf 1130525565012131902) (lf 1777873) (lf 1777873)) (lf 2023669) (lf 7822194192156302082076))) (node (node (node (lf 1409359877) (lf 1035930175722176552) (lf 1409359877) (lf 1409359877)) (node (lf 11611234467) (lf 9150666041026793046100) (lf 11611234467) (lf 11611234467)) (node (lf 52232641372183) (lf 6493974572352735019030) (lf 52232641372183) (lf 52232641372183)) (lf 3211543)) (node (node (lf 1812127763) (lf 9150404810258172526636) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1130496974085505032) (lf 1499191) (lf 1499191)) (node (lf 69825364451415) (lf 7674701306558673305632) (lf 69825364451415) (lf 69825364451415)) (lf 3359067)) (node (node (lf 18143619751945) (lf 8634040095779488186420) (lf 18143619751945) (lf 18143619751945)) (node (lf 1613893) (lf 1130507970812559392) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 7969930296323065118788) (lf 2040037) (lf 2040037)) (lf 774702707247513624)) (node (node (lf 53328528777241) (lf 8855464076158700388406) (lf 53328528777241) (lf 53328528777241)) (node (lf 13691871426) (lf 1130522267685158992) (lf 13691871426) (lf 13691871426)) (lf 2007221) (lf 8633913981795782049820))) (node (node (node (lf 188423) (lf 117653784674344) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 9150639020528540401750) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882133) (lf 7231979443291280621590) (lf 66526426882133) (lf 66526426882133)) (lf 3227943)) (node (node (lf 46732801155093) (lf 8412679162496524402732) (lf 46732801155093) (lf 46732801155093)) (node (lf 450585) (lf 1130500272888872972) (lf 450585) (lf 450585)) (node (lf 1585320401457315920) (lf 7969786163542802956324) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309935)) (node (node (lf 720660063086346376) (lf 8634103146174271488052) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369543813) (lf 1130496976098770982) (lf 15369543813) (lf 15369543813)) (lf 925773) (lf 7896161310237346398232)) (node (node (lf 15235063971) (lf 9150539925943575281722) (lf 15235063971) (lf 15235063971)) (node (lf 990904631520952460) (lf 8191075019440519381000) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307161176) (lf 8855464061865049227292))) (node (node (node (lf 80999653353768227677749252) (lf 1035951066443415592) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1958079) (lf 1117024657037197402) (lf 1958079) (lf 1958079)) (node (lf 123709622509721) (lf 8781650060673777647638) (lf 123709622509721) (lf 123709622509721)) (lf 3506491)) (node (node (lf 117110136348821) (lf 8855464070661142249516) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078634) (lf 1130514567077117972) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9445746396616225063072) (lf 8781532978078582079530) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3506559)) (node (node (lf 12483526811) (lf 8264979114614571089974) (lf 12483526811) (lf 12483526811)) (node (lf 126458200121538) (lf 1130522265135022122) (lf 126458200121538) (lf 126458200121538)) (lf 16175194347) (lf 8855464059666025971736)) (node (node (lf 810742502000967812) (lf 8855491099955487916090) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12396716465226540220432) (lf 6272586616372495335436) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 17249018081) (lf 1053936877918584872)))) (node (node (node (node (lf 548883) (lf 100061598367784) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 8634040113371674230868) (lf 3288670245) (lf 3288670245)) (node (lf 48933972254741) (lf 7969849205141493235732) (lf 48933972254741) (lf 48933972254741)) (lf 3195149)) (node (node (lf 2214731789) (lf 6715425585324827770924) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1080990362862747750) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287405265141786) (lf 7674755346455666966554) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178833)) (node (node (lf 117659959222418) (lf 8412634130898297126964) (lf 117659959222418) (lf 117659959222418)) (node (lf 5033730115) (lf 1130500273828397082) (lf 5033730115) (lf 5033730115)) (node (lf 15504007335) (lf 7674737351848366751806) (lf 15504007335) (lf 15504007335)) (lf 1035911484024356888)) (node (node (lf 990879889489035404) (lf 963870384271835190) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 972891882010476680) (lf 1130517868833275972) (lf 972891882010476680) (lf 972891882010476680)) (lf 2023635) (lf 8412526031313100505116))) (node (node (node (lf 4630683653) (lf 102263037575208) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 1080981565830021206) (lf 129205167038635) (lf 129205167038635)) (node (lf 122610110881943) (lf 8191075027137100775446) (lf 122610110881943) (lf 122610110881943)) (lf 3326231)) (node (node (lf 10403094675) (lf 8412553061706957799468) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1130514566271811592) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658228184424395685918) (lf 7674728328156437577760) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3539291)) (node (node (lf 5972893717) (lf 1008905279020679220) (lf 5972893717) (lf 5972893717)) (node (lf 11953940565910645915652) (lf 1130522264463933472) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960491) (lf 8781623064364780814404) (lf 7449960491) (lf 7449960491)) (lf 9150395792063801491480)) (node (node (lf 123705863938201) (lf 8855473083357955145782) (lf 123705863938201) (lf 123705863938201)) (node (lf 1679437) (lf 1130534363252768862) (lf 1679437) (lf 1679437)) (lf 8121147479) (lf 9150503880653881835548))) (node (node (node (lf 79790579942186610048679940) (lf 1053959967663112232) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96768634470540) (lf 1026943867054456922) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526426882073) (lf 8191210135125922136086) (lf 66526426882073) (lf 66526426882073)) (lf 3162411)) (node (node (lf 83418980840616371454885892) (lf 1008900880974168108) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 434201) (lf 1130517865075179532) (lf 434201) (lf 434201)) (node (lf 123710025179345) (lf 7453277330577507614758) (lf 123710025179345) (lf 123710025179345)) (lf 3375481)) (node (node (lf 972865490711117960) (lf 8855473082258443518004) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8412670172895966150788) (lf 1130512369261789222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 630829) (lf 963853889181499416)) (node (node (lf 8338730055520019054755) (lf 1035930175722438714) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 7969741112153366380552) (lf 6376005711) (lf 6376005711)) (lf 2056379) (lf 1053928083168247836))) (node (node (node (lf 95118293049477) (lf 123153758814248) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695672361) (lf 1026943868799320160) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272277) (lf 7969714100451206758426) (lf 15101272277) (lf 15101272277)) (lf 3408193)) (node (node (lf 7822230220957683957892) (lf 8855491092258906521644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 1130491477466808342) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 8781623050071129653290) (lf 15369789635) (lf 15369789635)) (lf 1053944574500093959)) (node (node (lf 18143888236565) (lf 8855274924974350483510) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277897) (lf 1130511270421233712) (lf 13356277897) (lf 13356277897)) (lf 62129856716849) (lf 9150666008041444212760)) (node (node (lf 1026919682631049348) (lf 8855392030659290234956) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16174948557) (lf 7969732107153134878732) (lf 16174948557) (lf 16174948557)) (lf 3187075) (lf 819754091852234792)))) (node (node (node (node (lf 1335429) (lf 1053942375476805672) (lf 1335429) (lf 1335429)) (node (lf 10920688686960707141640) (lf 8634085149367948017748) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 9003002018649834406084) (lf 8191291198819703324692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244303)) (node (node (lf 3288473609) (lf 8412526040109193527340) (lf 3288473609) (lf 3288473609)) (node (lf 3557187605) (lf 1117024657439916144) (lf 3557187605) (lf 3557187605)) (node (lf 14832804045) (lf 7969741125347505913888) (lf 14832804045) (lf 14832804045)) (lf 3375445)) (node (node (lf 1677910037) (lf 8265096207105371308084) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 1130514567479771162) (lf 14161584323) (lf 14161584323)) (node (lf 15503777959) (lf 7969930293024530235454) (lf 15503777959) (lf 15503777959)) (lf 83571339755544)) (node (node (lf 2080595991) (lf 1116992771199811638) (lf 2080595991) (lf 2080595991)) (node (lf 58829979639883) (lf 1130517868967493702) (lf 58829979639883) (lf 58829979639883)) (lf 2056371) (lf 7527091322972686172188))) (node (node (node (lf 13221568645) (lf 1117004865827602472) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 8855446079352376918102) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571270) (lf 8781415873493153955862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375389)) (node (node (lf 12013723795) (lf 8412634126500250615852) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161190) (lf 1130534357481406472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1835231) (lf 7674737335355692335136) (lf 1835231) (lf 1835231)) (lf 3408225)) (node (node (lf 5972893705) (lf 1116991671688183860) (lf 5972893705) (lf 5972893705)) (node (lf 15369543875) (lf 1130496975964553252) (lf 15369543875) (lf 15369543875)) (node (lf 1126030764498763978) (lf 8781587036667273412678) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 8855256894083166552088)) (node (node (lf 15033704600) (lf 9150639002936354357302) (lf 15033704600) (lf 15033704600)) (node (lf 44535388872717) (lf 7969660047360073564168) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 963856090620674076))) (node (node (node (lf 10201669764) (lf 123151745499176) (lf 10201669764) (lf 10201669764)) (node (lf 1450151) (lf 1053967664244621402) (lf 1450151) (lf 1450151)) (node (lf 66526963769369) (lf 7674737329858134196246) (lf 66526963769369) (lf 66526963769369)) (lf 3178801)) (node (node (lf 117110136283283) (lf 1080958476085837868) (lf 117110136283283) (lf 117110136283283)) (node (lf 991273) (lf 1130488178797658132) (lf 991273) (lf 991273)) (node (lf 123709890896033) (lf 7969849215037097885734) (lf 123709890896033) (lf 123709890896033)) (lf 3506553)) (node (node (lf 50031738740763) (lf 1053941277307781172) (lf 50031738740763) (lf 50031738740763)) (node (lf 12027736546106338197510) (lf 1130525563401519142) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856929871) (lf 1008889885857890328)) (node (node (lf 88253503491431971867082756) (lf 102263037837370) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7449731147) (lf 7969786148149640167432) (lf 7449731147) (lf 7449731147)) (lf 140754267570396) (lf 837764092583575592))) (node (node (node (lf 94568470126724) (lf 1117018059967332392) (lf 94568470126724) (lf 94568470126724)) (node (lf 11216124826914660876304) (lf 9150666047623862812768) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564368537) (lf 7305676349792728727578) (lf 14564368537) (lf 14564368537)) (lf 3195205)) (node (node (lf 84023517438318590189256710) (lf 1080958477025542188) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705591) (lf 1130500273559961622) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007331) (lf 8781505959779352690736) (lf 15504007331) (lf 15504007331)) (lf 6346382606463792283672)) (node (node (lf 1279039888305635348) (lf 8412634131997808754742) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1777863) (lf 1130522265537675312) (lf 1777863) (lf 1777863)) (lf 17248952529) (lf 954848888546983964)) (node (node (lf 10847144904496058220550) (lf 112158642487372) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1728595) (lf 8781541968785162420236) (lf 1728595) (lf 1728595)) (lf 3260675) (lf 98962086723624))))) (node (node (node (node (node (lf 286725) (lf 1080962874132037672) (lf 286725) (lf 286725)) (node (lf 126456052375714) (lf 9150611993433217990732) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916739) (lf 7674521155976508391444) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 139275) (lf 126452293746728) (lf 139275) (lf 139275)) (node (lf 3959873587) (lf 1053967665586847844) (lf 3959873587) (lf 3959873587)) (node (lf 16711884953) (lf 7969786158045244817434) (lf 16711884953) (lf 16711884953)) (lf 3227975)) (node (node (lf 118207768879251) (lf 8633895980591412068404) (lf 118207768879251) (lf 118207768879251)) (node (lf 516145) (lf 1130522263792844822) (lf 516145) (lf 516145)) (node (lf 1603336999258325028) (lf 8191246178216592326704) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 810731499300388888)) (node (node (lf 88521223397517) (lf 8855392018564662329398) (lf 88521223397517) (lf 88521223397517)) (node (lf 1777861) (lf 1130514569895690302) (lf 1777861) (lf 1777861)) (lf 811091) (lf 1116978477548240924))) (node (node (node (lf 106663500726404) (lf 102260621656104) (lf 106663500726404) (lf 106663500726404)) (node (lf 10994736873683535806474) (lf 1026937271729553492) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1761367) (lf 7674539171474529533974) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 1204243) (lf 819749696221659180) (lf 1204243) (lf 1204243)) (node (lf 134152566751380) (lf 1130491476527284232) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690034775) (lf 8191147090228696973344) (lf 53332690034775) (lf 53332690034775)) (lf 3424599)) (node (node (lf 1677910025) (lf 8265105214304626065460) (lf 1677910025) (lf 1677910025)) (node (lf 14161633475) (lf 1130494776672829472) (lf 14161633475) (lf 14161633475)) (node (lf 2040039) (lf 8781650082664010203198) (lf 2040039) (lf 2040039)) (lf 8633850929201975492632)) (node (node (lf 6375858207) (lf 1008906380545622070) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 1130522267282505802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2040053) (lf 7527109337371195686940))) (node (node (node (lf 13221666949) (lf 1080980466318344232) (lf 13221666949) (lf 13221666949)) (node (lf 3288703013) (lf 8855473100950141190230) (lf 3288703013) (lf 3288703013)) (node (lf 9076798001593970114710) (lf 7969786155846221561878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309861)) (node (node (lf 1220629) (lf 8634031084182186917932) (lf 1220629) (lf 1220629)) (node (lf 450613) (lf 1130493675819008012) (lf 450613) (lf 450613)) (node (lf 53332690018337) (lf 8191327234213792120864) (lf 53332690018337) (lf 53332690018337)) (lf 3408231)) (node (node (lf 119307817394327) (lf 9150593965840568942644) (lf 119307817394327) (lf 119307817394327)) (node (lf 13758931077) (lf 1130514568150859812) (lf 13758931077) (lf 13758931077)) (node (lf 876621) (lf 8781650096957661364312) (lf 876621) (lf 876621)) (lf 8633995044390051610648)) (node (node (lf 11208532131) (lf 918836584605384762) (lf 11208532131) (lf 11208532131)) (node (lf 990906280989769924) (lf 7969687068957837836296) (lf 990906280989769924) (lf 990906280989769924)) (lf 16577781943) (lf 8855446047466539712540))) (node (node (node (lf 1155085) (lf 136347495645224) (lf 1155085) (lf 1155085)) (node (lf 1958059) (lf 126452293746778) (lf 1958059) (lf 1958059)) (node (lf 119311441764505) (lf 8781587010278994346006) (lf 119311441764505) (lf 119311441764505)) (lf 3277113)) (node (node (lf 117110136316053) (lf 1008900882987483180) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 1130500273425743892) (lf 34638576050203) (lf 34638576050203)) (node (lf 9445746397716005191840) (lf 8781623047872106397734) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 7822257256844736544822) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15503777987) (lf 1130512369530224682) (lf 15503777987) (lf 15503777987)) (lf 13503584177088541573198) (lf 9150593950447406153752)) (node (node (lf 125906229502117) (lf 8634112156672061128762) (lf 125906229502117) (lf 125906229502117)) (node (lf 62128917192781) (lf 8191327221019652587528) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884563509310) (lf 1008900880973791272)))) (node (node (node (node (lf 286731) (lf 918834384642424872) (lf 286731) (lf 286731)) (node (lf 3288670247) (lf 1117004866230616140) (lf 3288670247) (lf 3288670247)) (node (lf 963886882651390098) (lf 7674566191972782178324) (lf 963886882651390098) (lf 963886882651390098)) (lf 3260681)) (node (node (lf 647199) (lf 1117024657037197352) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 9150639029324633423974) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275482) (lf 7674737332057157451802) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 117657945956498) (lf 8412553066105004310580) (lf 117657945956498) (lf 117657945956498)) (node (lf 175926021586976) (lf 1130493676758532122) (lf 175926021586976) (lf 175926021586976)) (node (lf 61029808136231) (lf 8781623053369664536624) (lf 61029808136231) (lf 61029808136231)) (lf 963853888912687128)) (node (node (lf 990879889489084564) (lf 8634040096878999814198) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14564335753) (lf 1130534361105285182) (lf 14564335753) (lf 14564335753)) (lf 2056437) (lf 8412490002516081475612))) (node (node (node (lf 2483101701) (lf 1053944574500093992) (lf 2483101701) (lf 2483101701)) (node (lf 15772000427) (lf 1080980467258097748) (lf 15772000427) (lf 15772000427)) (node (lf 103367511432038939215151174) (lf 7010483406417541988374) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227927)) (node (node (lf 3422773267) (lf 819749698637578284) (lf 3422773267) (lf 3422773267)) (node (lf 4228309031) (lf 1130500272620437512) (lf 4228309031) (lf 4228309031)) (node (lf 69825364451407) (lf 7969849211738563002400) (lf 69825364451407) (lf 69825364451407)) (lf 3391835)) (node (node (lf 2214797333) (lf 8855401024664405458996) (lf 2214797333) (lf 2214797333)) (node (lf 55531042021443) (lf 1130512368859136032) (lf 55531042021443) (lf 55531042021443)) (node (lf 2040049) (lf 8191291225207982391364) (lf 2040049) (lf 2040049)) (lf 8412526029114077249560)) (node (node (lf 6509830173) (lf 9150611981338590085174) (lf 6509830173) (lf 6509830173)) (node (lf 15705145547) (lf 1130525566220091472) (lf 15705145547) (lf 15705145547)) (lf 2023543) (lf 8855274910680699322396))) (node (node (node (lf 319495) (lf 1008923970718318632) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 9150666042126304673878) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106603545) (lf 7305766419586253045782) (lf 48934106603545) (lf 48934106603545)) (lf 3260711)) (node (node (lf 46732801187861) (lf 8634040091381441675308) (lf 46732801187861) (lf 46732801187861)) (node (lf 991287) (lf 1130507969470382092) (lf 991287) (lf 991287)) (node (lf 1585320401457315872) (lf 7969849213937586257956) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391859)) (node (node (lf 972865490711134356) (lf 8855464075059188760628) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125908377247941) (lf 1130500274633703462) (lf 125908377247941) (lf 125908377247941)) (lf 925741) (lf 8265096191712208519192)) (node (node (lf 12013854883) (lf 954865384040333370) (lf 12013854883) (lf 12013854883)) (node (lf 990906280989720716) (lf 7969732104954111623176) (lf 990906280989720716) (lf 990906280989720716)) (lf 17249018073) (lf 9150611967044938924060))) (node (node (node (lf 81000833945388945089052676) (lf 1053965465221333032) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176731369638) (lf 131949851967578) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16711885015) (lf 6493974574551758274586) (lf 16711885015) (lf 16711885015)) (lf 3522875)) (node (node (lf 117110136283269) (lf 9150611975841031946284) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078618) (lf 1130525562193559572) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 7674737340853250474026) (lf 6913040483) (lf 6913040483)) (lf 3539327)) (node (node (lf 102265051635858) (lf 8412553067204515938358) (lf 102265051635858) (lf 102265051635858)) (node (lf 14027382981) (lf 1130525563669954602) (lf 14027382981) (lf 14027382981)) (lf 131957436268774) (lf 9150611964845915668504)) (node (node (lf 1026919682631049378) (lf 1053944575842664506) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 101553901350691461298487312) (lf 7010456379322219577356) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17248952545) (lf 1080958476085461032)))) (node (node (node (node (lf 548899) (lf 1008906378532012072) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 8855401042256591503444) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522516036) (lf 8781505944386189901844) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244301)) (node (node (lf 3288473613) (lf 6862999537914772619308) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1117019159881777254) (lf 12550824099) (lf 12550824099)) (node (lf 15101305045) (lf 7969930273233320935450) (lf 15101305045) (lf 15101305045)) (lf 3244369)) (node (node (lf 1253401) (lf 8855355988668131672116) (lf 1253401) (lf 1253401)) (node (lf 5033746499) (lf 1130507970409906202) (lf 5033746499) (lf 5033746499)) (node (lf 16040911047) (lf 7969885257028256448574) (lf 16040911047) (lf 16040911047)) (lf 1053925882802274328)) (node (node (lf 2214846491) (lf 1026920777310224438) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 1130525565414785092) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 8855247889082935050268))) (node (node (node (lf 9463472261) (lf 1026932871938015272) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 1117010363385856086) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311441649815) (lf 7969741119849947774998) (lf 119311441649815) (lf 119311441649815)) (lf 3195163)) (node (node (lf 12013707411) (lf 8633913990591875072044) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1130517864806744072) (lf 100617327796375) (lf 100617327796375)) (node (lf 105785658223678075989245982) (lf 7969876233336327274528) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277151)) (node (node (lf 2214797321) (lf 1026919677798596660) (lf 2214797321) (lf 2214797321)) (node (lf 11953940565911115702276) (lf 1130525562998865952) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7181262891) (lf 7674755370644922777670) (lf 7181262891) (lf 7181262891)) (lf 6863008534118911098904)) (node (node (lf 10805805208) (lf 9150620988537844842550) (lf 10805805208) (lf 10805805208)) (node (lf 44535388921925) (lf 7969624018563054534664) (lf 44535388921925) (lf 44535388921925)) (lf 8523800679) (lf 8634031075386093895708))) (node (node (node (lf 9739988966106397196292) (lf 1080981565829988392) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119165653132) (lf 1053965465221333082) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526963769429) (lf 8781505945485701529622) (lf 66526963769429) (lf 66526963769429)) (lf 3195179)) (node (node (lf 99516071190675) (lf 1026915279752085548) (lf 99516071190675) (lf 99516071190675)) (node (lf 991285) (lf 1130525561656688652) (lf 991285) (lf 991285)) (node (lf 123710025179297) (lf 7969786164642314584102) (lf 123710025179297) (lf 123710025179297)) (lf 3408249)) (node (node (lf 1269787) (lf 9150620987438333214772) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 1130514568285077542) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 8265105198911463276568)) (node (node (lf 1351717) (lf 1053944574500356154) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 8781397851398063046664) (lf 7449747535) (lf 7449747535)) (lf 2105595) (lf 1080949680932519964))) (node (node (node (lf 112710479093893) (lf 1035953265466703912) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703085) (lf 9150621011627589025888) (lf 7583703085) (lf 7583703085)) (node (lf 136904298930389) (lf 8191075029336124031002) (lf 136904298930389) (lf 136904298930389)) (lf 3522881)) (node (node (lf 1237015) (lf 9150638997438796218412) (lf 1237015) (lf 1237015)) (node (lf 4228341815) (lf 1130493676490096662) (lf 4228341815) (lf 4228341815)) (node (lf 15369789603) (lf 7674701315354766327856) (lf 15369789603) (lf 15369789603)) (lf 1035945568885194763)) (node (node (lf 18143888236557) (lf 9150422830154240180278) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564335815) (lf 1130512369932877872) (lf 14564335815) (lf 14564335815)) (lf 7583965233) (lf 1116976278928293912)) (node (node (lf 1368103) (lf 9150539935839179931724) (lf 1368103) (lf 1368103)) (node (lf 132506252353741) (lf 7969759128750899150860) (lf 132506252353741) (lf 132506252353741)) (lf 3195139) (lf 918833285130780712)))) (node (node (node (node (lf 1597573) (lf 1080963973643681832) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 8855446078252865290324) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406036) (lf 8781587009179482718228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260687)) (node (node (lf 5435957257) (lf 8633886968994110799916) (lf 5435957257) (lf 5435957257)) (node (lf 3557072917) (lf 1130480481410842632) (lf 3557072917) (lf 3557072917)) (node (lf 14832803997) (lf 7231916398394055458848) (lf 14832803997) (lf 14832803997)) (lf 3391829)) (node (node (lf 48929945346069) (lf 8412670159695316156468) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235326147) (lf 1130517866014703642) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 8191291221909447508030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 6641602569237720039448)) (node (node (lf 4228112411) (lf 100064014581814) (lf 4228112411) (lf 4228112411)) (node (lf 58829979607107) (lf 1130522267014070342) (lf 58829979607107) (lf 58829979607107)) (lf 1859795) (lf 8412535038512355262492))) (node (node (node (lf 10000375941) (lf 963886874261880872) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9150593984532266614870) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191327264458147414166) (lf 7010555464011580047382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391773)) (node (node (lf 14161207443) (lf 8633995055385167888428) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161174) (lf 1130484879725854732) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15034212566) (lf 7969885240535582031904) (lf 15034212566) (lf 15034212566)) (lf 3440993)) (node (node (lf 88520954929301) (lf 98964502954036) (lf 88520954929301) (lf 88520954929301)) (node (lf 117111747289283) (lf 1130500274499485732) (lf 117111747289283) (lf 117111747289283)) (node (lf 1126030764498763946) (lf 8781623065464292442182) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 9150404799263056248856)) (node (node (lf 1335331) (lf 1053942376819408950) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 5903633718300100444168) (lf 114912724082829) (lf 114912724082829)) (lf 7986798647) (lf 1008892084881145884))) (node (node (node (lf 106507) (lf 125351037190184) (lf 106507) (lf 106507)) (node (lf 1564849) (lf 1117018059967332442) (lf 1564849) (lf 1564849)) (node (lf 12691900407449987481624) (lf 7969885235038023893014) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3211569)) (node (node (lf 99516339658901) (lf 1116987273641672748) (lf 99516339658901) (lf 99516339658901)) (node (lf 991257) (lf 1130491477332590612) (lf 991257) (lf 991257)) (node (lf 123709622460577) (lf 8191210143922015158310) (lf 123709622460577) (lf 123709622460577)) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 9150666023434607001652) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736550504384708614) (lf 1130534359494672422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 69826572574823) (lf 83571340165144)) (node (node (lf 99517413499043) (lf 8412724206189379584058) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989319) (lf 8781442887394336833544) (lf 6375989319) (lf 6375989319)) (lf 69826975227999) (lf 918828887084204072))) (node (node (node (lf 112160656171140) (lf 125352782102568) (lf 112160656171140) (lf 112160656171140)) (node (lf 16174686381) (lf 1080987064327864416) (lf 16174686381) (lf 16174686381)) (node (lf 136903762026649) (lf 7674611231267590848538) (lf 136903762026649) (lf 136903762026649)) (lf 3227973)) (node (node (lf 84023517546404981246148614) (lf 1116987274044571692) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705567) (lf 1130507970141470742) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772442819) (lf 7969876242132420296752) (lf 15772442819) (lf 15772442819)) (lf 8412417942723020161048)) (node (node (lf 1279039888305635340) (lf 8855355989767643299894) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14564253833) (lf 1130525564072607792) (lf 14564253833) (lf 14564253833)) (lf 16174948529) (lf 963856087935942684)) (node (node (lf 10847144912192706764806) (lf 8855446073854818779212) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5839167571) (lf 8781587004781436207116) (lf 5839167571) (lf 5839167571)) (lf 3285391) (lf 1008905279020367912))))) (node (node (node (node (node (lf 548869) (lf 1116991671687872552) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 8855491109851092566092) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 7969669061156398088212) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 253969) (lf 1080992560946429992) (lf 253969) (lf 253969)) (node (lf 12282405043) (lf 9150666049822886068324) (lf 12282405043) (lf 12282405043)) (node (lf 9150593986187843240088) (lf 7969849208440028119066) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3260743)) (node (node (lf 118209782161559) (lf 8855256909476329340980) (lf 118209782161559) (lf 118209782161559)) (node (lf 516129) (lf 1130525562327777302) (lf 516129) (lf 516129)) (node (lf 15369543845) (lf 8781541988576371720240) (lf 15369543845) (lf 15369543845)) (lf 819738698689347608)) (node (node (lf 86322065875085) (lf 9150539923744552026166) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564237449) (lf 1130517868430622782) (lf 14564237449) (lf 14564237449)) (lf 679987) (lf 85770363011100))) (node (node (node (lf 1089541) (lf 1008908577555300392) (lf 1089541) (lf 1089541)) (node (lf 10994736881380184383498) (lf 8855491114249139077204) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 52232775721031) (lf 8191048005539336503318) (lf 52232775721031) (lf 52232775721031)) (lf 3227925)) (node (node (lf 1543675923) (lf 8412535047308448284716) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 1130493675550572552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 69825498701915) (lf 8781442900588476366880) (lf 69825498701915) (lf 69825498701915)) (lf 3490135)) (node (node (lf 48929945346057) (lf 8412679166894570913844) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235375299) (lf 1130496975696117792) (lf 15235375299) (lf 15235375299)) (node (lf 16712081637) (lf 7674737355146901635140) (lf 16712081637) (lf 16712081637)) (lf 8855211858086892765208)) (node (node (lf 1318945) (lf 8486529194683838267446) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 1130525565817438282) (lf 129206375243971) (lf 129206375243971)) (lf 2007269) (lf 837755298638151708))) (node (node (node (lf 13221798021) (lf 1117009263874179112) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1035945570495938646) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 8191147084731138834454) (lf 1777753) (lf 1777753)) (lf 3162407)) (node (node (lf 29139004497941) (lf 9150539918246993887276) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120623157) (lf 1130494775330652172) (lf 8120623157) (lf 8120623157)) (node (lf 53332689952801) (lf 8781623044573571514400) (lf 53332689952801) (lf 53332689952801)) (lf 3424615)) (node (node (lf 88520954912905) (lf 1008905281033994292) (lf 88520954912905) (lf 88520954912905)) (node (lf 15369674949) (lf 1130525563267301412) (lf 15369674949) (lf 15369674949)) (lf 876589) (lf 8855355973274968883224)) (node (node (lf 11476967587) (lf 8633995063081749282874) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 7010483398720960593928) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577650871) (lf 1008892086894460956))) (node (node (node (lf 24740152582149) (lf 8456454184) (lf 24740152582149) (lf 24740152582149)) (node (lf 1564839) (lf 1080992560946430042) (lf 1564839) (lf 1564839)) (node (lf 15101272279) (lf 8191327228716233981974) (lf 15101272279) (lf 15101272279)) (lf 3359035)) (node (node (lf 99516339626117) (lf 8486529189186280128556) (lf 99516339626117) (lf 99516339626117)) (node (lf 1414164371814629418) (lf 1130507970007253012) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9445746397716005126304) (lf 7969786166841337839658) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408255)) (node (node (lf 102814874558611) (lf 7896044233139708969014) (lf 102814874558611) (lf 102814874558611)) (node (lf 15503909063) (lf 1130514568553513002) (lf 15503909063) (lf 15503909063)) (lf 13503584177088541540430) (lf 1008889887871205400)) (node (node (lf 125905692565637) (lf 8855473085556978401338) (lf 125905692565637) (lf 125905692565637)) (node (lf 62127843418129) (lf 8781623031379431981064) (lf 62127843418129) (lf 62127843418129)) (lf 1720444884026638398) (lf 1026915279751708712)))) (node (node (node (node (lf 548875) (lf 954863182198259752) (lf 548875) (lf 548875)) (node (lf 26940786663433) (lf 963886874530332756) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 8191075026037589147668) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 9961593097067841011718) (lf 131949851967528) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12550856883) (lf 1053968765098475622) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224209946) (lf 8191246166121964421146) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260747)) (node (node (lf 963870386017198226) (lf 8855274923874838855732) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1597507) (lf 1130494776270176282) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 7969876249829001691198) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1008889885857480728)) (node (node (lf 990879889489084556) (lf 8855401025763917086774) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1712265) (lf 1130512371275055172) (lf 1712265) (lf 1712265)) (lf 2056439) (lf 9150359765465805717532))) (node (node (node (lf 4630585349) (lf 1080966172666970152) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 1117009264277127252) (lf 102815948431523) (lf 102815948431523)) (node (lf 103367511432038939215151126) (lf 7674566193072293806102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277079)) (node (node (lf 5570256915) (lf 7527109346167288709164) (lf 5570256915) (lf 5570256915)) (node (lf 4228309015) (lf 1130507969201946632) (lf 4228309015) (lf 4228309015)) (node (lf 69825364451359) (lf 8191210140623480274976) (lf 69825364451359) (lf 69825364451359)) (lf 3440987)) (node (node (lf 1677893641) (lf 9150548929844295155764) (lf 1677893641) (lf 1677893641)) (node (lf 55531042086981) (lf 1130514567882424352) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549855972) (lf 8781587035567761784900) (lf 136355549855972) (lf 136355549855972)) (lf 8633886957998994522136)) (node (node (lf 6509830169) (lf 1026920779055136822) (lf 6509830169) (lf 6509830169)) (node (lf 128656552321218) (lf 1130534362313244752) (lf 128656552321218) (lf 128656552321218)) (lf 8523817079) (lf 837755301054070812))) (node (node (node (lf 581639) (lf 1026938369496236072) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 1080981566769725526) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769431) (lf 7674701301061115166742) (lf 66526963769431) (lf 66526963769431)) (lf 3309863)) (node (node (lf 83417800140907063963435012) (lf 9150548925446248644652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120623145) (lf 1130512367516958732) (lf 8120623145) (lf 8120623145)) (node (lf 1585320401457250336) (lf 6494019617145101828134) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3424627)) (node (node (lf 972861642219094152) (lf 9150611980239078457396) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 1130507971215212582) (lf 117111747289221) (lf 117111747289221)) (lf 827469) (lf 8634031073187070640152)) (node (node (lf 12013887651) (lf 963872583295090746) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 6272640657369000624136) (lf 5436465227) (lf 5436465227)) (lf 1153058410315284696) (lf 8634112140179386712092))) (node (node (node (lf 81000834017446539126980612) (lf 1080987063388209192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 136347898544218) (lf 1450033) (lf 1450033)) (node (lf 14564384921) (lf 7010483408616565243930) (lf 14564384921) (lf 14564384921)) (lf 3277119)) (node (node (lf 6641530511650192507012) (lf 1026915281496997932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004372998013082) (lf 1130534358286712852) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181475939) (lf 8781541985277836836906) (lf 7181475939) (lf 7181475939)) (lf 94564040146951)) (node (node (lf 12483518610) (lf 8486340043499488362550) (lf 12483518610) (lf 12483518610)) (node (lf 14564253893) (lf 1130534359763107882) (lf 14564253893) (lf 14564253893)) (lf 1974385) (lf 9150638986443679940632)) (node (node (lf 1026915284114751620) (lf 1080966173606936634) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396716473473078771728) (lf 7010483400919983849484) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 141303889133792) (lf 1116987273641295912)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026920777309929512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 9150548947436481200212) (lf 2751766537) (lf 2751766537)) (node (lf 1531272257522515988) (lf 8781541973183208931348) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3162383)) (node (node (lf 5435957261) (lf 7822230229749414133804) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 9150666053121420951658) (lf 12550824083) (lf 12550824083)) (node (lf 15101305037) (lf 8191327230915257237530) (lf 15101305037) (lf 15101305037)) (lf 3293521)) (node (node (lf 18143619768341) (lf 9150503893848021368884) (lf 18143619768341) (lf 18143619768341)) (node (lf 13356277955) (lf 1130511268944838682) (lf 13356277955) (lf 13356277955)) (node (lf 16040911015) (lf 8781541996272953114686) (lf 16040911015) (lf 16040911015)) (lf 1080947480969150488)) (node (node (lf 2214846487) (lf 1053942375477100598) (lf 2214846487) (lf 2214846487)) (node (lf 50033081294923) (lf 1130534361507938372) (lf 50033081294923) (lf 50033081294923)) (lf 2056419) (lf 9150395794262824747036))) (node (node (node (lf 10000343173) (lf 1053954470104891432) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578930204834) (lf 117656200626262) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 122609976631495) (lf 7674611229068567592982) (lf 122609976631495) (lf 122609976631495)) (lf 3244315)) (node (node (lf 14161191059) (lf 9150422824656682041388) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1130522262853320712) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034212566) (lf 8191237162221244547104) (lf 15034212566) (lf 15034212566)) (lf 3318163)) (node (node (lf 48930482233353) (lf 1053941275965472820) (lf 48930482233353) (lf 48930482233353)) (node (lf 13758931139) (lf 1130534359092019232) (lf 13758931139) (lf 13758931139)) (node (lf 61030076604459) (lf 8781560015069509140550) (lf 61030076604459) (lf 61030076604459)) (lf 8412535036313332006936)) (node (node (lf 123156108116120) (lf 1035927978309894198) (lf 123156108116120) (lf 123156108116120)) (node (lf 44535388921869) (lf 5534689829625983565832) (lf 44535388921869) (lf 44535388921869)) (lf 8523800663) (lf 963856088204754972))) (node (node (node (lf 9740061023700435124228) (lf 1117010363385823272) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96768634421388) (lf 1080987063388209242) (lf 96768634421388) (lf 96768634421388)) (node (lf 53332287332377) (lf 7674728322658879438870) (lf 53332287332377) (lf 53332287332377)) (lf 3244331)) (node (node (lf 117108257235091) (lf 1035922479141044268) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120606761) (lf 1130534357749841932) (lf 8120606761) (lf 8120606761)) (node (lf 123710025113761) (lf 8781442903887011250214) (lf 123710025113761) (lf 123710025113761)) (lf 3424633)) (node (node (lf 50029725442067) (lf 8855491096656953032756) (lf 50029725442067) (lf 50029725442067)) (node (lf 56630687883331) (lf 1130517866820010022) (lf 56630687883331) (lf 56630687883331)) (lf 62129856929895) (lf 9150548914451132366872)) (node (node (lf 55528088969251) (lf 1080966172667232314) (lf 55528088969251) (lf 55528088969251)) (node (lf 5302214727) (lf 6494019600652427411464) (lf 5302214727) (lf 5302214727)) (lf 2056413) (lf 810742494416699432))) (node (node (node (lf 112711552835717) (lf 1053967664244621352) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703081) (lf 8855491120846208843872) (lf 7583703081) (lf 7583703081)) (node (lf 123709622493337) (lf 8781370839695903424538) (lf 123709622493337) (lf 123709622493337)) (lf 3547567)) (node (node (lf 47832447000599) (lf 1053936879261270060) (lf 47832447000599) (lf 47832447000599)) (node (lf 8523341883) (lf 1130494776001740822) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 7969849220534656024624) (lf 15772475619) (lf 15772475619)) (lf 126452293746699)) (node (node (lf 15944730714125) (lf 837769594705231926) (lf 15944730714125) (lf 15944730714125)) (node (lf 1712327) (lf 1130514568956166192) (lf 1712327) (lf 1712327)) (lf 16175194321) (lf 774704900767809564)) (node (node (lf 56628540153895) (lf 8855401037858544992332) (lf 56628540153895) (lf 56628540153895)) (node (lf 16175079633) (lf 7969786150348663422988) (lf 16175079633) (lf 16175079633)) (lf 3219847) (lf 954862082686615592)))) (node (node (node (node (lf 1335443) (lf 1116992771199516712) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 9150593983432754987092) (lf 58827831877675) (lf 58827831877675)) (node (lf 9002984002601856041108) (lf 8781623037976501747732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293455)) (node (node (lf 3288604689) (lf 8855247897879028072492) (lf 3288604689) (lf 3288604689)) (node (lf 1387137825643986964) (lf 1130484879457419272) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832738461) (lf 7305703374689027883040) (lf 14832738461) (lf 14832738461)) (lf 3424597)) (node (node (lf 18143619768329) (lf 8855392017465150701620) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 1130522264061280282) (lf 13624729795) (lf 13624729795)) (node (lf 1892581) (lf 8781587032269226901566) (lf 1892581) (lf 1892581)) (lf 7822194189957278826520)) (node (node (lf 6375596059) (lf 8412724203990356328502) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 1130525565549002822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763) (lf 8855256896282189807644))) (node (node (node (lf 11074117765) (lf 1008922871206674472) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 8486529212276024311894) (lf 3288703019) (lf 3288703019)) (node (lf 9076798002144061571222) (lf 7231916392896497319958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522845)) (node (node (lf 12013756563) (lf 8855355984270085161004) (lf 12013756563) (lf 12013756563)) (node (lf 1107986125593821334) (lf 1130485979237498892) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827030) (lf 8781541979780278698016) (lf 1827030) (lf 1827030)) (lf 3490145)) (node (node (lf 84122774184073) (lf 8412724202890844700724) (lf 84122774184073) (lf 84122774184073)) (node (lf 125907840311491) (lf 1130507971080994852) (lf 125907840311491) (lf 125907840311491)) (node (lf 1126029114627145898) (lf 7969930299621600002122) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 819738703521300504)) (node (node (lf 2617548835) (lf 9150666024534118629430) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 7010438362724686807048) (lf 112713566560397) (lf 112713566560397)) (lf 16712130775) (lf 85770363420700))) (node (node (node (lf 221195) (lf 126450683035688) (lf 221195) (lf 221195)) (node (lf 1958065) (lf 125352782102618) (lf 1958065) (lf 1958065)) (node (lf 123709622509781) (lf 8781541974282720559126) (lf 123709622509781) (lf 123709622509781)) (lf 3309873)) (node (node (lf 117108525703317) (lf 94566456442924) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120508441) (lf 1130493676355878932) (lf 8120508441) (lf 8120508441)) (node (lf 141302345375905) (lf 8781505954281794551846) (lf 141302345375905) (lf 141302345375905)) (lf 3219847)) (node (node (lf 85232590831888008332066826) (lf 1080962875072053300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504854511622) (lf 1130500274902138922) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 69826438324327) (lf 8412724187497681911832)) (node (node (lf 125905692565667) (lf 1008908579568877626) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 7231979435594699227144) (lf 7449731143) (lf 7449731143)) (lf 69826438225983) (lf 954857684640038952))) (node (node (node (lf 112161729912964) (lf 1053968763756265512) (lf 112161729912964) (lf 112161729912964)) (node (lf 16107577516) (lf 1117015861346893920) (lf 16107577516) (lf 16107577516)) (node (lf 16711950553) (lf 8191120065332397817882) (lf 16711950553) (lf 16711950553)) (lf 3260741)) (node (node (lf 84023517546408279848181766) (lf 819754094268170292) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732696719070832541726) (lf 1130512368188047382) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15772442787) (lf 8781532981377116962864) (lf 15772442787) (lf 15772442787)) (lf 8633778871607937433624)) (node (node (lf 1279038238836817932) (lf 9150503894947532996662) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1630345) (lf 1130534360165761072) (lf 1630345) (lf 1630345)) (lf 1153054011731607728) (lf 1008892084880736284)) (node (node (lf 10847144912192639614982) (lf 9150593979034708475980) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107603027) (lf 8781623033578455236620) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 1026919677798285352))))) (node (node (node (node (node (lf 548871) (lf 98964502642728) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 9150639015030982262860) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 7010456383720266088468) (lf 14430134467) (lf 14430134467)) (lf 3211529)) (node (node (lf 253963) (lf 1117021358502264872) (lf 253963) (lf 253963)) (node (lf 12550840499) (lf 1080989263351119972) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 8191210137324945391642) (lf 52232909840411) (lf 52232909840411)) (lf 3293511)) (node (node (lf 118209782145171) (lf 9150404814656219037748) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228259873) (lf 1130534358420930582) (lf 4228259873) (lf 4228259873)) (node (lf 1099004218327990436) (lf 7969930285327948841008) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 918817891967893528)) (node (node (lf 88521223348365) (lf 954863185017077814) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613961) (lf 1130522266477199422) (lf 1613961) (lf 1613961)) (lf 1666396739890462770) (lf 6641602571436743295004))) (node (node (node (lf 872488965) (lf 1026922976333217832) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 9150639019429028773972) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48934106488855) (lf 8781343815899115896854) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 1812111379) (lf 8855256905078282829868) (lf 1812111379) (lf 1812111379)) (node (lf 134152566636692) (lf 1130494775062216712) (lf 134152566636692) (lf 134152566636692)) (node (lf 69825498701911) (lf 7305766425083811184672) (lf 69825498701911) (lf 69825498701911)) (lf 3277145)) (node (node (lf 5972893719) (lf 8486466143189543338036) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 1130500274231050272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974501) (lf 8781541999571487998020) (lf 1974501) (lf 1974501)) (lf 9150359763266782461976)) (node (node (lf 2214830105) (lf 8634103147273783115830) (lf 2214830105) (lf 2214830105)) (node (lf 128656552321218) (lf 1130534361910591562) (lf 128656552321218) (lf 128656552321218)) (lf 2007253) (lf 8412553052910864777244))) (node (node (node (lf 73735) (lf 116556688949288) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 8855491115348650704982) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 8781442895090918227990) (lf 53332287348821) (lf 53332287348821)) (lf 3211559)) (node (node (lf 46731190542357) (lf 963864884297777196) (lf 46731190542357) (lf 46731190542357)) (node (lf 450601) (lf 1130496974353940492) (lf 450601) (lf 450601)) (node (lf 53332287299617) (lf 7969759141945038684196) (lf 53332287299617) (lf 53332287299617)) (lf 3285391)) (node (node (lf 119307817394313) (lf 8486529193584326639668) (lf 119307817394313) (lf 119307817394313)) (node (lf 14295801989) (lf 1130534359360454692) (lf 14295801989) (lf 14295801989)) (lf 925797) (lf 9150503878454858579992)) (node (node (lf 12013838499) (lf 9150503897146556252218) (lf 12013838499) (lf 12013838499)) (node (lf 990906280989769868) (lf 7969714090555602108424) (lf 990906280989769868) (lf 990906280989769868)) (lf 2039929) (lf 8634103132980131954716))) (node (node (node (lf 42334217805837) (lf 1026943867054456872) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958055) (lf 128651317035098) (lf 1958055) (lf 1958055)) (node (lf 136904298930391) (lf 8781623039076013375510) (lf 136904298930391) (lf 136904298930391)) (lf 3391803)) (node (node (lf 117108525670533) (lf 8634103141776224976940) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629402) (lf 1130512368053829652) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9445746397715736690848) (lf 7969849217236121141290) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3441023)) (node (node (lf 10470252690) (lf 837769592289312822) (lf 10470252690) (lf 10470252690)) (node (lf 127008023044291) (lf 1130517867088445482) (lf 127008023044291) (lf 127008023044291)) (lf 132507192090855) (lf 8634103130781108699160)) (node (node (lf 125906229436549) (lf 1035930177333149754) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396644407632502292496) (lf 7010429357724455305228) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17249018097) (lf 1035922479140667432)))) (node (node (node (node (lf 286739) (lf 963870381587218472) (lf 286739) (lf 286739)) (node (lf 2751782921) (lf 8265105231896812109908) (lf 2751782921) (lf 2751782921)) (node (lf 46734814781461) (lf 7969786154746709934100) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 1140957193) (lf 136347898544168) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 9150666050922397696102) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 8781541976481743814682) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342667)) (node (node (lf 117659959230615) (lf 9150422829054728552500) (lf 117659959230615) (lf 117659959230615)) (node (lf 4765294659) (lf 1130496975293464602) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012120989734) (lf 8781532989073698357310) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 1026904284635398168)) (node (node (lf 990878240020267148) (lf 9150548930943806783542) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1777801) (lf 1130514570298343492) (lf 1777801) (lf 1777801)) (lf 2023651) (lf 774704906270769180))) (node (node (node (lf 1409392645) (lf 1116994970222805032) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 1026938369496268886) (lf 129204227498147) (lf 129204227498147)) (node (lf 122610110881991) (lf 7969714098252183502870) (lf 122610110881991) (lf 122610110881991)) (lf 3293463)) (node (node (lf 10134659219) (lf 837764094731173932) (lf 10134659219) (lf 10134659219)) (node (lf 3691307031) (lf 1130512367248523272) (lf 3691307031) (lf 3691307031)) (node (lf 105785658228184424664121374) (lf 8781505950983259668512) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490139)) (node (node (lf 48929945329673) (lf 963869284760207412) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940561512599404548) (lf 1130517866417356832) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449960523) (lf 8191327254005001420868) (lf 7449960523) (lf 7449960523)) (lf 8855247886883911794712)) (node (node (lf 87046200935750735069642768) (lf 8634112154473037873206) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15705137346) (lf 1130534362850115672) (lf 15705137346) (lf 15705137346)) (lf 8121147495) (lf 8633995046589074866204))) (node (node (node (lf 1122313) (lf 1035945568885194792) (lf 1122313) (lf 1122313)) (node (lf 96768634470564) (lf 1117010363788755030) (lf 96768634470564) (lf 96768634470564)) (node (lf 53332287348761) (lf 7969849206241004863510) (lf 53332287348761) (lf 53332287348761)) (lf 3375401)) (node (node (lf 83418980732527781374738436) (lf 963864886713696300) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 434217) (lf 1130514566540247052) (lf 434217) (lf 434217)) (node (lf 1585320401054597152) (lf 7010555472807673069606) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3252619)) (node (node (lf 972865490711134344) (lf 1026919679543509044) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 125907840311429) (lf 1130511269750145062) (lf 125907840311429) (lf 125907840311429)) (lf 827437) (lf 9150539907251877609496)) (node (node (lf 15235113123) (lf 1008908577555562554) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 7453232278088559411208) (lf 5436465223) (lf 5436465223)) (lf 2056427) (lf 1035913684658733084))) (node (node (node (lf 81000834017453136398098442) (lf 1117015860944044072) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288703017) (lf 9150612004428334268512) (lf 3288703017) (lf 3288703017)) (node (lf 136903762043033) (lf 7305631313796454940698) (lf 136903762043033) (lf 136903762043033)) (lf 3350935)) (node (node (lf 7822122132367603810436) (lf 8855473077860397006892) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126002723126591642) (lf 1130488178931875862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772459235) (lf 7969930282029413957674) (lf 15772459235) (lf 15772459235)) (lf 837769590141796359)) (node (node (lf 1286173) (lf 8633913996089433210934) (lf 1286173) (lf 1286173)) (node (lf 1630405) (lf 1130507971886301232) (lf 1630405) (lf 1630405)) (lf 7584210993) (lf 1053925884144992280)) (node (node (lf 1026919682161262724) (lf 1116994970625966138) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15101206733) (lf 8781370831999322030092) (lf 15101206733) (lf 15101206733)) (lf 3162371) (lf 94566456066088)))) (node (node (node (node (lf 1204357) (lf 1035927976698888232) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 1008922871206723668) (lf 3288670217) (lf 3288670217)) (node (lf 1531272257522401300) (lf 7969930269934786052116) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211535)) (node (node (lf 2214731785) (lf 810742496966901804) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 1117021358905032810) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 7010510433512864399392) (lf 15101304989) (lf 15101304989)) (lf 3342673)) (node (node (lf 13745439023113) (lf 7896161325630509187124) (lf 13745439023113) (lf 13745439023113)) (node (lf 13624713411) (lf 1130512368456482842) (lf 13624713411) (lf 13624713411)) (node (lf 16577781927) (lf 7969903271426765963326) (lf 16577781927) (lf 16577781927)) (lf 1116976278524985368)) (node (node (lf 4228128799) (lf 1080963973643976758) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 1130514570432561222) (lf 58829979623499) (lf 58829979623499)) (lf 2056403) (lf 6863008536317934354460))) (node (node (node (lf 11074084997) (lf 1080976068271767592) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8412724221582542372950) (lf 1417261) (lf 1417261)) (node (lf 122609976533143) (lf 7969759134248457289750) (lf 122609976533143) (lf 122609976533143)) (lf 3277083)) (node (node (lf 10403111059) (lf 837764097147093036) (lf 10403111059) (lf 10403111059)) (node (lf 855784546461073558) (lf 1130525561388253192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15034212566) (lf 8781532972581023940640) (lf 15034212566) (lf 15034212566)) (lf 3375457)) (node (node (lf 5972959257) (lf 1080962874132348980) (lf 5972959257) (lf 5972959257)) (node (lf 14295802051) (lf 1130494776941264932) (lf 14295802051) (lf 14295802051)) (node (lf 58830516477995) (lf 7969930297422576746566) (lf 58830516477995) (lf 58830516477995)) (lf 8633895965198249279512)) (node (node (lf 15033704604) (lf 8855491097756464660534) (lf 15033704604) (lf 15033704604)) (node (lf 42336231399437) (lf 7010429355525432049672) (lf 42336231399437) (lf 42336231399437)) (lf 8523800631) (lf 8265105201110486532124))) (node (node (node (lf 9740061028098951421958) (lf 117656200593448) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1450155) (lf 1117015860944044122) (lf 1450155) (lf 1450155)) (node (lf 66526426865689) (lf 8781532967083465801750) (lf 66526426865689) (lf 66526426865689)) (lf 3260715)) (node (node (lf 99516339626131) (lf 1053936877918961708) (lf 99516339626131) (lf 99516339626131)) (node (lf 335897) (lf 1130485979774369812) (lf 335897) (lf 335897)) (node (lf 141302345490593) (lf 7231979452087373643814) (lf 141302345490593) (lf 141302345490593)) (lf 3449251)) (node (node (lf 50031738724379) (lf 9150639001836842729524) (lf 50031738724379) (lf 50031738724379)) (node (lf 12027664488512300269574) (lf 1130522264866586662) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 69826572574827) (lf 963853891597418520)) (node (node (lf 55528894308389) (lf 1116994970223067194) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 7453277314084833198088) (lf 6375989323) (lf 6375989323)) (lf 2105565) (lf 819749693805658152))) (node (node (node (lf 112711552966797) (lf 1080989262411497512) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 9150639026026098540640) (lf 7583703057) (lf 7583703057)) (node (lf 16711885013) (lf 7969741122048971030554) (lf 16711885013) (lf 16711885013)) (lf 3178821)) (node (node (lf 84022336846697872777953286) (lf 9150666019036560490540) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8523341879) (lf 1130496975025029142) (lf 8523341879) (lf 8523341879)) (node (lf 15504007363) (lf 8191210149419573297200) (lf 15504007363) (lf 15504007363)) (lf 702645107438092312)) (node (node (lf 18143888187405) (lf 918834385582129206) (lf 18143888187405) (lf 18143888187405)) (node (lf 14027382921) (lf 1130517867491098672) (lf 14027382921) (lf 14027382921)) (lf 16175194289) (lf 819740897712603164)) (node (node (lf 10846928731713944436742) (lf 1117004865827717196) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 131956429430988) (lf 7969849200743446724620) (lf 131956429430988) (lf 131956429430988)) (lf 3252619) (lf 963869282075574312)))) (node (node (node (node (lf 1597587) (lf 100064014286888) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 8634103163766457532500) (lf 58827831861283) (lf 58827831861283)) (node (lf 9003002017000365523092) (lf 5903651740395191353366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 5436088337) (lf 9150395803058917769260) (lf 5436088337) (lf 5436088337)) (node (lf 99517816152213) (lf 1130485978969063432) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008927826794610844) (lf 7674638256163890004000) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3490133)) (node (node (lf 2214797335) (lf 9150539922645040398388) (lf 2214797335) (lf 2214797335)) (node (lf 14161600707) (lf 1130525562596212762) (lf 14161600707) (lf 14161600707)) (node (lf 16712081639) (lf 8191327250706466537534) (lf 16712081639) (lf 16712081639)) (lf 774702704831594520)) (node (node (lf 4228112407) (lf 8855446061760190873654) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 1130534361642156102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1728691) (lf 9150404801462079504412))) (node (node (node (lf 13221601413) (lf 1026937269984591912) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 9150611998930776129622) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076770979996205891734) (lf 7305703369191469744150) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178785)) (node (node (lf 14161240211) (lf 9150503889449974857772) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220062870) (lf 1130488178260787212) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843297) (lf 7969930276531855818784) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 119307280507029) (lf 8634085131775761973300) (lf 119307280507029) (lf 119307280507029)) (node (lf 14295867589) (lf 1130511269615927332) (lf 14295867589) (lf 14295867589)) (node (lf 925803) (lf 8781587038866296668234) (lf 925803) (lf 925803)) (lf 837753099614896152)) (node (node (lf 2885984291) (lf 1080963974583681078) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 7969669054559328321544) (lf 114912724033677) (lf 114912724033677)) (lf 16712130743) (lf 8412724189696705167388))) (node (node (node (lf 352267) (lf 128649974726696) (lf 352267) (lf 352267)) (node (lf 1400999) (lf 1053968763756265562) (lf 1400999) (lf 1400999)) (node (lf 14564384981) (lf 7969930271034297679894) (lf 14564384981) (lf 14564384981)) (lf 3391797)) (node (node (lf 99516071190661) (lf 8412724198492798189612) (lf 99516071190661) (lf 99516071190661)) (node (lf 11511308763640348606488) (lf 1130494775867523092) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 9445746397716005191888) (lf 7969930279830390702118) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3416479)) (node (node (lf 85232590957989897477251082) (lf 1116991672091082804) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 98531217821735768159698950) (lf 1130507971483648042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076833871) (lf 8634085116382599184408)) (node (node (lf 125906229436579) (lf 9150611983537613340730) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 7969849198544423469064) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640414) (lf 963864884028997672))) (node (node (node (lf 112161730035853) (lf 1080990361923141672) (lf 112161730035853) (lf 112161730035853)) (node (lf 1466419) (lf 8855491123045232099428) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 8781415875692177211418) (lf 15101272217) (lf 15101272217)) (lf 3162439)) (node (node (lf 84023517546408279781031942) (lf 8412535051706494795828) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325111) (lf 1130514567211335702) (lf 12819325111) (lf 12819325111)) (node (lf 1876069) (lf 7674737344151785357360) (lf 1876069) (lf 1876069)) (lf 8855139800492854706200)) (node (node (lf 1279039888305586188) (lf 918834387998048310) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1712325) (lf 1130511271360757822) (lf 1712325) (lf 1712325)) (lf 974931) (lf 1026906483658653724)) (node (node (lf 127005875298467) (lf 8634103159368411021388) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 6493929535256949604372) (lf 6107619411) (lf 6107619411)) (lf 3350935) (lf 1035926877187244072))))))
set_option maxRecDepth 524288 in
private def p25578 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fc2118d5e877f1b6c33f4161879e01340ce808d0c2a18642f885f70d221a0c1f384a306ad001e5be823b15aa061c57680a704722d1c01e805f0b9e001c5d38d7f077a0eec5cf8bad009a0f3c0b08bb1033a057404686330dba185a0b0c5cf1afe12e40d884d30e45001e5be823b15aa061c57680a70762017c2e985cf077e2eb42be83cd000e353c5d8871f0d1a17ec31b8161043a09cc532471f80be17441d0839d043a0c4c39f8b9f036235ea003c15d0c6618dc2fa85fb0c2e1a34046800707390efe1d88d57077e2ec45ca88c9033a1c7a3c7c25b16fa028404c8bad071a2ae2394c2af04ca2d6a38fc31102ba0e7431b86c70d191bb659a830904b62df2362c5d102d118960578108865718b4363864a843f03dc02886270db61812044c08904ca096c5ad820b16f90226044826116da017c2e985d10b9e16342c5832b0dda235c457821f06020aa4132825b16b62df40fb86490bee18643128309166a1b1446381050e3e06e416d8da911b51b1646e86ed084612f45d888c9094e02344688277014223641fa8bac86570cac2e985d10b1a162c180825b16fa18941848b350d8a233c082872903720b6c6d488fa8d8b174445b80d11642055c3c785cf084612f45d884a3090e238c5d381b1075e007c08546258ba20994300c6c5060111ce1dd83aa86570cac30084730ba20c0415482b504c22d6c5b6804b038207dc02f86470bea194c2a0822286570224583832b1762098425e8b6d0846189444bc0a3015222c2449cd5717590cae58380890ba212a41958487164205b413080a316da189602485d106020aa413280ff16b618bc0e081f70bdf17f4326432b8952128430084730b9e165c2c68ba71afe110c2a088ca83e305b400f83ae83d7099415e41d78c9a02342fe861c82370c245be40d18ba223b2044cdab11ea2cd40448b2103322c1c30084730236034409d8109056a2d6c103820f168e2ae4020805881a316642c580d1054607560f5801903e103462e885990b16034208dc199160e17442cc858b002e007405781ed01a32d1c15281d7112e0564449408991ea2cd40448087010a180423985d102d205b40c0816f0306005c00e80a3016e2bb456a8b07005e01a430786130be217dc2f786251b5607b45a381d703aa033406880150236045c1958baf15720e145ca48f58ba2064c0ca88f49b5b07040fb4dab8112021c2e8826504c2353c5ad8b6d1762070425e84b908460c0415481f70c8e192c2fa85fb0ca618b41108dab164205b405180b701622c1c576819501f62cd408d84d3175d36ae2e9858d0b1606640ac8b07086204142e6871f05b6236a300c5d10c020c026a7c5d10342067447acb07164223b605b816c91cb023432c88df8db61852469c03b00f123262e783db07ae1e2e5cf8d7f174d180629485cf0f16180422282f11182173c47a85270a7e23e2460c5ad0bc21f766a785c88c0318043ee48b18bca2c823eec5cf0a521e2e29388f30c0714fc47b4601975e143c30186010f16112416c87de8f170b643ee46018baa165c2c586008c070414301472387de01641c84603975e17542cb858b0a4e180c16e84570c021f72301c5cf0e4614fc3924601868a10622f2c5d102d9143e13286c488e7369c239850f0d8911ce23988eb11da0bc42d685e10dc2180c36885e5175e17542cb858b0c021c8422b813911822ae41c384188d8b16642c682bc8c03369c23988eb11da0bc42d685e10dc2180c36885e5175e174445888d30baa165c2c58105020223240b68449164223040ab841b01ba1e2a287cda708e623ac47682f10b5a178437086030da2179437386010d8a07cc15a88df06a6146428788e491bf2c1c5d785970b1a10fc5cf84271191179647685ad088a1722239c8df11a623b41788dab1762179437086e70c06180434c86a31b5a1114233848108e6134c464872111822cd42da83ff085a045420a4dad8ba616342c585cc9b57234c47685d30b1a162c25488c91b53119c2e648df91a623b446f84a509722ec26d3c5d1060136962d3833f09321062230c5a708c217326d1c1a90995368617385850915367e08282bc82f3055c0bc4d9d8b5a178a32fc6df0cbd366e06d8d998b523662350c6a10c061b442e44d99850a0a8a6cbc2cf113136566b980228d77132c1fd86bb0d3a10526c9c5b70bc5364606d8d8f8b460a1c1514d8d8b4e1004231849b01ba106a6c5c5a7050e038c1514d898b461732366c6cd0b0d1a7636b869c8cd31abc35f86688d531b8c3544d878d521b8c3684d858dc61a826c1c5c909921b5436b86ba838f071c0e282ee9b030bac13082ee9aff0c741d74d7d84f2191436d865885df17441774d7b886e12d26bcc6851aef1b1c3164d75850e0a826b9c1c7039216826b8c5cf075d35be0a081b29adb02d42054d6b892a0f1a6b4c3cd07d5359e00f8319063603c414f85a09acb02bc0774d63892a0f2a6b0c5cf0ba227aa6afc35707ce357633f8d5b8db61a42220c0d303b6008a21dc4410b2210ea26ec5d30baa13a226cc4dd09b217626accab1090e2ada6abc4d5097135560f381df0045354e24e85d88d831b7c3604d51892a17626a7c6d11a9b1b8c3704a1b817e059a509ca131436112451c4a13889a114c5094d4b880610140114d4989460ffc2444d4785960b64409844d101d351616582d91035) (q (ReplayFast.packedGroup 6 0x1a6a435c5b70ba20c04287c0f30a1d138e2e7885f111217542e98e1f110e367425084a5095221ac428846909c5387e2e788890b1616342e985cd08de12044288e0f10d516de2db8b289c3b0a0417345b7962603442e785d1105622242cc858d1c3a16dc15d88189c3b173c4448afb10be162c2cc858d0ba619ac33a86eb023e0aec38988191b260b2c254888710a211bc2e64e1b96520c245b74e178b9e174470d8e171ac1191e0258b0f116207043238dac9c370bcc2e782f5137538661fe84149c2f0bdc4b748ef91de2c4a70ac5d307e615f2709c2270caa1b3c32482f71b59384612d8b109c1f16d425385e29c1b2e0c1ec8b8a9c17173c2e88235003a1792704c1bb0469381e058816c957700b402a48ef86062c422edc5d10bb51b8e2e8802700522b2c57285db816206140b545b785060be4173457f823a045c56d87291575124608d85cf0922151444444918dc609a4003811b05e215fc2c085b50b6e16b42ed82e70cd619d4358849100c20f64703827311dd381e08d8261043a38145548b6b0bca034404c8d5701462bdc6f68de891df173c70388848dc7046c139811b05e2173c37188ef05020b9c33586750dd6178c2528545110a21ac1f9855110691b8e13486e29c0f14ac44346e3800e09842c58599054637f44588b1907b2046c130858b0b32173c003826505420a8c0208dfd1c0a2c345878aa1110a08ec04c8abf0c6e12b403e83f309711b8637186e11b3923be08d82610b9e1744400821d04ca2d245548b0f013217946fe80d102d2028c5708af702de045c01480cd1bbe188e31186dd0c0d046e2e78269000e23bc3f787e90236155c29087ea9c0b2c3c29a8b1891df09b41348265000e16542c685d30416085c553838d0afa2d541be85710a3623ba6accd591541380e1058b58895b05642568b1e9c03000c02a4dff84262cda6fec0b10bc937ee6fd8dfd157605c455f4dfd82ee05cc56c4dfb95b62c240ba8ac09bf32cb40ca8afe9bdb2c940c98195161e034457b4de19bda37845634df78b9e2d946bf8b628c6f070431b4df58b9e0eac1dd83b1004e01aa6f9c04b1b5a07ec2858b629be3045c07b4def8132024c54d4ded848208ec59c46098d9e18226efc04b041a377a6f5c5cf07b20f745a98d7f16a137a6024808d11ba03fa6f3c423085212f45ac4de581420232332c6e30cc9136e26d81b89bc70abc4d743bb8b9e35fc1d58acd07762e626f0c2391585377e01480509bbb2d4c2858b968cb7196c03648e591ca09e26edcb5508e62b126ecc5cf161a2c642858d7f162d375e5cc8da9175537565668da915a5374e01e80788bef01846e9804b1b522dac2e8819d011a18642fb83010c920aa40fd4dd3814202645b38377155117d611b80610096185c30c85f50bee18cc345864903f2003c009815d073a05bc1d8806700fe2b1a323c2230c8e1b7432948d991b219226e8c55714c535f65a98ab11b7602646be4dcf811a01ac6e6c6150db6183a6e5c03300f137262e885cf13ce155c4f148c78baa00cc01a818e8bff0f641ee8b968bfb1a2404685ff0c3d17c6322864d0be217f43028687118d371e2fb8dc58c3202326e1c08d0c2a18642f885f70c0a1a0c463c8c700a9370604683590c3236fe36786829b7b193435a86869b7707040fc4db986260d626dbcd7b009611cc5ba84bd1b52108c6dacb730a1636ce189835e9b630dd45b944738b9e11ca300c5d10c0136be28583589b571ca45934da9886e12f26bdc5cf07b20f7447ccb751afe2dca477c5cf11de23c42ae88f89abf35fc5ce4d4f8152233a47ac051000203da32dc6110dba196a476c8dd0119233e467808c91c71b3c31548df86122caa46ec62b11b31b3c30c48d186122c22467c61b1aee03da32ec5fd0cb9232e10b8aa0918f00141ac48b180ba017c58748979622066457c4893961e066457b47e7830e234a3c7c6db0c4d1c8e046871f91be181208dc5cf0fd21fbc2ae87e6800f046c003825b04c2093a376c439021518de02585d1011a18642fb83010c920aa40fb411b8c6e001c1258b7d0dda2ae410b8723022618dc08d8b350e522c846d382a90dda2ae4023800704922db438f85f10c4e19146d68b5b056a2c1c44b873f833203da38fc7231b4e18dc003824b16fa1bb455c809902362cd42cc858d0c0a1c7c0f547239b4e0aa431b800704962df43768ab9008e046c59a824916da09945ad820d1b5a19142f887228e53060c3624723842e026402386050366061c5768029025a014238fc047022604ec028802915d91bb62e883010c6e00f408d8b3504ca16642c682bd0d1b050402c411b8c6e001c125811a8c6f001c2fdc25b01130984128400784c22db4376825b16fa022411d8ad504722d1c01e8079030e2bb40c18b210bf605bc00345fb826204b45d7838f1571001e044826116da1bb412d8b7d04762b5411c8b47007a01e40c38aed00fa017c053878f000e2c1c02481990e5203dc314862b0bea17dc319861902ba02342fd88c9174e2ec41e68892800f1e3c044826116da1bb412d8b7d04762b5411c8b47007a01e403e83b100be175400385fb174e121c5d88d57175a0f0c25e84230c6e10dc5cf4637879a0c4c02683570cfe17c4302869107d209c402b8387157117ee1d885cf1afe0ef41dd8b9f172a2eb402683cf061e05845d884b9097a) (ReplayFast.packedGroup 6 0x67402e80471d0a2d746fb8b49011e009c1ed820d1c913a66131826704ba011c5b28b7516a602641068575095707042e785d10ad614240fc81d70c9212ac36789ed0caa09cc1104dcd84ce0974243819d02c2017402385cf1b9a3a646bf83ab075e0ec418683171d3a14242b5856d1d422d545bb8b991722083404c83db005a3922750c19d00ba011c04d83d11d3f023430a86db0d220fa274ec19d00ba3a745aa8b771732083404c83db1b853a760ce805d008e026c1e88e8f16a22dcc0e08e9b841a075a74cc0470b9e2e845ba8b5301360f440e0820d011a075c30a86170a121b6c36e856b0cb2194c2b682791d2f15141134e9584b62dd2749c30716593a461ab80531b9f108c089810a9b9b121c1318e911bed05860b082691d262e220b0c15702b201740238dcf02c20f8412e826904c6395c5af8e4f16de023c013823b1b9a01a20b0cdcf00ba17542e78e9507560ebc1d8830d062e0f2c03182691cae05847394e959b9e121c1348b829d270b8c1318b6a9b9f0b8c6e782631ce1373e171848702ae056402e80470b9e0f6c74883e104c62d9474283ab011e009c1d88dce9d23121c2e78e8d07560ebc1d8830d1d1e098c5b34e8f80ba058604d81609d1b098c5b24e8b976210a45834e8995a611cc5d54e8795aa11cc5d64e5797122e1456584871cad3a165b58ac716ce121c2398b649d072e7c59585ff07a605cc1dd4e8195f62bfc73083a29c8f186c36386b316be2d8c5928b6b16da177425784c50986391a71cc5dd1c7139fe30f808c9cfb0b8c731c5351cc2398a73dcb05090e2bfa73ccbb1090e1e2a73bcb0707b22bfa73acdf707b22db23c5c5cf0f1539ce2e78b81171235fc2438b829ce337dc2438b6a966322c42e88e7113b2058c0548b309ce338bc1718af716d6177421484b29cdf0ec41d54e6d822e014a735c3b107cd39a608b80f89ccf011c08e80f89c0b0b147028b20874714d41d14e65898a38aa731c2250aa20e7a730c2e30022004c0b1839b044d397e1828b269b87011c6e14e5d9afe2e922ffc5ff173e0f545d34e5b84722d7a72cc6150119395e2398b829cab22c458781c103ad394e1838b749ca3144c5b94e4f8b9e0f5c1ed8b831c9b35fc5c04d5f9abe2e92725c3071649392604686150db6181402a4e4796d20dcc5b34e4596be2d942ee848714c5390629a8e409c8714d44e9437986d20de421e41d783ae07e2720c2230aa20e8271ac5cf07b20f7471a46cb8dbe161e365858690130bd44044e378ba238dc17982f713b138fe023820900560142391c72300ad38f608e8097041a087a71dc04700a538e629a8ba48bb7009c0148ac50bb62b7a10fc04711ea1ad432681f7001e000c10f48f5808e183431788f491930f7c46448d991b207ea71bc5d113360bd44b34e35965a35fc5954e3387ae0232718cb6f05622be2717ce2f1641389e0e28e269c5f0b8c5b6467b8d9e19ea716c25716911a2633786889b9b37340464623811a188c1f34e2b811a0fb4311cd5b0c29033631180cc9c532d741718b6e9c4f173c2e88245046921ae4c5886a9c4b011c047806900a6184e30486129c4702a407b4da787fe128c24548d1894629c2465c12f024a2b5a333c6df0ccd15fe2e881690baa1794058819100c603442bf8ad702522bc2162c2c501a212442cc858d0e5b07ac15d42c5858a1cb456c8e251c450b166d38b110e5a2b6416288d1028a232a468cda711a22c42712c2c51b4e085c5884e1f8d060d6270ec5990b1a0ae26d3c25b092216642c6825905711cb616282cf0e5924a61258dd28e5b030c2cc858b05461cb416285cf12520b644ab493588fe11b425b49298b9e24d44ac858b0b1a174c2e6846f090224a425b84a9163d1cb6061858b0b32369c151872c9b4f0b3c1624aa1918e0162396c5cf0e5a04b40988aa1071e2c72598cb050bba2c1a56dc08d0e3f1c7c0294995802e00cc0c8816a9317262c5788135153d262e0928121154521ae5818b31023a2ad239bc6830dab0c4c1ab44919c2e1242355c5530a35191e372850f8dbe1aaa248c2c50ba20c042c5858d0ba6173c16c82c705ae26e44dd89950e6e17342378481131612dc2548b88858b162c2cc85cf0ba212440b680b1058a206416182a310010b1616280f30b32163415d850f058912462e788890ba220ac17a885f0ba62c4c12d830116220aa4130826504d22c3c5868647046e09cc11d8885157e15f41c684730921138e36b86d4858b173c16288010b32162c15180c309c61744415888905ea16dc12d8e1f060237f409d82b5055209845888b0d03662c3c323818704762afa2dbcb1301a22bea162c29709c6173c2e8882b11120b14577872902da007400b80b115ae0a6c57981e905ea17ec57d42c58b9e0b141688712858b034427185d50b1616342e985cf0b2e050c09d85cd163a106c4438841058a112440c810510a1138e2e785d11056222417a85cf0ba220ac2c585990b6e2c240688dfd0bca2bc456d801710d6138c15186e510021b7c140866705cd21ae2e7871300b2045c55145b78b6e173c712871310d61744415858b0b32138c6d386e50dbe199c3558e2701860a8c70e88009c4f173c42f88891c3e041442883ff0952122a712c86b022604ac0998e1f01a22b64711caa11c4300d402c4e1f95de37f456b46a58d4a1afc374469b8dbe))) (q (ReplayFast.packedGroup 6 0xf740238b590382142c0fe835906ba0aa4158800508462c14029866d8226043a2b7c16100de2ec42e781431afe2e741ee805d16d6097c5ac850b0cda09845c4819b0add19b60378b6b0132095c5bd456f84be2d642e78d7f173a095c6e18563841a2dea0a1c16100de2ec45d2814301322dec12d8b8904ae2dac29a82e304b2026c5d58375095b2d645d885950b1a173c2e88b9d0957146c121c50b13c5050e0b0806f17622e941ec8143171209845b5853504860bf61328b58848701bc1308b6b00ba054c2e785d104b62dec10688890c6e12b4415414382c201bc5d883d900ba011c0cd808d0c2e1b7431986530d16050c12f8e7d16d5050e0b0806f17620f6402e819b008e023430b86dd0ca62d640a18b6b0a6a0b8c0e08226828701bc5ac816117620f6402e819b008e095c5bd820d0ade173c2e888e5046e08d40e28243168901be0b084ab00de050c17e8563011e026c1328e568ac701bc0b084ab02860bf45c588c9033a017402385cf011a185430c861d0db61b3c35a860f0d221a0c36487cf04ca2dbc73985630af6395a2b1ce8f0ae219b42b147cf84b2050a336c0470b9e1f3c2aa866c8f9f011c2e78b4e8cdb0fb41f484a307620d5c18683ac85fb067402e82e304b21f3c2e783af061a008412c821b1afe232402385d1011a1f4430a86190c3618742ee86db0d9e1b1c35a86910d0619b43648daf05fa371c2398251116e376c2b28e9904e62dca6edc2a90a12080a6e3c30316ed36be2e785d113d635fc46480470ba60f842be89ed0aaa15c45b98b4f9d320d7418684a31cd60eb23e8c30316f915ee11d8e6f0fa107d60158054828701bc255816103ea15ec04c808f0136395c12d81428af70584255806f03ea2e2c2e783af062e0c346bf88c9033a0174023808d0c2a186436d86cf0c0a1a0c2bd825b1d3a371c2858b4b169e00b410b80548af705845c580471ce636bc5a641f58b9e0ebc18683ab076216346bf85950a36086c464819d00ba011c2e882f105c609ac0fa808d011e026c1dd8e870bba279c2858dda83eb16342ca851b033a173c2e8861b0d8e19b475485dd05fa279c4f5855513da3a8441881f50af62d52754c61b0d8e19b430c86cf0d0623240238b5b173e3aa425483569d3b2e045a88e1316e53a3e02385cf095212941ab83e7151b0c341d883ac80df01bc546825f04ca2d7a546c16100de2e2c464819d00ba2a3413082571ce62d345b7850b013208346e14e858b9e155c2ad8dc902ae1f325c5c00717152a360378b5f1ce212ac2e7825b07560ebc1d8830d1d1e3a72037c4ab02c223240ce805d008e173c1d583af0762008400d830d062e01bc12f82591ce22d845ae8e8f005a0264742808d00c6185412886db0c1e19dc036832f1bc213fc0f6406f8956173c1d780210ba22a3412b823500de1f3e04c809b02873a8c2398b7680df08dc0b0858d0b9e12ac6bf85950a360ebc18b801f075623240ce805d02a6011c2ea85d10b2e023430a861b0db61b1c302866d1d4a17743e783e108e601bc4f582fd13ce0aa42aa89ed07e6277425189cd088610e40848143027e06346fd87ac80df0174023808d0c2a1b6c30785cf07560ec40ab806f1bea2b14564850b1d4d1f3e2ea85d30b9e17441e5857d00ee1f3c0ab89eb13ce15544f647cf8b9e1f3a752c04716b62df45ca820d15752a3625585cf075e0c341d583b102c239c45b68e8f151a023c74247d1804e01b23e7c7d30fa215543e74a8d8bba0584464805d033a011c046861d0d6a1b242c685cf095635fc2ca851b1ce22d242858a8d0a7e1592255c48702c223240ce805d09562d947558b8304ca096c74a8ea49d57121c75582591d2d3aae0b08487174e17742558b6505c62d4c15582f10b3216342e882b912e93aa615582fc89570584464805d033a011c243825716ea026412f8ba704c22e0c2ee84ab1d4e0dd46ee4ea7811a187435a86c90ade159274ac0991d293a5e1818b749c932e9c2ca858d0ba23a5a255c161090e23240ce805d008e2e8404d808d0c361b1c3368e4916ca12ac5c1826504b63a965a98b751c27083431b44ab890e2e845d385d30ba20b8c2ee84ab04b2384a255c48709562e9a74bc51b1bba279a724c8c900ba06745d0809b008e023430e86b50d922e9c130825f04ae2e0c5a98b750bba15c410685630a8a2392709c57d16ea15c44f64d61974217542e985d109ca2cb426289dc8c133a5c11044ab85c606742ee82fd090e08f61558b5282c3017402385cf02c212ac11e8d7f04c60ebc5ce8b6b062e2e4c0168d61175611cc569808f04ba099c5bd8b5904760704106822100aa182432a4d6180ba011c04d83cf04ba099c1348b7b16b22e24106819b1c9108f6255816100ba011c5d2823d04ba099c134826316f62d645c48b6b01320704106819b1d4a2e7475383991c263582753c047011a185436d836b0c0a2aec5c94ea58b9e0f5470f81d6847b12ac5d2805d008e173c5d5809b079a0974133826904c62dec5ac8b8916d608340e0819b03ae14242b5856d047a23926dcc3cd008e36e274cc04706b1387e2848dcd8aea15aa255cdcd07c2098c133825d090e06740b0805d0b9e3a646bf83ab08e60ebc1868e9d1d460fc402385cf0ad614246e38b5116e608342554dc7808e0f6c6e38e1e9d4702640478ac89c3f011c70f4e9d890e) (q (ReplayFast.packedGroup 6 0x95c59244ab84ae2d9a112c6330ca61a2c33641f586a616542c685cf0ba212ac5aa415580de173c0fa82e3044a0e4c6bf81550a62182412c8e530ca30f4c133878a8c13173c03783af062e35fc5c684b900ba2d443d5825d16e608340e0802d008e015430286db0ca218224e2c54504411eae2e783ab1afe0e4c0a985d50b2a16342e8878b0a360f4c1dd8b9900c6355c1f98e83031a1eac74287ac8a630554037822503ea0f741e7853104ce196e2e783af062e12e41d5825d07de011c5aa8b771722083401680550c0a1b6c3228dc28a63173c03784b9072b0eac1f78bac82ab01bc11284b9097e12f421185cf075e0c5c18683ab076235fc0fa819b00ba011c04686150c321b6c367860f0d221a0c3158b45171a00b40aa8dc704b22dcc1f383bb047601b20aac2250b9e01bc1d783171afe12e41d583b1061a12f421181f500ba066c023808d0c2a1b6c34886190d9e1a0c5a28b8d005a185c36e85f30c1e12fc0e0801502aa0f9c6fa422583ea0b8c0cd806f00ba011c29884bd084635a41128b971b5210bc57f8ba30152049407c862d0d8e195c1ca8267174e0f4c5d08d57165a0c1c12c8b74872b2bfc17885990b1a17445a982c103820ac41138975043e15841068ba704ba2dd2112c06f03ea14c46b484b905c6066c02e85cf0ba20f641e683950732271432d82671c7a2eb431683f30d8e27a432b8259044a09cc5be465b8b9e174417885990b1a36bc12e85ff0cb62d6c6d482b1058225ba6d7c2f10b3216346d78e5397322dcc6ab8307165535a61a983d5079e17fc5d08d57165a0974729453183ea066c037805d008e023430b86190dba1b3c31986530d1618ac2988d690cda2e5c6d48aff097a02a4211842f01f204945d14d698a6201740cd8047011a1864367862b00de12f42118e3d04ce371c6b48143172e36a457f4e3d897a108c0238b9f0cb610bc05480f9024a2eba6b4c06f097212fc25e842303ea01740cd8047011a1864367862b0c2e1b7432986150db61a4417184a10b9e371c0e08227072e050c32d825d1bb615ac2b68d6907ea380e6eb8b009bb7011c28481d7041a394232dcb9f1b522c1a0a1c19b00ba050a298c1f500ba066c023808d0c321b3c34186170dba0b8c037865b097a108c1ab865300ba004c29882268cdb0b8c0cd805d1cc5196e336865b04ce2e9a336c66d03ea01740cd8047011a186436786490cb62d4c5ba820d1b870aac6d6482b897e0fb2336c65b04ba2e9a32dc1f500ba066c023808d0c321b3c34186170dba194c319806f1cc222da0fac19b00de01742e785d103ea0e4c6bf83ab075e0ec401083170cda2e4c12f8263046a095c11b8dc30f162d445b98b8d07a6083401683bb0cb620aa6e1c3dd079e2e547438ea5005a184c0364b938b9e12e41d583931bee0f3c1f78b668cdb12f421185cf075e0c5c1868d7f008e19b412f826304ae023430a86190db61b3c30286831d4a2d146e18b50968b011c1ab466d8b9e0ebc1868393008e37dc2fe88b683eb066c0378161172607d41ee85ff07a60f6473a8da91742097c73b8d571bd60ac45968e3d04ae2dd20fac19b00de0174023808d0c321b3c341862b03ea097c5b28b4516c636a457b84bd0152108c21780f9024a2da20facb9300de2d3c12b866d00de066c02e8047011a1864367862b03ea371e0238b511b522bd425e80a9084610bc07c812516ad07d6023808d0c321b3c31586150db6196417885990b1a173c2e884bd0846370c6d4842f05822de410681f5046a08dc13c8e170aaa155c75341f58c321b3c32486150db6181402381bb038a07dc15881f515e52de60238e3116f22be409280fc9b87186436786490c2a1b6c32c8605008e173c2e88b73041a20ac11b8235003a06ec0e281f716820aa41588e3f15fa044c084482b84f20c1c2b88b2b1aae2e62336c05d0336011c04686190d9e192434186150db618141a9882b16a637745ba820d03f207ec009800305520ac41af805115fe108c336482b80ba011c04686190d9e1a0c189882a969f01740cd8047011a1864367868316ca2d246e18b631b522d3c57b4dc3808e0c4c28586d58daa0d7a5c9c06f02c20bc42cc858d16da2e9c12f8b930bfe0e646d7cda90582385a5c9cb6d04be2d6c0cd805d008e023430c86cf0d062d145cf8da9160e2d3e25e80a90562108c6f44b45862622de023882b86ae1b5621184bc85fb095c5b6416184ce12f40cd825d02c20bf46d4842f04c62d245b48b5d15ee049410682b1043d0bf617e856f87aa3a320b0c19b00ba011c04686190d9e1a0c0b082fd0ac712f4211819b00ba36a41318b4902862bda17ec26316c5058625e8423008e1b54746414381520ac46f4406f8b2a16342e785d102c201bc5d881431afe2e742b7882b0f9e2e2417e815904b62dec1328e0316b2146c285882885fb2ec417e83dd00ba011c0e0825b0a16158c0eb47cf905601740cd82e30f9d20ae047809b1d111f3e5d885cf1afe2e741ee8047011a185430c86db0d9e183c30286830c921f3c4158b7b116e27b45d584730af62b4a4f6c5d30b9e17441f085710afa27b42ae89e8916f011c04686190d9e1a0c30b86dd0ca6370c1ac821300260c3c5a282211726070c2828045046e07b2415c5cf1afe2ec45ce83dd008e023430a86db0c0a186436786830c9209643e7cbb1173a) (ReplayFast.packedGroup 6 0x194c34586830c560db41f38e3d1b8e35fc6d481431d02095c5a743e7897a108c12e805d0336011c04686190d9e1a0c1b686170dba1a2c32986330c2a1b6c3488605097212fc2e78b51173e0f9c1d8861f07562e5a30fc06f00ba187c1d18e2a86db011c300415580de017402385cf02aa19b41b68b89170206746bf8b8304ba2e2c04686170dba1a2c4c58b308cdb173c1e883cd1abd0db60aa806f0ba20974729836d0c6f2d645ad85dd13b20b8c716436d80ba066c023836d01190ece15581fc86db185c36e86330c2a1b6c302819b00de0174023866d06da0b8c0b180010c6d0db630d86c70d66185c36e868b033601bc02e82fd11be177425784c104ae37dc5b4839d06da0ecc5b04e538ba22e745cf85dd13b20b8c715c25716c537d6023808d0c2a1b6c30280550006075a598c3a3074d262e2e78d7f17060c441b78b7e91bf095c5b548298bba12ca336c6150db6181402380050c6f083c02a461f8336017402380051cc201545b182091c4e2d020aac06f00ba011c2ca858d0b9e0d4c1e7825d0a3605545c48b4d17160674285808d14c6297c30a86190aae1b6c36786910d060fb4253860082ab09741e7806f00ba054c02385990b1a173c0cd808d0c2e186430d86dd0d9e1b1c31986830d661804211861f075e007c12b81551661187e30c86cf0d06185c36e868b0b1a0d4c2ca851b079e01bc02e861f1d3218dc6ee850b074638b231bc3cf00de16341a985950a36187c30b86dd0d1601745d88ba7084a0e745d783b307062e5230fc31306aa2e945d385dd14c518061a9835706ba0c341898d711bba2e9a1d3c25716bd089e2cc858d0572043a0aac2b9022101be0378155044e025c04c809b0a62096c3044227844e099411383a702aa173c5c08d7f04ce383441442278c3e0e9c03784a1044e19b44c586371aae237c6d486009b8702a473348df91be2dca31bc05d0b9e2d545bb8b991c0608346bf819917420f6431b826116cd262e12d866d844e154c1d381550b9e2e044148d7f1c19089e0aa8b8b04d201bc0aa84bd0972187c1d384bf0846017402785cf169a2e045c2866d0a6235fc6d482631aae262c0c98b8315f62d7c41483990152070473386270c5a1b6c363863f0cae06bc0ab82268c3f055430f826717160f4c13288289abb119421f461f87c20e9c03784b9097e12f421181550ba6174430f8b8b07a620a412d857d11ba36a46ae85711b8606640ac8af5041a20b26e1c57107a601740238e2a9b731a441f64d5d80ba054c5a5889715f202a41578de891bb0f842e9857d0b2a16342e78b5116e6146c106857113c920a61d3806f097a108c0aa805d008e1eae5c08da9085e2bec5c380a903320494391c08d11ba03e230fc15504ba0e9c2e782691702187c6bf83cd1705187e1d3806f097a055402e8047169a2e045b7820d1b5210bc57d8b870332049439143a780de12f421184b902aa017402383a70c3e099c5c5826507ba19b42988193026a023430a86190db61b3c302868300a600141ab461f874e1eac1a9815500de017402385950b1a174430f8b8b0a360f7445b86830d9e1864046819302b218246ae8d571646142c10688289abb16341a985950a36174c5aa857d0a1607d230fc3a70c3e0f5403784b902aa173c1348b85170627b61f783aa8cdb2e142688b868c3f0e9c3d5806f097a108c02e80470c3e023430a86190db61b3c302868306ae0c3400283131ae201545ba820d16a5187e0aa806f032609a4298cb851aae2ca21d3c7ab00de12e425f84bd0846055402e8047079e0e9c1338b8b04ca2dbc2b883ed0d261a5c367866f0d06187c1ae808d02b227b21d3c3cf0f5601bc25c84bf097a108c0aa805d008e36bc5c5853102b2023433683a68a6316341a985950a3614c46ae4daf879e011c134826316be2d345b781c1041a2e441ab830d062635c45c14b918b9e19fc34386db0d6a1a4432683ed03f215b4284856a8f5709643d54b8d88ca13a25a2c50917211eae0aa806f00ba011c12e8b8b07ba2d1445b86830d9e186404681930f56096c59447ab9aae1eaa45bc3dd06a612f42118047116e0c341898d711bba0d7245bc3dd116d2d160aa825d17162d14285825b16992d16023806f097a108c25c84bf02aa0d4c12e8b8b168a0e9c1ee858d0b2a146c02e8b8d1abb0f746e48b9186ba35741f643a787ba0d4c2e786150c321b6c36786910d060f9c1ab835d07620c341d38ddc968b05541a9825d17160f742c685950a3601bc25c84bf097a108c02e804706260d5c33f86830db61b3c348861907da0f9c1cb8b45171b05640464b458ada173c2e889eb0ab607d24f2c87f110a157444647ab84b62e12336c6190d9e1a0c30a86db0d22011c1898db906ae142c2118b4b096e15c441545318a1627b45a541f58ba237244f2415580de16642c685cf0ba20bc40aa80970132023c04d86090a620b8c0fa8259077619b46ab8b2d16562c8c6d4825d05822bc459a82b10a6a25ba336c2f1094216642c685cf0ba22e846eb8e0316aa0b04158825d12de14d45d641f580de055404b808f013619b404c86090a620b8c02785cf06a612e412c81f508e60eac59783bd09a60e42336cad11aae2b020fac3530b2a16342e785d104ba146c0fa8d57165a2cd45918535048507d65d08bad0a6a07d2304cb271aae2dda298c4ab1aae)))) (q (q (ReplayFast.packedGroup 6 0x185c36e86530c66185436d860502a609c2055c0ad07c205542e980010afa001403780f50b0e066c0cc80ab06e5161e00080ad07c205542e9857d000a01bc02e80470b9e17442c38b8b169a14dc2b889d7041a142447281d7046e38222c3c001015a0f840aa85d30afa01bc2e885870ae229ac17a89d48b0f000402e8047011a185436d8605015a2d6c106850d80aa000c28645378b9e2e2c5c08b5f0ae235fc5b0427196da38bc138450d80ba011c04686190d9e1924037820d03ee0aa471b439d8ae2177453540f58b2a16345cf851b13ad02b61f081550ba600042be800500de017402385cf16de2dcc5be8b57033635fc12f8b75011a2d2c30c86cf0c560e745bd85dd015a03d21cec4bd086e108c2178b7881eb066c02e8047011a187435a86c90c361b1c35986170dba1a2c30a86db0c0a01bc41485dd084612bc2b283e316620e72056ca670aaa29aa000c26904ce0014000819b03320dcc5c080ab9b522bea000c00501560554037805d008e173c0008b81169a35fc131820d17062d7c04681c10c2e376c36e856b0c661a2c2b688e5046e08ec11c8acb167a00f403e8079076205bc1d0821d02bd000600280ab00ba011c04686150c2e1b6c36e86050c66194c05682e3000102b60028db90157154c0aa806f00ba011c2e785d116de2dcc0cd8d7f04c62dd41338b5d1c522d2c0e089d313b2376c046853713a2185c2d986dd0a1a18cc36181630dbe02b40558586800b0f840aa806f0b2a16342e985cf06a600142be80f504ca001c28d89d716822d2c285836d9ba2297a07ac3e102aa174c002857d00de011c07a825f16ae0db40cd8373171612f425c857113ae108c25f8b4486db001407a825f00de05541f085d30afa2d5c02e80470b9e023430a86170db61b74348868b06da2e2c5af857109a20fa47378b8286db001407a825f00ba011c04686170dba194c31986150db61a44302806f02aa0f842e9857d16ae0db4171827086db2db42b88a6b07da177425f84b916d503d61f081550ba600142be835300de017402385950b1a146c07a808d03362e2c4eb8b6e81eb0d4c2c685950a360f842e9857d0c2a186436d86cf0c0a1a0c324836d084612f402980f513af15c45a040f58846011c5ad8e8b041a015402b8003022607dc154810e80a70d4c2c685950a362dbc5a58b7d16f617742858a62800b09a40aa8267000a066c1b984bd0972108c25f8dae800b01740238b9b011a185430b86190db61b7436786050c66194c34186491b8600041718b4d041a36b402a8057055200140898357084603d40878afa800301bc02e80470ba2058c138800100aa014c29582dd13ad370e02e804702aa023430c86cf0d06185c36e86330c2a1b6c302821b00de38a40b180a300220004054835700a6373c57c4b9b973636e61318b9d80ba011c04686190d9e192430b86dd0c66185436d860500de2d245af820d00aa0004001816305e607da5cdc15504c62d725b0cb830a6a2992138c06f00ba011c2e8816313aa0004007805504e208825abc5cf0ba238a45be89d313b2155c4ea4b4f96f610a457c4b418b9e29ac532855d14c12cae2b8821710c12b365b788d916f9237e171882282ab09640aa48d98ba20b8c2ee89d88f9f12f46ae84b88f57108c0238b63086e10bc57b8b690152049407c463f8b9e17445ce8b6b176235fc1718e43174918de037805d17622dac3e78ba509a30c4c1d14373833606745c4415584b605520d7c8d90119055603785cf035e055412e8e0d05fa39320aac155035e01bc02e804706e62e24298819304ba12f417e8423011a2e0430c8da90d9e2bec3158dc286e706bc5a6806f00ba011c2e7819d04ba2e2c04686170dba194c34582fd170235fc5c1825716be070472042fd97162d342ca858d0b9e17441a9850b0a36297c4e88a630aae095c5308b5f04f6087446a41af82aa01bc2cc858d035e0bf412e83730c020e5625c85cf0bfe27b45cc43738972173c1a983dd072a17fa17ec5cf04ba23245d883dd07b2397472941af8336017402382fd04ba023430c86cf0d0618ac1b988b71b8e0bf40aa819b00ba011c037825d011a186436786830c560dcc45b86150db618fc30284b9097e12f421184a10b3216340a18e031aae13440d786019b520b0471b41af96562e6c09a81af1c7e05bc0b98b4112522b321b9c4bd0846011c3008e3c85fb01bc2e8825d0c6e066c02e804702aa0974046861b0d8e1acc30b86dd0d16185436d860500de173c2e887ab06a635fc17e837305c6274c71c89d886e70d4c46f837304ae37da1b9c19b00de177441484af04ae2d9c25f842300de0174598839d07620dcc1fb8b690a5611345364b31808e0c34002836900a6015429182dd14d90bf60cd805d008e023430b86dd0d16194c319806f05fa1e2c17181c11cc20e740af82210762019c0b7823700fe2b523d5c06f0b2a16342e8851b1ca61eac28589d114c60b8c4e2c5dd11bd1eae30b86dd0ca601bc02e85cf0ba20bf417181c1138a274a30fc829084a0e245ab43e78a66274a0aac61f07ce2d340aa806f00ba011c25e84b904ba108c25f8b8b0f5616542c685cf06a60db4285851b0cfe298c52f86db0aae36e24c5c6dd0d150f9e1f3861f879e0f4c1e6825d0f150f9e0cd815500de017402385cf097a108c12e808d0c2e186436e86cf0c66) (q (ReplayFast.packedGroup 6 0x2dea055c25900a601bc0008099011e026c00780ab07762b2c5c58473170614d40aa800f00de000404c809b06ea02aa0aacb4d171616542c685cf0a362e042858a5e80a7000404c8155001e026c04b860900de02ac5ae825f00a636c20aac3a704b20eea056c5950b1a0d4c285851b138a298a055c5950b1a173c2e88b77170a2eb425582e313a6276429a855d174227446bf82590a35003e12e8001013201bc5b78e3704ce3872000c06f02aa003c00080ab000e099403f83dd1bd6098473a820d015902ae134800080272dd41eb8b7a8003003c0aa806f0b9e1744009836b119201fc055800105c6274c4ec856102c10006007836b119200042e78e0d17162e246bf83dd07290dae133839d06da003c0458001008e013c1d083bb1c9e2d345c48b81041a12f42988d57086e10bc2118afb10d602a473386270db61814028802d06d50eee03783a39c3a38da1d0c39d06da004c00785cf07aa0f6c1d08b89170627b425c43a1801e0f6c1ea800102aa01bc17183a10cb635a21d0c21b0ba22e94239825115a608ec457439d8026003c000806f0b3216342e785d1170a099c1718b55073a2e646bf8ba107ae380c6eb82b10582259a1cec00f04ce00041ea83db1742196c5d5436d84ce05545b78013001e01bc2cc858d06da2dcc00283d70c022dea1b6c00f000205541ea83db16ea196c5bd4013801e00040aa85cf0026232403f80ab02c60f741ec82231aae0e5471a8d7f060e2e0a111c5cf1abd058e5c58161976203d66ab8307166902ae00788c90002173c5d68bab07ba0f641ca8d7f174101fe6bd8b7c8027003c1318b5f002637dc1c983d702c22daa009c3db0ade2e4c5b5400f80de02ac0078013000e099403f8217015b011c02785950b1a173c2e8882310ca217c2ae821d0a6a155c42e8d7d1afe146a03fc00f0026099400380ab00de01740a980470b2a16342e7826116920834432885f0aba155c42e851b06a637dc2fb8893011a17d4472401384d2003e055800100de017402385cf01ea02b412f808d0c2e1b7431986530d160db41ce84d1001e2e2c5c08d7f170614d41d183a10022004c1d8815d044605bc11b823b00fe2b2a007c0f500ba173c2e882e313a6058c0af800f014e02a40b78221046e08ec11c83bb0a1a3a0446c85350c7e36a45cb44d1873a0db400080f500ba011c055808d0c2e1b7434586150db6183c03785cf0a6e2e145c584d1170611cc2bd8aca8a6f0e741b6800101ea017402380ab015a097c04686190d9e1a0c30b86dd0d16194c319806f0b9e174417189d313b2058c0af8011001e029c0b78221046e08ec11c850d11b2157436a86368a1b2bb456a8b47008201e21cec0ab015a097c1818b5e86db099c056436b86d62dfa056c0ad000203d402e8047011a185436d860501560db41ce8b8486db02b4000836d16a20dd45aa436d800203d4055820d00ba011c04686150db6181428640ad800203d402e8047015a023430c86cf0c92185c36e86530c66185436d860501560d4c1b6853705c62d345c5820d0a1636ea29bc58d0b2a146c0aa806f00ba173c2e889d313b2058c0af89d1001e029c0b7855d04422bb475282370476010c1f3c07915a90db62c680ad0b2a0d4c28d800101ea02ac037805d008e173c2e8836d169a2d7c5c5820d0a16297c0eb8a630376155c1bfc235046e23921b6c06f02aa000405683e701ea0174023808d0c361b1c35986190d9e1a0c1b68b5b116e187c5ac436d80de0004056858d0b2a0d4c28d80f500ba011c04686190d9e192405585cf0ba2083429b836d0ada239411b8e37046a0aa40dd81f686db16342ca83530a3601bc2e7837f0a160db45a0437f80de055400083e700ba011c04686150db618141bf8ea48a6f0d4c2e88b6d1be6142c4e882f914c50f9e2c6859506a6146c2e985cf16aa15f45d6850b06da29821cecb81169a08341b58abb16fd02b600080ad01eb066c0c9853106e502b605680f5015601bc02e8047011a185c36e86330ca60e745a682e302c6057c007816f044208dc11d8239158a374c59b439d8c321b3c32480470b9e083470f8dba81eb000403785990b1a2e1415c8e36815b02ac1318b5f03362e72055c00102aa01bc2e78b77015602b45be8265169603d4002827184c22d7429a820f10bd03d61328b4b16fa16542c685cf0ba20d4c285851b14be274407a821b0a6a08745ba88d508e60942056c269015700040aa8b771b6205545b7819b00ba011c056808d0c321b3c341806f04e2097c055427196fa22dc02940ad82aa01bc2e785d1015a00141318b5d1c520f9a056c15516de066c13180ab9b862d72000c15500de16642c685cf0ba200041e783d3079a19b43c5865104d200140568d7f1b522e0c5a980ab02c102b61e983cf079a1e2c336806f0ba22d445c08b97041a098c46f8b9281570b0457f82e30562259a002c5cf11f100061f0815500de174c000857d0156001c595800502aa00040558265000e237402e8153008e02b4046819d112e36a45bd40ad8c2e1b7434580ad01eb09845ae40ad8b9e35fc5ba806f00ba0e8c188836f16e102ae1f081550ba600042be800500de017402385d1015a02ac12f85370336023430c86cf0c5603d42b8839d13aa18fc17187ab097903d600080ab04be0174023806f000a0f840aa85d30afa02b429b819b011a) (ReplayFast.packedGroup 6 0x2d92138c5d102da028c068835300020b14023858d0b2e018417d808d0c321b3c31584bd0972108c21f84d30afe03e20b0c4d10ba205b405880a301a20d4c2ff8001058a011c1388061011a1864367862b05f6058429a8e8b1cd22bb20b0c04715c205845b542fb873a2c1a138c04716ca2bfc5748ba500be045c2148722810f2dd45ae853516f9015e1a980130156015c06885f30156004c02b858d01a20d4c2cb87cf002602ac02b80d10af617440b680a301620d4c2ff804706f2023430c86cf0c56161c00980ab00ae03441bc85d102da028c2cc858d058215ec1a985ff010e09c4705823705f50de62cb858d06a6110c2ca851b00c22e9c57f8ba51bba10a437942fb841a0d4c2c685950a36011c29b88e50a16372417981ae84e32dd47188af9169e01846f4408780ae03442bd83530bfe011c1ea827106da2dd402f81c11bba3a6a02bc3530b1a165428d85ff0002174c5908b1116322c342858057032e003c5848d570afa2c6c0fa857105f62a4202bc50b00c20004588820d0132011c15581ae8027099c05580010ba214cc06886c502da05bc05882630026021c0cf8197001e17cc57c8ad715ee2bc425e842f00521ca45818abd119608ec7124013815614cc068857b0ba205b405882630146011c00984bd0846015c5a48af515be2d4c02f811701f218b4363861b0bea023202bc013097a108c25c80ab00ae14cc068857b0ba205b405882630146005c00e85d50ba6173c1bc856b0c02083430e842f07ea13a4293872904a207b46f087d905ea1fba300cb751c622be40308de907ea0f345bb4379802612f421180ab00ae14cc068857b0ba205b405882630146011c2848379041a18246dd805f038219346ed86b50c5e17d457f82b101fd17d62cc858d0582000416283991c6d0de60558e508027015c29980d10ba205b400f801316a2144c1bc40138156015c29980d10af617440b680b104c6028c00f8013041a182430e83790c022bfc2fa8ae88c3b2bf42fa8ae686f316342cb83788c03070402f80470a12376c6dd83d70c9a2c1457586b50562045c47a401381562dd45b98e3115f2004c0308de90c02108c1b4460995c217d457b460196ba004c0e08dda8a67000458c800104c62c3c29982c480af099c1a9805701a217cc055857b0ba205b4058826307aa2dd42fbcb5315fe2ba410685f58562045c10f45f3800216342cb819f032e003c57884bd0972134c21f457b812e02646d58ea287ab0c4c1ea80610ba205b405880a301a2011c04686150c2e186436d86dd0d9e18142f9862b0c92033c2bd858795ea2b7c6f38e688af717440b680b10146034402381c1002a00a45718ad7041a0ac46d640cf8ba205b405880d116ba2b8457b80cf1691015e0008b1904ce0c4c1ea80ab00022c4404c8b0d041a098c58781c10af612f425c805708ca2c7202bc4b9097e12f42118001008e0d5c33f8b910db62c6c3028d5700ae04d4584457b80022c341068263161e07041ea806101320b1402385cf0ba2003c04681d70c2a186428486db0d9e15ac32c86910c9215b42ba827903ee2c6c10e82f707d20e5c4ec450d805239b2067c1171bbd02ae00082c50b9e174412e80ab16262e2c0b6801f019e14d41d3c3af1705033e1d380ab84b200042e785d10156033c6bf84ab875e2c5c00f816c819f02ac12e8001058a011c2cc858d0ba2143406886c502da0b040b780a30162095c25584bd084615bc2bd853516a62e5c57f8ae9085e0ac40148117174603ec31386db0c42033c208836f171d15ee0688b6515ee067c239456f897a2c1c5768b9f033e00a408b842f086e2ebc31386db0c42033c208836f172912ae12b85d102da02c405180d100020b14023800f06da11cc6fb822316a62bfc57481c10bba0ac408b897501ee087431688ab0d8e09ec32589bf0aaa07f2239c5d102da02c405180d100020b14023806107b214d45a48ae115ee045c15880f70c5a1b1c30d808d012e023c5928729158d0db6000800f0ba205b405880a301a2011c5b68bb1086e017c464862d0d8e186c1b6808c8157097400080470b9e02ac25e842308e60e4c1d583af0762007c18683170bca2c545908dd9005a0f741af867f0db619dc19780010a820b12239c0ab097a108c25c835304ba16342cb847301a23572239c3530bfe00040238b21161a2c64268850b0626389c1af8b0b0d0e06f410486b50c9a07e2055c58d04ba16541a9851b0002011c2e7800f09560e4c1d7801f061a17945908b1f1bb20f742ee83590dea1a0c3678619011a023c0558473157d12ae2c6825d0b2a0d4c28d8001058a16642cb85ff0a1a0344160844304ae09c402f85370a6a37745d28aff0bba12aa29bc5d102da028c0688001001e2c1c7458b5b056237a41b6c097011e0db2286c25709a3000470244ab88522912138c58d0b2a0d4c28d8b6b06d609c221bc047160e2bb41ca8b5a87772bfc574805f0052045c56d43a1833e2c1c57f839d8a6a2bda1cac2b11be10db659a872915a90dae5b6850b169109c65b68b4915ee177415889b482c310a473440ab8002025c047809b165e2b443948b1a80df0d5c029c3bf0c09003e0cf81a3160a034458f40018b9e01bc00080990136003c0298ea316ee11cc74a8269000e09941388b4a80a7096c007c0010136026404b806f001e014c0558609159a))) (q (q (ReplayFast.packedGroup 6 0x1be5d885d50ba601ba042c06b010a02ae6b788c70d1902162c685950a3601ac2ea85cf0ba202145c18b4d17022e2c17e850b0a6a278c0ab87cd118e003c0c540858b1a165428d85d50ba60b8c0428b53172e2e9c724850b0bba07d45d284b9097a10c4045c3f509d102162ea85d3010a12e425e8431071a13a2042c2e30b9e1744042853513d6177425640858baa174c5d88487071a01be2728bad0ba20b8c46c89cf098a2cd2036c535095901ae00085950b1a173c2e88aa7155a2ac455c82e30a6a274c6ac8da90a36090c5574055828211940dc40058282089a001c8b100022aa45b28b49009609745b683d900060504002808d00aa2c3c5b28b5f00af2dac009c487074500165b28b6d07b22d2402586190c361b3c36386830d66004c0028b6a80270004554814116ca2db41ec8b0f16be17742438013095e12cc3ad844f06f62da202acd5716ce0254563802980660162009cb6d0b2a16345b1851b06d63912001cb6504ba2db41ec8b49009600045548b0f11622c94001808d013e0e345b3400f827a0162001cb6d07b22d2402586190d9e1a0c00180059b5212f45b1842306260dac1af400396da0f645a48b5f16d6121c0568e468003000c13285cf0ba2003c0f88003000200141308b0e800b00140008b11161a08342e7800f1afe2c5c1c9801301160214001804700ae001c6ec85f11b75003e00182610ba2003c0b68017003a0344002800300020b1402b8007010e01543948089023637840f48297005214d411d8ace805317440b680a30d8a05bc6fe80d1000a004c0428ae1019e2bdc0148117019901560098001058a37b429a8df88027000c02a8265002501560358002802701542e785d103e2015400285cf1afe000c0008047161a2c5c588820d0026001c1ee850b04c2395202ac00304ca000c02a806b80d6096c2bd406b8132000c0008e1080ab000c1308055000a000c00082c5008e013c2e88057000e021c1ee83d91bd6157c2ac85611bee0834418821d1af9015e134800280ab000c130805500be01845b2405580020b140028003001e09841348087000e011c04686150db6181406785351c262d4a007c00304c209a4268400584b6000e00085cf0ba2000c589816d003e0e9c0008003058a00145a6800b84be2d7c29a8267171500160308001000616dc58985d102da02c457281170d8a05bc055857b0dc62dbc6ef86070dba184400281a1032a2e2459485310e522b2c1da806a800b02ac0018b6f000216dc58985d102da02c457281170af6377c30286db0c4e185403080a3008e023407c83d7084612f45c440038156000402385cf000635fc002825f04ce002c042808b032e003c25e84b91ae20eac2f98423061a0ec40688b11162e2c8458484d506ae2c6c33f8d5b00ad002e2e78d7f0002174425585cf0ba2002c0f8805480af15c41f440558002011c5888aef11622c8404c83dd011a186436786831ae20c341ab8423085212f458f400b8002011c0688b1111622c8404c83dd011a185430c86db0d9e18143418d71003e0c3418b8b15005a3a42002c5cf000635fc0558001008e0014042808b001e12f46b885f308460c3418b80d1162a2c4458b8b0d005a08340378054800b02ac2e780031afe0e4c00085d10016001458b8b51013203440b6820d01621872005c0ab0006173c2e881f100260e4c000804716422c445868dd907ba02641068df50be2002c0fc40138b9e35fc000804704c635c400f83170bca2c545888b17161a22c4587802d0132083402a86050db61854322808d1b760f3c2848dcd1635000e00082c50026000c12f84d101a20e84009800304be13442e8816d016202ac2bd80d100020b140438057008e01b43c58aff15d22d94014811700be03d4046865111922e845d28d57060e38d207ac0470e3d01b6009800304be13442e8816d016202ac2bd80d100020b14043804700c201b404683d707b20f345d880f5175901b600082c504be0bec02386150db6181403685350a1a2b82036c6150db61814023850d15d9000e02b8013015600042ea85d30ba204a406886c502da02c4001819f032e003c57c8b0715fa2bfc57884bd0972355c394842f036215f458083c7157a2c0c2b883b511961d12001c0ab0026015c09485d102da02c42bd80d1000617dc0024003802602ac02b812901a216642c682c1025e000c03f83d707b20f340b18bac8007382c11b80610ba205b405880a30d8a05bc2bd80d1008e023430a86190db61b3c30786050c5610dc0b080030bb62bd456f8069022e2b1402882491bfd000e0308047011a186436786490c2a1b6c32c860f046e0004162820d04f2155471b81d703f60e5c00181bd056201b45798249157905860238af915c60e545a5412f8ba205b405880a30d8a05bc06884730ade0db2094c001164213445888b19162e2c3403083d90252067c0078da915dd04a6106809900020b1402385cf0ba2023430a86190db61b3c30286590c9204a457782b1035e07dc2aa81bb06fd04a610680990002173c2e88161003a02bc11a8ad9046e377c13c8113025204bc2b88b09163a136c58d41618002011c0b08e3f00a22c2c012802d038a008c18a8b1482c3011c0898109055238040fb4057802602ac00082c500ae097c26880d10af60e8426885d102da02c406883530bfe011c0b082710776) (ReplayFast.packedGroup 6 0x388a033cb8b169a16542c6819915f636a428d8b8113ae142c0ac81f480ab00045568b6f169a16642c68b89090e0ae41c68054802b06945a68b6f00960004556805d00de14c40678b3d006e082c00a81990d1a2bea00ac4b9097e069429880a1079a000455680a70c2a186436d86cf0d221a0c00a809311ca0fac0d88237076a019a067c4bd084612e425f80a1079a012c02e81bd040a033c0cc8afb1b522e041898b9106ad033e10281bd01420f3402585cf014e075c30a85090db615ac32c856d04c6396c13c406f96de2d342cc858d06e62e2424382b900aa01bc1318b5e80df16642c682b9090e0f5c5a68001155a01742c585d3038201bc1c585cd0aea265c1658a6880df2d34105804b0b9e15b42b5850904ee075a02acb8906e60004556804b00ba2e1403786170c321b7436786330c56015457d80a9055e057407b816f022606ca02ac5d50ba6050408781b900aa137a043c0130006386a033cdcb159500561e685cf0ada15ac2848513097a2e042118db28027017400180010336005400980671aae021c5588b5316ea2e9c5d0804b07a602842b8808d0c2a186436d86cf0d2218ac049811302822bfc11e8e22812720ac0dc4087802a000c3e885990b1a0ae42978e16800b001417a897e80cf000c74b800300cd01fe0438e168027000c0428003002a024c18185d3000217545558b4b164e01fc5be801316f6033c25c84bd08ca13a407f83770b1a165c5b9843f0a1636dc6de80f481ff173c2e881bb037a08d41248b3a81eb012c1d940cf8096066c02e8ac90122023430c86cf0d0612f4211814315f236a46da4093800609ac00ac2630029019e1818066810b3a4c5ba40158006005474b406f81420f4404640158006005403783031aae019a037c3030006397a036c3810791019e0098b7a80cb0c1c5994057800201bc5554015800600541818b4a802b000c042804b002a015c25c84d300ce0194049806c814f0f346f2406d80661754036807c81270704171804b00ba162c2cc858d0ba6174411b82210caa0ae42e686cf055619246d682d912e5019625e8423033601745ae8b6701420192033c4bd084612e425f84a1009617542e785d104a20f1c03382e301262ddc568823b116622bc1cb88ac8127012c0cd805d079a024c56480a1011a050c30c8abd0d9e1cdc6ea4093879a012c0cd805d012a0ed43114067897a108c0cd805d16ba2b1c5b3809300cb0f3404685630c322d8c367873680af012c0cd806500ae0b8c0e0801317560f3402e8b7b0142023430b86dd0c66194c11082371b961f9c0b78aeb014e056a032c5d50ba209441e3806505c6033c0338b77175608ec24388ae819f004c56940678ba20ed445689c30476121c5bd40658b3216342e88ac716d62d9c24383b5138627e417c82b912ed005600180850baa174c00a806509722e3425e40658096066c02e80cd05c6070403386170dba18cc3298221046e372c032816f02be056c0548e7a80cf019c5bb8b2f175602747194067879a0234050809f164d019601985d50b1a165c6e5807d03160f0c057813d070a0dc437640158ba6000c2ea85990b1a0f1c0c68065097212f4274843105820052032c2510baa174c2e884e5019a0b8c03284870f4a270c4e788af00ce06ac56040cd9c962d72042c19b00ba00045538ab315522aac02580a1079a0b8c0e0808d0c2e1b743198653044208dc11d823915362a9401e80850fce2a7403c80a702de056a042c00100df0c1c551406b890e236403740158baa17441e3818d00d60b8c002808505622d545918015158902162e88af11602005455e406b96ce2c945a48ac715ee0ed40b982b10f3101962e88ad316662eac00ac173076a1e8a002c5cf0ba225bc4b3839712c1000e12b85950b1a173c2e8800304ba38140cd819906e62e0c5a68b5f17162bec6d485350a362e040aa850b02b2278a001c8b100060974702800500d60054000837d155900562cc858d0582173c2e882e3002a2d4c57f8ba70096070405482b112ea25bc2ee855d174a07f425e864d08461ad431780fe802b16642c682c1002a00961558084802b0b8c2e785d10dde259c4b78399090e0bec29a839b01522d6c5d881c1097a108c0a180ff0c5a18ac36386cf0bf2195c31a80150442056c0128065046e05bc1f3406b800a09742cc858d00060b042ca85cf0a3601ac5c18b4d17022e2c57d850b0a6a378a035c58d04ba165428d80051c0a166400182c10ba20b8c0358b5315fe2e9c6ee82b112d901ae002825d1c0a000c035858d0b2e1f3a056c2f70f2d02161568af480db0e1c1e1406b85c616642c682c11c6e121c0368bb0800b097470285990b1a000c160800115522d7c5b28b4915ee2db415883d9000a0d4c03584bd0846050c1bb84bd085e12e40008aa90baa174c5b384e9012a2b1c042837107850216019807b03622a82035cb6b1ce217744cd400596da16542c685cf16c6146c1b5852f135d000e2ea85d300060974702806b010a36a40568141000a10cc0dc837709bd02b6001825d1c0a02146d4835300d602b45c18e73171614d41bb8b89165217542e985cf09ca2e142628a52815b36a41a98e0511620b8c05680cd044617741bb8d60819b0b8c6d4835301e6173c2e883d90a6a1bc44e98487044a2ccc36e8617011a027c1bb8e02815b36a41a98e7906ee)) (q (ReplayFast.packedGroup 6 0x5da299cc1102ea2fda0b8c171181205d45f6417782ee31b2298c4a5091505ce6428cab02e62fda150c2a10dcd05de603817717d505c60b8817317cd073e082840102820dbc21f41cd839a073c2d044d38a1e1ae4265420989a612ea0dec209037a0762297c0df0229143628684c1098e32d2286cd2f098a32ca283c5b30bc1139e00f84b31a9603ba272c6e10da113861b0802286ef125c22e840106ed136e323848a80c314d403040698c2601a226ac15f1afd13460248722896713dc2e185a0895f127403b8190895b0ab461944ab87f6111c20a446187f61182248c4a7091b383c243c4cb08e7088c3744461888e383c20a869d0dcd110e06d81168883164c08b443789260502219c0b102d510c619f8146885f16740aa44218b7a362220fc4a5099510762538e0f060a132a20dc287022d10662e2844287d7171415d43e7868a051a045c5eb01150f5e200815a87ab11c40a043bb869605521dac5c5020a0aea1d9c1e3019d0e9e11882ee8747087c36c85c8874317ac2ec439f8d7213221cec4a509190e6e2d685c881cf039c097439989e613c40114395889a17221c5c453082a104c061832903220f2c0d283e1099d0e062c485d886ff11c426f437b8462057a1bcc23101a105ee0d5817a86ef03a40ad4373807e01ea1b6c3ab075e0c5c6b1436b86da06641b5436d86da30840d08c8686db067c0cd81a318490dae0ce819b18a1014e27a8128805b00b415280531c750d7e019807a86bb02dc0b5435b88fe0d6627385d709c10d5e05e828702d50d4e058818102d5019627e8064864316a42ec431f86420c7c2d0432b850a03fa18cc11703dd0c4e22f84011b490bf618782a285f702bc08842ed8af21762175cd7303d90ba618782a483770abc0dd832b035d0afe18d83190b4105160a28e20856f0adc2c982be858b010c6b342c181be1102158c5d11b01004e0ca801280a3011c02842a7809a0d6a152c04d06b101a602d806880c301841cf42a3809a0d5a0fec04d06b9012e02581fc81f3012407c40fb809203ea07ec04901f903de02480f685431b5c36642718dae1a8a135c6df0c75090e36d8e58847b19d433942278cea19aa112c6750c79088e35f86bc84431afc357421f8d7e1a7a106c66f0d2d081635a86c883f71ad432141f98d8e1aca0fbc6c70d4d07d6363866283e31b7433c41d78dba19020ddc04b1b5906be05480490e7d058e2de846082c316a4152415f8b9e14ea0aec5d105d5056e2d3841a82b3173c29e41558b4a141a0a3c5a70841050e2d3841c8283169c20c412f8b4e107a094c5cf0a71045e2d482a2822b16a415340ff8b520a8207ac5d105d903462e882e8804b0e4c01240cf8b5235d2000c001157103360008ab68157000455a40a780022aca051c0011561024e0008aae811b0004555408780022aa2042c001154d01fe0008aa280df000454d406d80022ab2033c13b0c49019627d8022805f082c017405783320abc10f402f841e2f5a012c25b00050056337868e801f00dc02c400b806a003a002c3f10785000e00280031d2e2e0a001c00302a616642c680d10576124400a800b002a2d3400a800516de082c00181530b6e0abc0008aad005e1ca42cc858d01a20aec248802510220e5c405401580060344002802f0e52054c2cc858d0576124402b8015004a0ab4032405786062be2017c0051c3600141818e5e804b175403683c6802b0184362818102de1ca4068800115562a7c6f78a9b153a01240cf802f002a01a430886dd0c2e029c0468ab307ae355c55b4015800208dc11d8e0b1551004e052811501ed001612c82570006004c0a980d10b3216341608491000a00545c140058ba205b405180170e52054c24880d100ce0164089802504ba0e3402b85d5078e00145b28ba715fe2e84567805f033e03dc1e9809511d901960328e3680cf00045588aa90a6a097455c40138006004c5c1825702a603442cc858d0582124400acb5f0a6a09745c5401384ae000c06885990b1a0b04009825d002a16542cc81d100ce016406885950b2e0df41c7838702960c9c0588022802b054c24880d100de01fc1f8801480cf00d4033407f8026054c24880d10baa0e1c1e18015800a0052037c5d11c0e01ba033c5d50ba22652002ce3705f60e5c033800480df175413e824b03221b12033c2b1169214d45ad4065872e001202bc04900962bd2009c15309220004558825d157214d412b8aa88007000c00988ee8007019c001805704b22dbc12f8b5f1706000455685990b1a173c05582bb04ce2e2c29a8065167a093c11c82110fd101965c585d316de0004556858b0b1a173c01b81c300b2080c2908065028e2e142e685711a8a2a52033c01300ae000c12f85990b1a01bc05582bb04ce019a037c01300020c0c555406580020e34556405780ae004c70d4057802602140098057071a0192035c1c303d9019e181807e80cb000c00985d300ae097c03780cd05c6019c03285d500b224d427484b880cb0334035806516f501be133800280cf17542e785d1006a00cc46380391bf60f243d287a9072e1e8a02ac365087d00561828b2c80270964001c013000623ba009c0030002174c02e8013155a2e0c5a68b6f0096021c0d280151716383402a8d570a6215f4050857100ce029c30a86190db61b3c348862b0126044c0a08afb055e) (ReplayFast.packedGroup 6 0xb2c406465b92c223bc36f85410cb51b7e4b38d9b0a821b7a4b3c541059626ea4b0c60311de248449749598b8a367a49dc40709651d763ae82d312791d76143860308860b6c3ae493585960b4c47f492f91d61514540492191de23ce2a7854111e51d162a787449207115c224875291f30b3c43344db8b6a0ffc25484db0bc5121e24385e28fef1fdc29f85450a8223a22f9c5f3061523d625284a714611d4625284a70ea123c616882c3059e1c12477c6030a5623bc3fb853f0a8a23a2477c52b0c0615043fb48ed867e217a205c0210815239e2038d5491cb0b64405485d8592204a05dc0bb02192006221875e8c07149c400885d0c06171c2f648df880e0d8419348dd850e110a301c5290a4e180a3a6c2d70e991ab620385a08d3b12941fe828708a61a7435686e70a6236740a982f10c591a7634e84150186045a267c6ad0d3a133a46cc4a70d5123561a083c291970ff424548c980fa063a298c3fd0a61230e19e815491770b2c16c87f0916f0a4c06848b3859e1c5a458c89701a122be14388ad81d2045a455c8ab1276128c49748ab894e129449048018a4e20020aec89702b9226e44d8d1b098e32b244dc4c3098232a244cccab1a32131468f489785260a54011418b8372062a449c2d310d70b0c167881c90cb0ebc1e44637880218da1cfc4a3073e3522400c8010a86151429f88bc8ff701246a746038ff61514301485f8936037423c814690bb16943e6482b894e113430d448f82a6123a35dc4470d7520a62538da290470c5c1d64801900215242a588ba900328142a888f08ff72a542a588f28fef1fdc2a5854711cd1fde53f854f11e11b6e25286da8feb170c27c85a08fe712a42528a3a8fd30b643fb43a189260e823eec4a9146d1f462ce80d085ff0a3417f80d08cff125c3c546438cfe190a3e7c2d312911f362e88d528f9315742d985de8f570b3c43147a985b21fe2367c2d30d9d1e9616c88068cb7196c4ac47998a9e226a3cbc28d0f17059c17744df892a137a3b7c3f506b51d2625385de8e8b1504461473f8b860af22c2c54511d50a762c2829c8e6f0f2c031817e89bf0fcc26f46f38b820d9421c468b8a821a2a2edc3230bb51a2e2a28898847b00f403d42258d160b4c379417b844a08f40d582ef01a2054c178817b0616018c13682508e531bd454047238a861504501471f859e20e237ec2d90fe51aee25386ba8deb153450346f3859e21ba378c805058e241a377c2690af91bb62e885d88dc706ac0d3875c8dc30e242ff46df85b61dba36ec1ab0df91b6e2538a2e89a706ac26940e789320d3407346d784ae09521cfc50f073d1b5616c87f48d9f0b3c44746cd859e21ea364c3410bfd1b1e2d185e90bb11ade35b84ca8d87101c01146bf8a822a2235ec4cb082a1ade0d280c3095d0e2e24e86d30db21a6c111838a8d6b102401146b3859e222a357c0b702cd16162c284148ca30a3432846a98b66156c2ef46a7859e0b0c40d46a3859e0b0c40f469f894a129c506457987fa15e233ac3fd0af2114c33a469788121682347c0af05791a2e3fd82d9128510662048107083119d62d686748d07028474f467f859e0b4c443467985b21ff233acd870b9119ce35486b68cdf006c0f7466d859e21da321c64312ad07060e0814e8cd70bd44ef448d894e111c17a81ab0919087e10f86d90735073e0e784aa8cc70fbc23e84de8caf150432b465b85a62a5a1a7c34f03ca055232cc2d91005141e2ad85068caf14fc54246558aaa3502329c2cf107d194616589028c9b2414165895a8c9711343a4464986860f2a322c53f0a821f22320ca950a8e2a02286c4450c821304263850d08223032320c6411a56130c658464385b22002320c4111832130c605463f8c7e252429f894a8c7f151c2a0895480af083c02b45fd87b617f2051c463014516de16d85b68b17169c2c541bd805606f21eac49307a917fe24e85fe80270124009463d850e0342233c5e908cd18ee1f184c88c6f117c0a0443b88da10ea31ac01d002e07ba319c1c3040518be2cf82bc8c5b0a1c0ae41c1821e0bec0a8404b8382012a315c04101e1189e313862b0a92151c4ff462b8c4e29fc2a68a048c4f14fc2a18541140114ce2998c848c47124c0ad41318b7216c42da8a9280d304c45da4027804e01a221ac4350979188626383ec8c3f07140f6461d89f2008a30dc5ad0fba177a034c08f00d2014204bc133012e014230cc4fb074a04a230bc49707411856118824e8c272ee40918c048897112c2278451143917f602e804d084a06742fe82fc832312740c84611893204ba267c3fd0825073e34d86b9099d028e2e281ce804b009405140098d0a36fc6bb8dc5001203e2307c59b0b1e10fa304c5a91aa5181624c83d68c0316b42ef45ff80ee0f2a14dc29b0a0517e60618149834a05222fbc3fb082500b6187802c8beb049c5dd45f3847a1baa217c1e3085e03fa2f8c01b0042352c0a143bd877a179618b83a88bc3060c03c45db864a16822e6c13b021516de16b82d1100916560ff82b88b1710042c4c5c50b41161e23b8da48aff13bc115815e8af7171421c4579894a12222b7c07704a100fe01f80808ac714d466a455f88d610822acc47d1b11119e2338420878f12741e3453d88f2056a29dc5c100a914e6249845d07ad14de013805082ef11bc210417182e2))))) (q (q (q (ReplayFast.packedGroup 6 0x12c40fc8684841b0834318496d884e049c07e46838ae21a0a4b5c3d11cc922ce07f8d99112b01040774821907a226442382f510411e264f382f313691e1e4d682f313c11d0617b82f512d51cf617b82f512d91cce3a0871a8e3b30b42608c308e371ccc39e45f58bea2f1c0918c2e8beb04e42fa46f991ae276221ec8d705ea2b8c17b88b2819326541f540c78b8a10f2062c6f9018a1e240648786818b031406388948df31c7437c80cb0e352bc624e83c295df16942d481c303dd1a86350842c95db111c4774aeb832a109c07e4621879e1882574c05f119d2b9e2a6883895cb095c12944d1808603c2008c4d10012004415149cd8efa2732571c2f505ee25a23bec1ad034e1df24e6c70d03561bda05ec0bd02d5261e4c382f3139526464e682f313212b8624b81b10d1510561fd844908292b7e2e385b695b7042c15d4ad9979a14d45e9443188ee10c256bc587067e100c4324ad580f6094a1ddc4f303ba0eea568c0cf083601045684247848e372a4e8c2d313a103ee05280fa929b168c2d486f08ecb151c4ad4757859e25323a8c7510eae1d92569c4f502bd2b46118823303d92b3e132851a959b0c8c1d74acb851203fa1a5c499069605024e1c9c3004506760cc8193033a30c2564c401158f1714082843e958b16c42518d828d4b16d435285e295830fec2da8e0f094e111c3524abf892e059a55ec5390926117402181408acf13d42b34abb893604ba4b1c59112c52ae624c814680a300ac0284213823e04cc09b8bbe832f065c610405184260142311c4710c452ade14182e6956b017c02e8be8913717a4274489991362262559c31d06d12ac61ef83d309910436057810c955f17041b2851a955b04140a74aab81c60452554c4a309952a9e4cd802301a6045a1bfc49307ea17ac1bf4aa587f6112410f841495470a144f14aa181c611e40a14a9f81d23662150c2a10bc512ce2d484b2921312641e54409881210fa334c04513fd122e334848a8d471a8c16782c7121106260c485d8953b06140b343db87b60bf254dc3cf084e0bf226ac31d1afe135427a8368952313bc0af4a7f89ea0dea2fcc5f905e20ada2fcc4910bf21182533c1571b4d14f624d853c94c716742c782bc94c31a6c2fb4a5f846218f23e8c37b04621f4252bcd9903dd198e24a8662900f01dc4034005893200122e6c0af0b99294e2df865a89cf008427348cf8092233a004c049001129162088330946f00dc6ca4a338516045a518c4750c4528be0d584ca89cb13941cd4a1f894a364a50ec1070579270e4ca89c2942f040415e40c18b22164c060475b8eb633d41848caa941b16742c782ba8e670bd43994a05880a05b23f9c29102d91d4e3f9875314ad2716011816502b924fe203832691770a344ac46ad8b8a1ab2098c131117516de2db82d3127d1c7e0f389c48d2f1c7c48a45798f5624e2267c4cf0af112ce14284b28b0309fc08b411b8ad228142be406f811a046c03745678ace057a120c5810bc508fe2e08696847308e46728bf5047e332211cca0d047209045f94a0d97e208ec6634a0785ea0b9a502c25704ba057a08dc261023608ec04346138c2604b408c8bbe816f02dc08449ff862e008a4fccd71000527be19183a893db167c08b49eb82160af2473c5a50b1216944e188e692a72204167895293c704144ac826507d527664f782f313811626142858893af0b6416d871880af048c02b49d585b20b2c40f49c59aaa266c4e24315862a266a418c81f05e620c2404c2f71011274e49689d1859e215236ac2d30da9273e67a8ccb0472339a4e4c2f51391271606b81169387171434b49bb85a61f524d7c0d70045266e144828b00452656147829100451fa60c1818502a11e9616987e88ea7129c519469f8d3e1d4a367c6cf0f4925fe40884a5102525de0b6818e878f01dc1e34975820a0ada4b2c0db0229258e2cf82b892c30bd417b89649167114c4b1475b86060c14650475985ea0b923a0c2f30e811d4e50784a9142d1d463a8875909521d4a3abc75b09461d5a398c73106060c24656473199ee0c1465145b78e6216dc459493f8b6e0b643814935926a0b1c1648716926b1cec16b881c92430b6c16582d90e0923be42282cf123d235e17b82f512e51fc647887f105921c0a363c4970d8d1e963d2895e900f12741e446a38d46201a45dc5af14891bc645686f090d70b1c48246f190d61bc2457c23105fd22b616988ba86db0db46b54801821210fa3e7c14507211cc62db87308ebb164c6c4469d8ba20c82345c47f0115177e2da86a50bbd196e2f484811b1119462df85598bd21562301c54f113d161632886030b0a23bc3ae8a6e8b0b180c47786510b0a2a043e788af0c0623bc328858515022a0c50f8a590d3a1f3a2c2c5850ca2180c32d88010b0a1944301854505b61c841698d9b0d1520062c286510c0624d445686030ca2161449a86030ca21614165898113261a744d6465b851a0a1c49a45858ca223bc30185848ca3194416989208a7b037429e46518a82196c14388ef0ca2255a3fac5c10b42187627b861c800b0cfc002465b92c20b4c32d47998fea008a32dc65b0a8224fc4b082db10011d1619d812e8d4b1a94216465b8e8a196c2a087988e8b0b4c4b0465b915a258432d88d70e8925be22f83d691af1a742a0854f11ad259e16588108dbf) (q (ReplayFast.packedGroup 6 0xe3c1c6803713360c340a580bd036224fc10285650606310a2b2c4c1087a261c4c8844914f908161818c40817b06dc05e84bf03f20b8c62641f989420dac1e88205187e30ec6218c3d03f2311a171cc6318be308c62a8c351806177420882e3139507e62ee81f8840b02841028c5d18ce309c2fe8c5689af352c5504279806e003c05c851d0a2a097c56985110a4614241c7837d071a0e1c35a84bf038609940f7825f0c7a0964035823715de052c18c8aa70b3e16641868327075612542ec84d718c23114634820581420f4c2b88b1d0d261a546df865d040a0a9413c856518960b6446b46b5801e02e41c786ef036e052a02ac055080e1ad2597c4b514cb31946308c45163e31a2377c2650a3a096405c800f071e052c59381b10b3e015425d86ee927f313461d8c4f163e314a377cc510606311205cc1c3006e14740f7806b0a2a1444291800f0a42145c1c7837d070e04f452b831904be167c05c899b15a62a84088893f087212843778a8f07551bbe20d84b30dde151c4f4c9e913560b6440a49e985960b1c43c46ef8dde15044d48877059a2a12377c9b713d229943778a24896712cc16382d90f3d12ce3bb82cb0f050c8e19184b293f3097c12840bf803e02fc4fc4b2d809a1a0a0cec0f3032a06740d08c7296570c2465e4b298892114c4254b27806e051418c43cd879e0f4c1e68d34964b279c6824b23897a0d6a18cc1c306312c86620830318991bde16c86f684e7222c13987ec963f15c45094b1d87a615c41f64ae9833e2ba258cc13d021702bc0854097842a025a582c5e708412bae2778128800f001c001408b81160fd43e74ab98c5613440aa43c187820dca509ca1314f2292c2238a2890b313f4117815e832f279c6414193832606640ca819f18d9064e0cb8193033630aa0cbc197183d1eb60918119176d04b6600812d17791e86118825089172094425887110b2204c41e82f90952122a056c0ad0f421eb24a2c9450952248a3eec7dd14e12ade27d84fd0b812ab620d8d9906012a2e475854711ed1a0e1e9868294e70c0444b82b0925f204c40e845310190ad654582b49197232c501855111d5232e2a7854d117d1ac6479892e89a711e455c41d1845e13f40e840b388da04140a58aad0166278a120c4d31195076617a8a7283af075c0ec422786822762110c6b10442089c37482408ddf0bcc245466584b61bba31cc53f0a86244a0bcc2f502ae05e431c8d4d0cca0902503c5c5140d2ab6082814b155a00d4078448b82ae0ff42458ab694e7055c5824a07887e256e2fa82650c5d14de4ca8536815b1e8405645378b8a07ac064408f811e14da3e4c401086d09061208a068f430bd417987a08f83151c48947879066151c41b467985a619e23abc6b312b51cbe3ab887885a30b442a3872a85a31cbc38a82d110051cbe16782d70e5d1bf616986fc8ec329cc53b87c914f91d7e4d48541136d1b7636e87c1034e1d7a37fc76103561bfa395c72b0ffa0b44387472b85ae0b3c39547418e821e1a564c2f91c1d29b63a98a6c8b830354070802280ab170402a49e7813e279a4abc12115d5188604f86208e9316d43a4474588f2255a044c4990e8901be044806e886312642184463827a1892212c46315910f6e21283da8263171c09846638bd2198a58bc18700f52ad60c08afa80b7016c55a4abd88022af22c4c5a90b1104c62d68130926b248449a4b158082365254ac2030552233a317c5910c5d235624a83ef11a9137e2f584de951f0e341c385fe8dbb06b436e43e78936037423c83e692af03841a3814292ab07fc0e84949951e255454a89570a8e2522588c0dd02a12a562e3864295270d942e084010871252629489488743169c1d04a8f8a56190a326c64d05860b4c4de4a8b95162a3c2ae8a949517155c2ad8a8a856b2a4c54c8555152d098e15a8624825305641318128961f12640a04801887e02bc400475d8eba03fa473c28511cd2c3616787ec9613151c3f247638ec6366419580df00d52c1e22384908af70bd470744e180ca0562063c0c70af6041c2704b059b3a2c0e37286670a1e3682030c3d900c12c0607280d70c392bfe020803d031d2bf627f852c8d8702d43614799850a12cc3cc43998732078c0aa4afb8162059a03dc03b00f527e62d4899b13f2168202ac46d00a919ce265867309110ef60ac83bd04a52be63a98a7c94d7008411a82630c31295600e801703d928ee2f58d5088af039422b4a158b9e1762507c99b02c10fae14280ff07d6078408380229207010401b814c8ec70a144ac445783c21832225c44b0ec6115c22c8a0e8ec7112c3b18a3a8fe70fbc6b147638896115450a4755894629323a7ca5511ea29aa325c64b0ec61d3c22387548e970a343f9464b8c96240c3a5464b88a6192a57bcaf71862048c5e44af78266047c5e045f58b22167c15d400784d2001a109c2130be90f5e23183d695730cfc55c4af584620562579c1e101d6058254ec0231a960cec55d46138b3a163c15c40698c26049c09c80688e6702c454e471b813a3712188c71b05ee1cca030c31100c11836143816083f707ec30649e7879e0654090842713ce003400849e7824206544f0c42700110ba61e782e893b313bc0aa49b5898607e2151c3d31b89002600482a28d0b03cc0a5405181320142258c6310d1207f20fcc42507b6) (ReplayFast.packedGroup 6 0x9440c2819701ee0c24638405b82260f4c154819d00920d7c0f9805b032e090c2b8869107da12fc25d8c73192a18846464219802a0ec401b80a5001e070c28e81ef01b60d7c035825913f1067602e87fa81f3173c1d54055802a0ec41be838d001e0e3c052814501720e1c01b8aef0386015428b851d0a2214540f780db053e0d7c07c8bad1a5a2fec2d083b713de34fa07cc0f9033a279c69883b917f9067669383b917f103e665b83b917dd01561be838d014a003c1c7814501720964319825f04ca099c07c81fc802b0e340528145002a01540ce826504ce07f668e83051981015600780b901e600dc0e1826704be099431985230a3a01540f78ad30c7a12f469182190e81067600a825906fa0294007838f028a02e412f826504ce03e607c819d1a420c1c662419d8552044c0ce81f381621d2c068816c833b02840798193033a07cc1e78b2a83e701244678dc50152238c647895718e9067602f805d18fd03e61598d0a802b0df4052800f071e051405c8037038609dc28b851d0a2207bc00a825f04b203cc0e182650c7a015425e80bf066206740f94061813e327200ac0a5038600dc13b851d03de0a7c00780db01a6144428b837d071a044c1c7814501720e1c577825f0a12154c569816700c2066400a4061992631ec6458c891636109c1ee85a103fa2b34340833319210056024805d015203e46758d2519722e642d08acd1a660f6403080151cfe027412c8cfe81f30f7407c8427175234a467785a1061e2b341528d3d0d020cce4c5806081f312c407c41f380921a0c0f9433180be017463e41f78b7e07da13bc38f014a18cc05c80f306fa281c1328259071a051413b84bd06b10bf602483dd084e0bf438d8cb0856b327c1828cf2832f32040cb8c6a84ef12ec39841f39a0634244f38ca283e31a241ed414382ae136a07dc2cb0fad02961c780a5066209dc0f98633006e070c52b80b901e60e1c29485271b32070c133825f0c66295c54882650bea050c07bc2b50c861b3c36a855d0aae112452140a584ee070c0f9826704be18cc01b805914ae2a4427f81130552099412c80b9070e0e341be80fb1a72341460a8d1519da349c05080a5082200c40cf8ae901ee0f3431481f109862a3419940fb884e03ec1b58d0f19fa33a4696819f0142017c1e7801081f703ec07e819f18250dae18786290c6207c434484c31536306a198c1c303e618cc01b80b901e62bbc1be82e98b8a10fc30785970b3e0ba213bc1c303e6099c12f8633006e016452b8a9109fe044c154825901720e1c1c6837d0a52149c1b582b504ee0cc21b5c26704ca097c6a08d0b1a4230746788d3b079e02840cf80a500be2a5213bc26504be0dac1df83dd033e0f9460b8d0719de029402f827715290f961ee825f0ae233946078cfb00be0294018830f152a03dc1f2832f8c5207c419743bf9a3215c467a436b9a6e15c4680433185b2279218ccd7912d909be137827511ed0136187804c85d31ab44e142e38896192a159cb25194902fe05f816c83e700dc28e81c30a2a148c52b825f15a607cc4f441a383460b2c163885483e707cc16582c70a82221a10cc2ad03e707cc0fcc541137107ce16c85411031068e40782d9131d06262aa8888809b01341ee8dc0827b170c10240b9871a0e3c05c863303e612fc09e81890b26171425d81a30a4e2c9c0fc8c3118c2131c63241a3838602e40f98633031217142df858f0b26164409e826704ca097c12c800f071e0df41c683870a5a2a4425f84bb0432007c19380d102da0eac1b583b1069624fc53281f90566068c02f82e9028a0b8a174c4c118ce2cb462d4219897e086453282b3060624fa159cc410982310a10cc5c10285062609e81f3017218cc1c7837d031212fc50384ba834730d461c8b1f186d06260e18037017218cc132813d040a07bc29381e903ee07cc25f825f04b20e3c1c68aef0bda068c0db82bb0b32062412841a383f2068c44c83071861081614282ba83ef14a415d828503dd04f60f981c30172099412f863304b2003c1c7838d070e00dc346813d056604040828a57004614a42f884bd01a2226425f875b0a1a208416c89c9145907ce0e180b904ce099412f863304b2003c1c7838d070e00dc0e981f3009e081452b85291522149c0fb868d05660404082802301a217c425e835b0eb6284c10c882110961124437421984ea08643278d4d05b22be43b041f7801e02e431980370386081452b852704ce097c54884ff04ca09641c7837d071a044c1c3895b02862c8418c8c3f18862ffc61e8c4700620c3c20883310cee19f41df81f705d2116c16c88430aaa210218cc0a1063219ec3498b1d0606314a18cc3030631130e208803106610c666008c4b189e3124018830f148908161328259001e051409e820504f30c141848c3a840b30a41818c2a83f312840fc84c30e3907e61028c5e8173080405c41a3988230a42638c42817b099415d40b9817200dc28e806b046e070c0f785150a46003c2908509071e0df41c6838704be0964132863d00aa135c05e814501a6036c160816b061a068c5918b2e834712841ad893f034615940fc8205898a30ba05ec03703860e1c007851d03de135c05c805500d6145412f826504b2148c290850906fa09e405e83188347068c6168c6318be316462a83df0bba26d205ec63d046e))) (q (ReplayFast.packedGroup 6 0x130a090c125026a04845de4125978a049461544e98eda1dc42ab877283af075c3034119823204ac08f8c008233302408c8c2a836706cc274469381d60f521f6c137024e30aa13cc0eb07d9015613c830900a91a4661582af192d04b63d6812c8d1b29ac32e42f393ba0bcc4d1468992c2264207cc0f90bb5193e657830919f104a618e812888f7151c2a68a0882b711ec0ad85d71b110c5618a87250a8e1c82214c429151514d632785490a8e280a1eacd4b07a904e668b8ce70a6a3482091c139189e048c5ef4139824e04e45de46838d0604cc08f8bbc8d0730ac0918bc48d030a1c4cd8a6b0cfb167432e899a8cf7234452e46778d7e2a5a32ec3a502b1193e504854d1509192e325854b0a92151c45c464b8c9623a42a88a008c9715342a788bc8853152c2a78a84872f1d4c57c8a6d0946293a18ac54b0a9e1da2022c42903b60784050402f805e0112021c043062909de1cb8886847f173c27a823f04ee008a2f2c5e5025118e62a0848b8a7e21da18bc043062e07ee4cd848a837b07ec0de443580ca057a017c20b041e00ba022c045042e10d2256c4ad0416083c5ec44ad97a2085c66942ab895a0abc1558c4e895b12b466c404d8a160132318c7670a9a1d0a2b1c01f003603ba21bc7e7047100be0178bdb0a6a2f5221acccd0ac63342022cad9179d010e021804502290dfe1bf8434872f20e41cb8862886b28e453d84a90e9d0dfe47a87550e9d045e07f8117008235920a3c493028e10dc1bf843501150e66165839905b22062314c3ef0d910e664908629115a18c41cc82cb05b215143eb46318b8e15044f4462985960b642a1880a8c471534405462181c6134a044c0e301110e660f1862101be034c1cc833d035918860f181610c421674461462183c60584507859d069d17f64e285fd004512c623f851d068223541f787f31566372c1c8442f8962245c22689188777037411685c08673078c21780ff06720d244cd434b87760c3c1a5422d852608b4307cafb05dd0eae1d580028c0321d42a38884835b266c07f41a7834e06b22fec16514e517d62ff89ff078d17c62d48616835b06b43e142fd88ea0bf22eec44d1589025e01580968aff1594463425595ca09522b2c0170d8a17542e88033006a25da2aac5a90f31145e14288b28a1b126456b44e78e3e10a226bc75f0a8e14fc4d344c78dba1504262c6e30df606b43df44c3866a1fca1eac3d5068e0cdc1668d4b0c4513062ab8748897f117c54944b188a61124491448f82a202bc0a7448b859a045a243c3470082051a22dce19082a28d21afc6db06bd115e1658812853f0a1c14f841a88971cf43c4405b81d2016c08b8347066e266a214c0ff022a03944cd40a19336028408b442781fe045c52a8894879f0f3c127419f8b4e067a1ebc5c107ad1046169841087cb097c1f244118c722522205c59d0e590fb66a5814087bf352c1ef43e584b2093a1a6cb2906990f7e2e08a3087b7097c133815e87b3041c39643d184ce15fa1e7c23d04a10f360698d54877f129c51741858ba206120a4c3fb094e0522120c157048105263528461090e030c079814887730b4c493437b827e1d6a1b5c021003607b21afc7dd14a10096012806e86b706ac3bd435994c21b921a6c83b089a20f2199c69f0c010cc600d84e6859b03ac166431989320c3c0ad814106761702187c4990806352c2e0834d028d0c1e27c859b09ee17040ad41a1849e068412840e781ba039a17ec1b11621076625481d8859b036401142b58522285a159c2f5094e121a152c2851b320a7e16080fe84ef101c3fa42439a960292119c28708ae0e9c0b2813c84330a1c15841fd85f2287c2528157160507de22e87c883e717b430441f1892a0c8207ec49d01f904766278bdf023a32aa0d0c03d03dd067e20087f481132aac08b81e103b6167c0448aa681cf039c54e4197822205320c9c07712ed062e05b818a830b16a451d413d80ca0dea07ec077100e063c1c9848e81ef01dc1294081803a102a01fc081007e00f44ec40bf80ca168205cc1810365029619d8b0e814303944d7409d84f6020e03b825480c30bdc583405b81d227b455d4055855e333a024c23305dd00563dd87b709521f12008c6cf0ea60b4c006c8ab128a24c2004c26504be0e340528145001e0034250835b06fa02e4079843b02260e3c1c380370386002429185170a3a144428a81ef01c6036c09e863d04b202fc00a801100920ab468840158092005402a84c515f212cc166848a80ab0ab465340498852068a004c00f06fa02e400681a1071a0294089838f028a0e1c12c863304ce0aa40f9801107a20054214800901fa028404f8631194207c464d4015802a0284030401587a20684024819d191e065c6378c790ae2017c4b54011822607f415a8011061232e2008c3df034210a400480fd0106027431888e3197e1a2417e400d86fa0e34052800f02260e3c0a280b901e60e1c01b81c3002a0ec402a821904b218cc12f826503ee016c00682b5013a0c0c654400d81ee0614008800d0612341a008c3051a2100361ee8427001300440068008830b32fc6588cb907ba0c3c4f040f7832a067c654405b81e6051402d81f30325016e154814500b6028404f8ca1193a326c18c8a9a80b70f4c0a280f3140e0aa42a98113006e067402d80db01ba07a40f7857f0a4e) (q (ReplayFast.packedGroup 6 0x275c114839b0da609ac14280ff0a822a7c11a8d990082076c0fd80c300020e2c09a833b00c61b740bf422985b2114207bc0051546000429080f6827716b42d882d910ad03de00282a51b32038c6cd80c3026203dc3b985c90a821b4c36886d90d363534111813b041a0ccc2a986190ef62842106ce19082a0b64424413b88b60b6442340f7800a366407180d3050a03fc02084ff0ee6150409d820d00ca10d4122822907b603da114c4ff0a8208341308434841b0b64390413b800a36640718773000215dc133826901ef0adc09d837a800b171c2db84ff000a0eb4212846d0193002c0598083810603dc12c840e816706dc059400b820a193448180c9132a09944ac4005800214842e38005075a0ec41a680010ada0aa43d282250daa0ee41fd85c90da61b4436c869b1b0a088c25586cf094e186c26584c9085a2ac4009809f041a0fa2002c0010a42171c23c8001075a134c19f8da507e200142c8859f15660e4400582bb0f4a08941dc82f1089a17243688d4d1c1e1b3a053c5410c85000627f85c70a5a08a4000830f1b320cac0f081db014e1b0c12182dd0706031e25c80c685bb0cac0ed8d99050a0d942e18563022e0fac39f826904c7144456742438656076c0f082850b5208fc27f85410c620b7438f40cd85d2098c1d540b58656076c0f08d990d860a141b285170ac6045c20c83eb0a7612841788638814f12e425f400180020cac1874001845213fc2e3852d0b860c3c1428d9900020b8c24280a701ae08044f540a7850a16a42e181170a2e1cfc05a8511001202ac2d04001861e36640ed82850b8e16a411484ff0a5a170c54f80d913d6145400484b70716126419f82cd04860cc41c48001019a029c1e5837f0ae224a4046438b8a9a0eda187cadf045313fc2e3852d04520d942368105140d08a6370832b09fe171c37086f7071600e629684791b4a0c3c11480388def1b8427c42d58c020b5431f46e189fe171c29686f70dfa0e2c6cc80d303c20a14160861d09fe171c29683630a6e145430c85410a8e0b64442438b8ee6171c3d282250daa16c41fd85c90db2088c370807707151bf627f85c70a5a1bdc23c84d31b4a038c070859b0b3e07bc2a081c503fe190c0af85130a6d1bde1d68d9901a6078414282c10c3a197e1b182010a6f170c28dc2b904d2146a281c54d0d2d103e1308974851f186401141d1851e074219dc49900520cec1d2824907910a7629b8361140d0a6634d865f0d82140c14e8299081e1b2a370c34d0a8e0b4c49589410f2606ac55489368c93127403986488d5b0e94011442f874a0cd427d88de87070e0c37043818b1a0e021a6c34d05aa10ba337c78712ee09244f781588c9b0084337458b93aa0b2c1cc84ff115a162c49086230d5a19342a780890e1119362e3864d05b225fc40484e48d5b22b41cc85cf0c4607c42f5870c8cbb055c298464d85b224ba31cc44509c907f60fe88608c0b151c2a7889c828f0cfc0a341fd83fa20b22cbc4a70f6911c616588e4828f11c40a3458b88362b44143860e8aff2a9441f44f98afe13e420886788b130b6c31c457f89f215fa10ec5cf0802162427d821c8aff10442e3832b13d1159621285b689f30eb41958622876f0b6c16c8706875b153437e423585b61bda10ec5cf0b1614e20cec5470c9905d613086ac825f1e244a585491221031627f8604807313e43b4402989f6197200dc0590afe00a401b801904aa166401a81610baa165c01c812f15ba03142e785d1046a2ce459f801b10ca0eb45a18ac3076e159458581750f5e08743d141498b6a05220c9c49d032506660cc819c8d2f1bf434b47898a9a1f023c3c3a915e91d864288aa510811cb60ab8a58884b10042e28105084a1d14396870b86c226522f2c7610e15104636d85e50a4e10423bdca19077e1eca1dcc5b10b5e0ee23b9c2d9069917964ec84ef0bc9112636a84490f49184e0aa83e50c251da614789548ecf097c13082b889a30e1c1c18151091e13421c6c38d03811b6e19c86da8dbf211c22488568db70cac2e386db044e0e6236dc6db0dbd1d862a6854f0fb51b7e16c86de8db70b6429386da8e53113c414470b8fca1544419470985b21f5a350c709082a1c2a05fc5cf017d18e616c870e82db05b439443bd845e0ef2139c5b10d4109be13782728c0318e4300475f8a3a01aa2c5c2850b1613f4166410b82160aea3aac5a905d5191632287c68ea7114438b8855089e21ba3a7c0d301be008a39ec2d90db51ca657f88c88c470b6431147238e461ca237ac6f50e7a21da3a5c2c713651d0e2a388148e7b15243c347258a962c22390c8750e3f153441a471d840618cc565471b8a9a25f2386c5471a891bbe377870a8df72bcc07f81db03f51bd62a687868dbf27a4311c2cb0c451b6e36d87eb0aa220da22cc2d90dbd11462288459089a1c2a228c84b08a21c32377c4490e111b8e445854b0fd91ad635a88bf0a9223da36dc54b0a921f6a32bc2310c1d190632b86408d9316d42d98a3c8a87280c2a18a808cd719ac54446bf93b606ac3d346b58aa2152c504424381d6090c16646ad8ad2057a346c0650d1a008a352c28501a61a940b043c5866a0f12352c101056a00240a6469581c63662179cae305e5181639186f4814b100405282cd0c09181e57d82b0826b0fc419f8908816f02dc158412580ee) (ReplayFast.packedGroup 6 0x374073c10501ce0994531817481cf04144ba8a0d07b5037604086cf044a081400089d10b6a0b3c417829905021b9433387590436159c44084eb0d960ffc431409d893a01dc06e809d031e18d4502856910b2039a15dc17b0dd50a6e0408001051e180a14cc57b105d0a3e04080010a9e2c32102c001010208143b2427987c61a5a102c0810002151c35941cd810207320f5c0810b6d07662ff83c706520e4c26741cf867e17fc40383e103b102062df85590101041e142810b1b3103261f281c3090e07ba040c08104f203246cc81cf020e0a942a3854d0a8227ec0508a74839f16fc2f38d89027e03f2083c08104f2032419582a51b32030c34a8d9b050a16fc2d18aa301fa04fc58c8d890ba60b1418f839107c2041c2a387d3149a28ac0d58447039d041e2a38107028e15342a089f50142291a0a3c461060a1aea083c5410a9a289405089f081fb0a140f58204819314ac06480fd0a8e250207ec2cf053503260408279090614ac291814701920a640408279090614ac2918107028d0326083828f0192041c275840d09fe16cc2a380fd0166002c041854d122503f627f82bb07f6111c0fb869b0a1e1b2c31f87890bee12ac13f8329018624dc07e85310f26054c0ab83a71219041e16780c9857a0b4416a840d09fe15342a38837020e032442941078b6613ac223810703ed0a662a38950828f0a6416781470a560a3e2a3895c828f0a6429581470a8e0a3a0a3c279053202041678425001a14ac27f85470c7e1e2445784d311da24340618793028e24da14cc52b05320b562a38802853309e42958299084a0b5214cc5230a560a6415ec54710fd0a6613c852b0532020415e82d58a8e210a15ec52b057a0b462a3888c857b16e427584830a5613fc2538547057a20b44578600857b0a0417a82a107f2369437a42998a8e214a083c2990a02041a15dc2cf12550a3e167891c84f316fc295828f0102366419581db03c20a1413c85a309fe042c2af86c30486174c2d0804506360c9427d88070c4d09e604085bf051e0a146cc86fb004211dc19b8d890bae09e2147c4ff0a560b4211fc5b30b6a213a040c2bb0b7e0a3c2418d890ba614ac2d184ff047e1d8c352832b1b320dac3a7808116290aee147852b0d2a08fe11f82cf0c090a3e295828f05ae08fa14dc54710d90a3e27f831484c727ac1328ada848b0a141958d9901ca035c03589ea8217042c132868f13d508fe2a3854f0fd508ae252885683ff0a4450e412982520e9419341fb86b21d220fbc6b90dca10720ecc393073d0736000817989fe10a20a3c1ab02f104ee0e68ad4826b257c4a1892d0af6243a079c95f125a136c49c400181e6000416d82d90a9e1c0207cc2db05b21a82057c73f015e27aa079c0f3000213fc3b180f8820f1b0434d8413082e160c14d40f381f2366c0798001020e04d42a3854f05b21fbc3ef87eb0eea06143ec81d90fc104d609d8d9b00021dcc2e486d90446153c092c2d90fde1f7c3f183bf0ee9041e07c862101e503e600082d30a9e0b643ea40f3800213fc16c85e4819b09a421a40b58052092426140a583b60cec0fd40a1845600a203dc00902a100e616982d90ffd001e24d80dd10be14f41a383370b3610146a5866f0779001619581db1b320ddc22e81f70742029403d83170bf6000a000c0f3007213fc2e38001000a046c4eb846506ca0cac0ed82850b52078411f85c51b321b0c1ea82e9016a041c0508b01024a155407c80cd0d56001a08dc5c5050a14b42f583f500ea199415c40f381e600e419581db03c2001400083d50a9a0edc08b81250141045e2e18285022e1cfc15d85150a32098a029c5cf0646014a079c039000a0cac0ed8d99050a171c00084ff0a5a17ac1fa869300ea03cc08b838b057a16340f840f3850a125c06b838113d501d613382590af900e656f8005800a2a8c002800109fe11a4082800b09f201d414e40058072148400080050072366403280e3018603cc09883a30a82083407b40f381e6150416c876080cb0fd42f58d9901a6037c032811a8073000427f85c708fe14b40028d99054a0d8c01c849507de0cd41c883c3028a13741914039800a13fc2e3852d1b32037c069861d054a0d8c01c862681ef0b6442040f385b21b7a01cc2850b9e0c8c29b851500a500163d28005089200e429087a5000a112401c86d507f616c400085c709fe17242a686d30d2e1b3c03a80f305aa170c07b859500ea170c07b82bb0572040428a828e81ef0bc4460855304562b4a079c59f04fe16744ca86cb06c60cd42768327074a190a03ac07506861fca01cc6d507f600042e384ff0a5a17ac1fa847f0d9e153434b84df0942139430d827305e2154c079857d04b20ada002c00109fe001429085c701ee00e427c40f7892611d4183864d090e0f7c4ca81ff038a03dc17e838710bd03de2e182b9092614dc12d836f06ea144c26a83c3079d001600085c709fe14b40a38502800300040028d99050a03fc0ed80f7026a08a414280ff03b63664020824301ae0e2c1f885f48487171414280ff03b636642b1811703d60faa114c45f08020a1407f8041018d04d6002828501fe03dc000813503b63664020838b07e208a411ac0d70be908a62e382e313ae0e6c369869b090a0a1408b81b50452139417882b704b21d6a114c0c3041a1a7a09ac00501ee)))) (q (q (ReplayFast.packedGroup 6 0x13bc01c86cf0ab604a400880230c3604044e985f911dd028e006801b017a14a4112808b088a032406589d903ca1b3c01c80a30022001405082788197039c04540c98a520d0405f40c5817a0034294808b003611e41a580bf8a921a5a01cc03912a5022e04587568147265405140bd8b6e14a400640b38e160ba2049c4f1012502be25285968147008c08080bd0569024e2e2899507b2008a03dc4f303ba0552006c001001a19e4295872e801b000400686790e561cbc0bb85d7014602ca006c0010cf20034000872e801b16fc000872b0906006c0498065015e01ec15a800d04621e5a006c06b004a111c05f89330f220034120890a817f1b34167877f0196051a03dc3e5036e18d4315807a812716fc000872b090636242eb801b01920ad4000872b003602d404980ae816b1bd4167812e81270cfc18c809303a102be30082cf0c7d02962e281fe813b15cc684408785a61ea2040c6510b6d006e000801b0cf2149c00d80870a96022a00dc01b00021cbc293801b0102152c3ab409388f2134c24c8141063203844b181c50199022e1698658810f0b644dd40858f1e004a040cb0d113d006e000801b0a5201d62958074803714a4000801a80eb19b44a5406b91f224f2032c6531235012e366894e804b2494167884c80371c942a58d96800b132423986a8800302740028aa3013a001400d8001054a13dc142865e8003006c002809d0102000407988f309fe0dac2d485cf0b860a1427a85a11b32038c6b6401b813a001400d8081000203cc012804b01ba03142f58d9b050a12540f883f3010a0e0403a8929057209a470a404b854a02d4032847a804b03cc04e80051b36006c04085a909fe0dac09a80df01c6009429688d306d2012c24a8351097a11fc1fa806a809713fc0428351009502161f9836c80d71f3c3b7404b86d211fc045402589fe187c52a836b0b9e2bf451d83a909c1001604e828509fe00942e18085000a3664580804b008a0d9c100851a8097366458080e50656170c142806b057209a455740258036027404084ff02360212002c09d010a0a1427f80050486109a002c09d003602140408001004a001402540258036021c0428abd080214e404e85c5050a13fc195836b0eaa01ac1d782b900b2234c0124087810a171400d809d050a13fc04384270b5214e406c8401157a02fa043c21d0485021600d8135010a0204000809d050a16a427f810b0b1a012c51d8722810b173c00d809d010216a40008085147605e4573408581020004025c547014d006e04e801b15460274042832b03b607846cc801b0d86171414280810b520004025824301ae02fc057404b813a021419581db1b3208a400dc04b0a42006a025c09d010a0cac6cc80c30036020414280010096366c15280e30126195c2a08086812715042a6808701261ec450589f713e627f40c789c681270e9430c8029049215d41e24087952e289c524814714ed012e04e80850656076c0f08d990186006c14280810002042c2c6804b010e024c05281798a9a05e2052c5a9093a0bb411a4093813a3664061832b050a042c2c781e10002020404382e3090a13fc2a08093098e1d345248a970d7629da049c08100020f6c25b839719c201641078be280970274042832b050a02040008a9f0096024c437888f0f0621542a0817b110d012e025809383c215042a68179014a024a0bcc2d70e8d014e02987ec810b027427f80850ec6020404e80851b36000434a81790836030c2a7811682f3153c3c688e111f62334462848d1169045e47088fb119a051c46240af8a8207aa049c2d70ed9021e437888f108a051c42a408581020004042854f00a502162a787ec80a70b5c393404b939a21bc447823f0ea62154159882e80370274040800100a62a8c00d8179050a16a419585c5008a0c3421182a915fa142449d83670ece003c0438093054e1a1c2f7804b04020212053c88b05ae1dc200dc053013a006c19581db1b3208a4121401b80a602741428081000213fc137827d026a2bf407981d314aa010428b819f00360232029c09d050a020400084ff014e366c54f8d99090a0b8c0618205022e011429680af096e0e5c28a80531a8619dc27485570321045e6cd82450b8614b2053c081013a00046cc80c3014e038c2a38204814f037404e81cd0102000419581e1014e045a102ca9914f228a40a38a4a83d71db40c8c2d7110d04d66cc809c81e70cac04e40af8b8602ba06ec08115f9029e27f847b014a190204ec0810002037404e82050a9e227c1fa85eb0a82029c4a440e78a7e190a06ec09d051e0004040854d0d2e0fbc2a386b30bd6150432180a78ad209ec2be409d8102037414d81eb000202741468281014e0e9c1bc815305e203ca04ec081014e07ac04e80e704090276000808101ba1b3c48782f5026a0a6c112820503d613fc2a6891500ee064404e80a6832324b448f8147160e030c0d28190826b0204367800101ba0a6c0f58795026a0a341108281851a0ed413288ba8443089449680a702f708c41bc817b05e21bac70741358002020411280dd0d9e243c3ca8135123e24e40c7c2f5094a19740ab8220826b0004040822501ba15944878795125a04d4372850f14ce24e206ec0dd0102029a06ec0810d9e0a6c0f5800101ba0a341d3837902a60bc43d584db13c6274206ec20503d6) (q (ReplayFast.packedGroup 6 0x1c3c22384cd107e0f841f1883309a60cfc24c80c30e6d001e43b8867109a129c04e88330c76113c223870f107e001c03f409d90ce213443d80a3107e111c050809d10ee0fc40ec885a814321ec25380a10d3235343a48e0f0af6154c17887d1104d028e476885b0e1e113c0e740a187f6111c25585f701860ca42578807034a216c1c98672813b21ec253807710ea1434260883f0dca1ba41fd84470d36088c35e40938b7616cc4e0408d81860694342408381c627b40ad408183c61b6a03fc48b10e901ee00088ac80eb0004378406b80d601be089806d800224d2035c1a50226000409b812b00b200d408c8c1108d6043a032c0010b150096012835f1481018e66b820f17b900c62a389bc80270fec2d984a7088e1d240fd85df0dca1b9c374869b04e2088c255842b099600c40098355065d014e362899902ae2c4a001c3010005012e2d28d50805f2ab418081c703dd00961af867a803702e4158401182420472006c8091061002e12d863c800b17a40f8400180160014551800500023664017800d0656010402c852704fa0234181830900da01fc3f3806e801b0014000800b00d6366402081df0126239a000c00b000a000400885d31546157c0064011801600145518011000214ac0064011801600145518001000a003400585c50abe3664195804108ce0a142e580110036029415c80ef004a01140ed8407018d009630f81ed039209a40af87f680370cac02081c30d86031a008c5c50b5210046b9822880170044290800a8023002c28e801b000a018c069800b01be18741428011054a00941b18536804b08040054011800a006c03180e301860004008802505b210a200dc001001a0046291800b801600140088d9b153e006c16c82db0ddd006e6cd82851b32035c13185ab01862a7c03d400b800a00446cd800b0a4e00140088d9b050a366406b82630b7e002c0178052802300442938005002200bc025873d0022149c0028011005e006c35a804b80c60014035801103ce077c061801b005e0a1403280750262020406984b10ee6172436986d90d36088c303804a810304c41a080c3005e020446987f281030b8c03dc5c90da61a6c07c407580ca004403180050186006c01780750962149c08b854b040901d6017852700a7014c2a580a680cb0044031800500d6079c0ef801b050a038c1ea84990216149c2f6838080971a3410680f70a8a0492017c1e30655006e2948011800a0a140008011005e012c00d8d990186019401282d90f9628fc52d8075030a195c2a14075951219ac0a189de8037012c008800100c6030c01282d900020014008804b00c6030c01780650bd6006c2d485511406125450a86b080d70cac00240658002019416c8a89147e28840a38a6e80cb2134433887b028e20fa031cd990009012e0028695001500e60d585f2805f00442964025909a21ec2bf887880371f9416c88ea802314ac002800b14a616fc14285a90022366415280fd027e2c646c485d3063e0afc1c883f7000a002c2df8011065603f452982a50b520a146cc813f1b12174c58c82bf096a176c2eb85cd0186000434a80a10792018c125824905fe006c1788265004a2a1c29f8a82804b15ac364835f0bc61b9413586450c0205fc0be802f0e5a1afa00dc01b14e2290451184470eb5006e1af87308023002c34a85bf090636242e98d990656037c1b58d6d0ea9002e000800b001b162443c82d70ed5002e2df8106800b000400d80050016294c00680110c522b8406c40118016001423f801b0002294c006851d004a0414008803902aa079414e403986920d0401c4025800a002c52980250d2e0334002800b14a60004293800c80730dcc28286d715a90096002800b14a602f4002800b14a60004006847f00360d2c05183fb0a4e23541c986cf004a12a404340258d9e022c01c86a90dca143c24480868023163c205400d8cf21cba005c081000b001400681050b8a006c00585a508da102c008807b02aa278c0f280b2802311b4082850506de2b1c1f2862e800b001428e800a800b002c2948025000a1a5c294852701990016178800b0a52003400283e70146004405e822500362a3c0a486ce804b006c005804b00f614a400685270116184c0f2802504b201aa012c00b0036012c002861303ca01ec0128529001a0f9c293808b00220194035c2b70202008c06580be80cb097c2b7809c8097002c29485270192022a012c00b0a520014293808b00360e0c05f400d8b6e14a4005c0050036000400686790e561cbc237852b0016020c05a400d8002003433c85230e5d0036002801b000219e4035872b004a003439780750096236425386e50dd21a6c1118549018a23b403284470d6e12aa062c833059e2442006c873059e251a002c00d0a4e001205ec7a513a5001600d800d000a01ec29483450b6e06dc2684005801a147400240a38daa23ba043c0870af1001605e800d000a171408289e308da102c2cf8291158e10941be8ab902990276112808b0d2e0f8c01c83d104ce190c1fb8654800b003429480c5000a0046112834d15da274a002c00d0a5200e404586cf0ab6028c11284b7002200146a1825d0139036605f808a8197028407340a3801a14a422280cd071e1a5c0518591019503362a4808a8197003400d80bd0a52089404580c50192032c4ec81e507a2) (ReplayFast.packedGroup 6 0x195c0fc4031800200c4000871b05c2000418086f900761e7c4e085a90112261402089a100a628ea020c001031e266201dc0db0886106c145819300021c6a01bc10d0176184201ac00105ae2032019c5c700d900ae1138410804f01e4432401785e2297c3a040098056005c01a800d170e00cc0048067024600dc0134009805600d4006801700662f7c0048cab0266009c06d87050c4a0aaa019c02b006a003400b8009028a118c65582ab00d61c1406d8027802e00240158035001a33640138bdf028a118c01982ab189e1ddc38280d302d632140b981bb048e339a013c017001200ac01a800d19b2009c67a80410eb5009e0158035001a030c00b800904da009c0d2806706a60aac6278c850eee06bc1858d770ce2182c135808f02fd009e0278017001200ac01a800d19b20a5c6558047004e00ec2e389210966053c1ae8172804f2fdc13e8433046e05cc013403b806a00ac0068017052e002466c8cab008e2fdc047860b03ea00ec15582de80770d7401d8b0505f5011e49488d3199608dc0de8096808302640338353189e015c6424033802e00ca01bc0db00da1b1c0dc4035802e002401b802b002e0024020814508c600d402c80db008e33646558c4f040e0654665825712520df41c3825d19ce2fdc6898d0d1a42017c048804c808f0b6400486f9060a148c64c844b06fa097465d850b1989010616b802b002e00244a68041060a0c44069804b00ce036c182804b015605ac02384d9036d011e0238207041e2f2c5e1892904ba01445d94047858e0b5c66f8bd118ee30cc04d804700ba066c0d788e304ba0a8c67140518336017416382d7041e2f945df8be107a602a404a88ce809732641078bc6808333641078bde8077005c25986f902e500ae00b863d04ae00aa01bc4ad006705143ad402b802e18b420d8ab50eb5005e1808017050e098401584430c1e106a017c52915a100b605289e48057005c18080cf0836010402c8625050e006c1098009003212b4382871900da09a4015802d0e2a179c28f8d890e22163c2ae81750e2500b62ad85230e2100ae67182af18cd006612b800a802f01d429580170d4601d413480190042096c291802b0ab61ffc1618816803309a40048019059e1a8c016855b00ea0b1c2918900805b1a9c43540218d4e200a00cc25b005d005e00b807506022534130825b0042016400c824f005a06dc32d85e90a52164c31a867f0dd900be671820b1a1500b603a8529002e098400c825b0042093c0a2802f0306094200cc01704c2096c010805904d201d418080190a52075411c8dcb00fa17840d8803b14e500860198037049a08e400cc051059e029a00bc07506020024130826904b612b400c87f1005a00840258017032e119c0db806900a21614548815f03aa167411c87e905dd01a603882508097096c0258261003201d4127852903dd012e180826104b600242568019005a1fc413481e900a208e403c807d036217f401dc6190b09008603a8021007607a421b80508077174401d81ef049d00ee1288187162e06dc2f4804a805b096c00c826100ea00b429481a0805b01d4004825b095a1fc40e0826104d2123c0a88021086a119c00c830103d2161402888d304710086020803b049a02e200cc019003a00b4089810900d2084c01080ec805b007400c800904b612b413482610d4601d405982c311e202d40e084210bce10d4353802d103102d600e801900ea0c044a680b48167007400c800904b612b413482610d4601d4180894d0e0602cc05ac0b5032e02fc01081b701e2124c3764021804200640c08a72817f008400c85e914e606040db40b58042007400c825b04d209841808467036e10d453985850fd20942059c01d0032070421085e7086a200c4a4802d8aae00ae6858309198900261328259016a097c0168009052e18f40068ccb139e093c3eb82c90eb61c04015896517be1dd46e5814502c20d5c2994009805a096405a825f0012273c1278050801302d400680b3001102e611c80508167097c45b40518faa0b0c3eb40098012148c101402d8166002605a825f0de201b4132863d0226003405f81c30c66096400482670a1233d45ef8d21013201440f08ad3154e0e64443801f111e04e42b08669063a34340168d1280a302d412f86f104ca18f400680bf04b233d43198ce7017208ec5fb803d0ebd00ae0158ce7037e33d44e781d700a102fe37880b504be099431e800d04b2273c12780b981f61fb205ac25904be02d437882650c7a02e431980c5042a084405f40b984be02d437882650c7a02e405f8211018e031603686f11996031437c86db13d1031e12f80b50de2099431e800904ce2f7c37c8ad3073103164b28ccb0b161be205fc25f0de2099431e806d17b233d400486f912ca1b6c2c589e88173097c05a86f104ca18f410b8cf505b21be205ac259016a02e42918009040609940e5852b0a520b1c167875b028a0584482854711fd02e65ec821101662f2a05ac217042a096466480b38a4618ca053c001058e2242049c5af012502962ad855710f9028e00084588143069c37f409d910200043a5407f800227a2003c87710ce213400384c10e92236443a855310e629fc4138ac900022052003c6e904461b9c2718877109a16d4433807f0efe001c1ca887880ff1ba411186e504d6129c3948a2f0356))) (q (q (ReplayFast.packedGroup 6 0x22a030c06105d5012e0308a3a806f018430b402780c21f32012c0610bb10056002885d0065004603980710a5611dc03c866300020cfc189805d006e10c40748587080614a4013843300220054012854706fd005618081b5002a0c4405686890352113c6614015836a0052008c301036a012c1798011002b32b42628547014100460228751002a00440ab806b18d901e6038843100e603a402e847709320c4c25b85e907de06ca039c0710a5614a40008073000a016403bc5470ff901ce002805905861d0a038c06d09a6038c03a402781d61264166801d045a009a02dc0050019011602d82c30089016e000800510210116022805b0a560014039885b0a8e008202dc07100b501ce19c807100e614a446d854b14d101ce038852500b501c6000800512cd016e0028862808b00143fc401d803a059c022400b80e2000440e888f050e0bbc0a9863d05e21744005825104d201cc11e85f1046621bc431827700b501ce000800b103a223c31e82f1050e06142b7886f10c61e0c15d8a1e80e30a1c177860d0e66094a031c00500b101862d185a900e9012625283fd0541011614980488077001401940158112005405787b8807306d41094031806206b40ed8aa6806307842974005858e0b3c00282d90061005e36d81e7010200041cc806f0d02110a009c3a515d500160008013002e00042958013007214a44d48523136201844df80050a9e229c27585b300c6263401d879d0a82011421789b6807700042958013007214a44d48523136201844df80050a9e229c27585b300c62634038803b01fe0b0421784d6807701842958013000200144cf89bf00ba260c143803a80e30004295801300c226fc02e8005133e260c6c7803b92e2063c01d400580c200e432d858d0009018e000805d13060fec4df899f028e111c06181f70b021b2a01cc5290026000429589a90a9a25ea00bc52b00f9004e03080010a92004c2a389790a960ce445040138a5201c400080610a9215b4031805d0a46151c4d2898104ea156c039865b133a152c00984d7114a26242178017008a141c01c879a80e7156c02e89810b1a16f44c48013000a2672038c0010a52151c4d640638002151c16b873480c30b3c000807b120e14ac48285470a5223fa02ec08301c6110201dc2d9007614ac163800100ba264c2a3899680bb0b1c00082cf11fa0b6401d8525132e152c19c88a280b70e743238a1e809f096c3d0404380f6013c000805f0b5a171c1cc85cf0b1601b42a785a911ba259422180a30602167c2c9828b00ba111403c8453087a012c02d80610dca178c25086f308721c741b08043008a28dc03187e280c3171c03680010b16110c13f89650732173c333854d05ca0b9c03b821b02a61824047867c80bb171c030807100e6151c02e40738b8e01b4000858b08860e6431183f1085e19244cd4061809e028c02f83fb00b6087c209405b8b8e01b4000858b08860a2414583990b9e0ca4196807700e60fc40f9404f8002162c02d80010b16171c0368d8d00be044c11280bd0a7a11341cd86d904461b446c286d30a1e20ac25385ad0b8e0fe402782730856021c1ee8da70bba018420f4073893a2bc41e580730d59000e046800300d90236046800308be000420085bd0abe175c4b7836f1001023600186370bae157c0364003800618dc2eb816308022a8403a4003866e10043a283130006024404680230206124c04b408d89fa0232048c96f00060cdc55b83d700060cdc189808d845e0252001cd8d06260244046834508021d1400185a7027613e42de872281230cdc1eb808d1b1a0f0412a408d811a0cdc20087451b1a02440ae88b10d5e07141ef809789720dbc21d409180060cdc200874508be169c04b8d730046170408180910299025e6c68097020603540b480c0812f16f419b84010e8a008c0ed8074811b023420087451b1a0c4c1308ad4811b023404b85390971025e19b800107760c02046c36f0876040c19b84010e8a36340008301011a008a001c313000217442e785d50c6e208c001409587520562048c371070a1022047c5d715fd02360b381c68113108c00a84a70111001e003887a8113128c3de407d85ae0b1c39c4061813e0662019c07d0e1e018429580330e2d01f6294806c80c3151c02cc02100b2200a010c001103601f4000881b00ba222c029886d09062234010885300c2210c02d8d8b03fa1e02030c2f700c211840468ac080a7000440d80530596222a03ec2c90e29014e446800110360bdc0298861105a119c42984db02a6016410c880280f300046a3403b859e00ea03bc00108e101c600081a280df0004259405f8002275202bc00111250156182805480a7218402b878102ae000440d888d08ce014c429405980021a9a02bc0590e2a0b2402b4059892e06c402c805d11150166233805880bb00046a240598902294c1c6889a80af000440d40218a5214ac43b80210a9a20da010c467055214ac01082c90e2a21b429488770a9e1fac02b87810c0210bc14f81fc80af157c2eb8d910886036c03b828b12ed014e17c84da80a3022c14b803b1115013e13982ad09c901364f2802d0311012e0008969058e2092023c1b100d90106278815480770b1c018c001120e00c44d58001067222a42a58527137900c6000890700de1cec2a788a9007600c44b982870836) (ReplayFast.packedGroup 5 0xbc4012862d083602c455f869c804b000402d80118016004432d858d0bd20c8400580050a5614a424a86f4804700b402688828023002c000802308ce009408783010836003c23e801100370a1c00d40258002002c0118467007600940878026804b04340124027801e04b2012c47d0012048c0a283ec8047002c2f4847d0eb9007e00f822b1095007e25184a910e1005e00b843e803b04fc05b401794360ac2009c41b08c6189403381c08023084c01d400b804e0044005400d885e00c2005c01300160014028852700fe1534020400b8026018c005800500a5002e00e807f0a8200342e7801f00960004005806f0a42020404980450086020400b82830049005e00e807f09d6001402f8049002d007e00e807f0a9e001401f401d8026149c0284013802615b402340138a8e01fc29f800d0a92015c015808703c613bc1a780130359002e0058001009e007c0448069046201fc0368615079e00f400e8029112e008c1d380b108360672036c25b00d9013e036804f00d101b600f80690462034414a816701e901a6044806c808f001403e4037850e1e2a001c0470a4e00dc008800300e5011e001801100f600de00185290a5600443254027800a0104002854d0a9201fc03a8527004100960028024803f011c0b2802704c2007c006825b04d201a2013c5d1004e00dc044807106f201b2038c027011201c2023c027008e009c24b818d004e022403c8071850e01c203cc089004e0bbc12480ff00e301c401540278112009c005807880d301a409e4027804e020c2f6401f803e02261d980748107009c2f3800a80cb0014032404d8a120132021c005008500ae002802a8017020c03a80050015021e0028040810708c40068527003f150403f400d800a007a005c00d0015014600680508103003404e407d801a1b8a03dc00d0d6901e6006853480e70034465406f801a1be2036c00d0c81019600682de80bf00344374053801a223a021c00d105d01060068838807f00343f6402b801a2012012c00d1039007e0068886802f00344224013867a0102006c5c700ea010c2e3807f000a003429380530a960194002800101f5003600083990086171c03f802b002e173c036800d079a038c00985270bda127c012400d8002171c036804300fe0e6401581e703be019400b806f08360c04002800d007e007c553403f83be079c346803f02d606dc0b8401780ca00041cc80430b8e01fc015806d000a05bc1f380a300be01ec27380db11ba005c00f8aeb072601140b68675092e115a032c0430b8e01fc04080748087019402185c70a8e00140368ae100b101c603f829700da06c424b85470d16)) (q (ReplayFast.packedGroup 4 0x11ac14385bd08c60df400b40078026002c003830108360a1c067801109760014241801d0066006c007802b15ed004e00383010836033c0028013003e00cc00d800f0425007e0058005000e14ac02c80110602106c004805d0a8e14a4426883f088e219a003c00702220bec51940078016001c291871c800f001c0028011004a12ec0164007800e002c002802f006601740128011052e069401882af003e11140a580c301b614ac2918021007621a4438855b00aa097466e401f803e002a01dc03b007a11841ad403d83561de201dc1ab0f0900c6002880f1026207c032880d0cc2021423040078022001401280070062002c003801f800a00bc01984830555001e0058007000a00bc019805d004a004400f8691002206da00fc80f1026111c406400780160014017803300222594221859f0b32164c00f84451b12240c29485e7004201842a38006803f00440028025003e00c60188812803f00440128005055e011425b801f19b500be00280250022044c00a802f023e049c1648031901e124440f402f82260094017806b185605140078114805f0094008800502461a0c104802d98a200ae00f8044805300bc00540258002016c005852905e218f45688025000a0bdc43d854111110096178863d15a2001440c85411029004600585e90022) (ReplayFast.packedGroup 3 0x5800105860014001852b00b214a403b40018016001400080070a521d0a003c00b000a14ac02c40038002002c0038529000a000c019846f160a01643928601001a1bd2001c00b001e0c040038003000a009400881130026005422a80090efa06d42358caa8013002c003846b001600440898015000e000c0098455001e0c040128009084204542eb818b004d003e005800700060014008841b08d600240078d910066005422a8013859200d2007c00b000e11ac143841b000a00440078013006602dc01c40138016148c2958011000a009400c80130c7a06dc014856b0046193a009c41b01a6098401b400f8016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25578 : (runProg 6 (evenMask 217) (s25578,get4 s25578 0) p25578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h79 h84 h87 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s25578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5084 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z961 87),Z5740,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u121 Z2112 121),Z7044,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3333⟩,⟨⟨(R Z298 u69 69),(R Z5185 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1242 57),Z5858,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2287,Z7346,Z2287,Z2287⟩,Z3644⟩,⟨⟨Z522,Z5322,Z522,Z522⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6216,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u54 Z2579 54),Z7714,(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z4751 u84 84)⟩,⟨⟨Z679,Z5467,Z679,Z679⟩,⟨(R u100 Z1857 100),Z6576,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2941 57),(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5105 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1044 u23 23),Z5777,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2188,Z7179,Z2188,Z2188⟩,Z3412⟩,⟨⟨(R u7 Z344 7),Z5211,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5968,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2401,Z7440,Z2401,Z2401⟩,Z3716⟩,⟨⟨Z553,(R Z5382 u109 109),Z553,Z553⟩,⟨(R u65 Z1701 65),Z6292,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z7793,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z4778⟩,⟨⟨(R u7 Z723 7),Z5492,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,Z6656,Z1895,Z1895⟩,(R u121 Z2964 121),(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5153 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R Z5806 u127 127),Z1088,Z1088⟩,⟨Z2240,Z7243,Z2240,Z2240⟩,Z3489⟩,⟨⟨Z436,Z5271,Z436,Z436⟩,⟨Z1393,Z6044,Z1393,Z1393⟩,⟨Z2459,Z7482,Z2459,Z2459⟩,Z3776⟩,⟨⟨Z577,Z5400,Z577,Z577⟩,⟨(R u100 Z1750 100),Z6376,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7845,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4825 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5508 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1968,Z6761,Z1968,Z1968⟩,(R u121 Z3058 121),Z5038⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5169 u84 84) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5829 u109 109),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2271,Z7284,Z2271,Z2271⟩,Z3581⟩,⟨⟨Z481,Z5296,Z481,Z481⟩,⟨Z1447,Z6124,Z1447,Z1447⟩,⟨Z2502,Z7627,Z2502,Z2502⟩,Z3880⟩,⟨⟨Z624,Z5420,Z624,Z624⟩,⟨(R u100 Z1793 100),Z6464,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2839,Z4886⟩,⟨⟨Z907,(R Z5576 u127 127),Z907,Z907⟩,⟨Z2030,Z6874,Z2030,Z2030⟩,(R (R Z3233 u61 61) u64 64),(R (R Z5065 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5088 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z973,Z5750,Z973,Z973⟩,⟨(R u121 Z2125 121),Z7073,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353⟩,⟨⟨(R u7 Z311 7),(R (R Z5189 u84 84) u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1270 121),(R Z5862 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7372,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3651⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5326 u127 127),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6236,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2613,Z7727,Z2613,Z2613⟩,(R Z4758 u84 84)⟩,⟨⟨Z693,Z5475,Z693,Z693⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6592,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u121 Z2949 121),Z4927⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5110 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1050 87),Z5786,(R u87 Z1050 87),(R u87 Z1050 87)⟩,⟨Z2207,Z7191,Z2207,Z2207⟩,Z3424⟩,⟨⟨(R u1 Z398 1),Z5220,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5984,Z1341,Z1341⟩,⟨Z2413,Z7456,Z2413,Z2413⟩,Z3733⟩,⟨⟨Z557,Z5386,Z557,Z557⟩,⟨Z1712,Z6316,Z1712,Z1712⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7808,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R Z4783 u127 127)⟩,⟨⟨Z771,Z5496,Z771,Z771⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6676,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u126 (R u121 Z2998 121) 126),Z4975⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5157 u84 84) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5812,Z1108,Z1108⟩,⟨Z2245,Z7257,Z2245,Z2245⟩,Z3501⟩,⟨⟨Z456,Z5279,Z456,Z456⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6060,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7518,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3824⟩,⟨⟨(R Z593 u92 92),Z5404,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1754 100),Z6404,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u62 (R u54 Z2786 54) 62),Z4859⟩,⟨⟨(R u65 Z847 65),Z5549,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u118 118),Z6790,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z5044⟩⟩,⟨⟨⟨Z268,(R Z5173 u84 84),Z268,Z268⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5835 u109 109),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2275,Z7291,Z2275,Z2275⟩,Z3595⟩,⟨⟨Z485,Z5300,Z485,Z485⟩,⟨(R Z1495 u94 94),Z6148,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2506,Z7666,Z2506,Z2506⟩,Z3885⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5424,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6480,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R u87 Z2855 87),Z4891⟩,⟨⟨(R Z911 u84 84),Z5581,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z2053 u36 36),Z6920,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3302 126),(R Z5069 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5094 u84 84) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z981 28),Z5757,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2151,Z7141,Z2151,Z2151⟩,Z3373⟩,⟨⟨(R u7 Z336 7),Z5193,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5867 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2321 u61 61),Z7383,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3689⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5367,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u1 Z1666 1),Z6252,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2643 116),Z7777,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z4763 u84 84)⟩,⟨⟨(R Z704 u94 94),(R Z5480 u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1866 100),Z6612,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u121 Z2956 121),Z4946⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5114 u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R Z5793 u109 109),Z1058,Z1058⟩,⟨Z2222,Z7199,Z2222,Z2222⟩,Z3430⟩,⟨⟨(R u65 Z418 65),Z5229,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z6008,Z1358,Z1358⟩,⟨Z2426,Z7463,Z2426,Z2426⟩,Z3741⟩,⟨⟨(R u28 Z562 28),(R Z5390 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1736 u36 36),Z6336,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u54 Z2723 54),Z7814,(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z4797⟩,⟨⟨Z797,Z5500,Z797,Z797⟩,⟨Z1924,Z6708,Z1924,Z1924⟩,(R u57 Z3021 57),Z5010⟩⟩,⟨⟨⟨Z162,(R Z5161 u84 84),Z162,Z162⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5817 u109 109),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2252,Z7262,Z2252,Z2252⟩,Z3517⟩,⟨⟨Z465,(R Z5285 u109 109),Z465,Z465⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6084,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2485,Z7582,Z2485,Z2485⟩,Z3858⟩,⟨⟨(R Z598 u92 92),Z5409,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1763,Z6424,Z1763,Z1763⟩,(R u62 (R u54 Z2792 54) 62),(R Z4868 u109 109)⟩,⟨⟨Z859,(R Z5561 u109 109),Z859,Z859⟩,⟨(R u7 Z1986 7),Z6814,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5053 u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5177 u84 84) u127 127),Z290,Z290⟩,⟨Z1195,(R Z5842 u127 127),Z1195,Z1195⟩,⟨(R u100 Z2279 100),Z7303,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3615⟩,⟨⟨Z491,Z5307,Z491,Z491⟩,⟨Z1553,Z6176,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z7684,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4405⟩,⟨⟨Z653,Z5428,Z653,Z653⟩,⟨(R u100 Z1848 100),Z6504,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2888,Z4901⟩,⟨⟨(R Z916 u84 84),Z5714,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z2068 100),Z6955,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3318,(R Z5073 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5098 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z993 u52 52),Z5770,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2183,Z7164,Z2183,Z2183⟩,Z3385⟩,⟨⟨(R u7 Z340 7),Z5202,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1291 28),(R Z5872 u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2391 126),Z7419,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3707⟩,⟨⟨(R u28 Z549 28),Z5375,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1694 65),Z6272,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2649 116),Z7787,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4767 u84 84) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z5486 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1885,Z6636,Z1885,Z1885⟩,(R u121 Z2960 121),Z4955⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5146 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z5799,Z1077,Z1077⟩,⟨Z2236,Z7237,Z2236,Z2236⟩,Z3451⟩,⟨⟨(R u65 Z427 65),Z5262,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1389 u92 92),Z6028,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z7469,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3759⟩,⟨⟨(R u28 Z566 28),(R Z5395 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1741 100),Z6356,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2766 u118 118),Z7826,(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z4810⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z5504,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z1937,Z6744,Z1937,Z1937⟩,(R u57 Z3032 57),(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u84 84),(R (R Z5165 u84 84) u109 109),(R (R (R Z188 u67 67) u72 72) u84 84),(R (R (R Z188 u67 67) u72 72) u84 84)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5824 u109 109),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2261,Z7273,Z2261,Z2261⟩,Z3545⟩,⟨⟨Z476,(R Z5289 u109 109),Z476,Z476⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6108,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2495,Z7601,Z2495,Z2495⟩,Z3863⟩,⟨⟨Z615,(R Z5414 u127 127),Z615,Z615⟩,⟨(R Z1788 u36 36),Z6440,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2828,(R Z4876 u109 109)⟩,⟨⟨Z885,(R (R Z5565 u109 109) u127 127),Z885,Z885⟩,⟨(R u7 Z1993 7),Z6835,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R (R Z3210 u94 94) u118 118) 126),(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5181 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1205 u23 23),Z5850,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u100 Z2283 100),Z7336,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3633⟩,⟨⟨Z515,(R Z5311 u127 127),Z515,Z515⟩,⟨Z1566,Z6192,Z1566,Z1566⟩,⟨(R u121 Z2548 121),Z7704,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4734⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5458,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6520,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R u116 Z2921 116),(R Z4911 u84 84)⟩,⟨⟨(R Z940 u23 23),(R (R Z5731 u109 109) u127 127),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2083,Z7021,Z2083,Z2083⟩,Z3323,(R (R Z5080 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5085 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5741,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2117 121),Z7048,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨(R u7 Z302 7),(R (R Z5186 u84 84) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1248 57),(R Z5859 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2288 100),Z7349,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3645⟩,⟨⟨Z523,Z5323,Z523,Z523⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6220,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7715,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4752 u84 84)⟩,⟨⟨Z680,Z5470,Z680,Z680⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6580,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u57 Z2945 57),(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5107 u84 84) u109 109),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1046 u23 23),(R Z5778 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2189,Z7183,Z2189,Z2189⟩,Z3413⟩,⟨⟨Z387,(R Z5214 u109 109),Z387,Z387⟩,⟨(R (R Z1337 u92 92) u94 94),Z5972,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2402,Z7441,Z2402,Z2402⟩,Z3719⟩,⟨⟨(R u28 Z554 28),Z5383,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1703 65),Z6300,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7795,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z4780⟩,⟨⟨(R u7 Z725 7),(R Z5493 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,Z6660,Z1897,Z1897⟩,(R u126 (R u121 Z2992 121) 126),Z4968⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5154 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1089 54),Z5808,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2241,Z7244,Z2241,Z2241⟩,Z3495⟩,⟨⟨Z440,Z5273,Z440,Z440⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6048,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2461,Z7483,Z2461,Z2461⟩,Z3786⟩,⟨⟨Z579,Z5401,Z579,Z579⟩,⟨(R u100 Z1751 100),Z6380,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7850,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4855⟩,⟨⟨(R u65 Z840 65),(R Z5534 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1971 u118 118),Z6775,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u121 Z3059 121),Z5039⟩⟩,⟨⟨⟨Z247,(R (R Z5170 u84 84) u109 109),Z247,Z247⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R Z5831 u109 109) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2272,Z7286,Z2272,Z2272⟩,Z3585⟩,⟨⟨Z482,(R Z5297 u127 127),Z482,Z482⟩,⟨Z1461,Z6128,Z1461,Z1461⟩,⟨Z2503,Z7629,Z2503,Z2503⟩,Z3881⟩,⟨⟨Z625,Z5421,Z625,Z625⟩,⟨(R u100 Z1794 100),Z6468,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2849 u23 23),Z4887⟩,⟨⟨Z908,Z5577,Z908,Z908⟩,⟨Z2044,Z6878,Z2044,Z2044⟩,(R (R Z3234 u61 61) u64 64),(R Z5066 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5091 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z975 28),(R Z5752 u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2131 u109 109),Z7077,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3355⟩,⟨⟨(R u7 Z315 7),(R Z5190 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),Z5864,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7378,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z5334,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6240,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2632,Z7729,Z2632,Z2632⟩,(R Z4759 u84 84)⟩,⟨⟨(R Z701 u94 94),Z5477,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1862 100),Z6600,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u121 Z2950 121),Z4931⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5111 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1053 87),(R Z5787 u127 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2210,Z7193,Z2210,Z2210⟩,Z3425⟩,⟨⟨(R u1 Z404 1),(R Z5221 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1346 28),Z5988,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2415,Z7457,Z2415,Z2415⟩,Z3735⟩,⟨⟨(R u28 Z558 28),Z5387,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1720,Z6324,Z1720,Z1720⟩,⟨(R u116 (R u100 Z2709 100) 116),Z7809,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z4793⟩,⟨⟨(R u32 Z774 32),Z5497,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),Z6680,(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,Z3018,Z4976⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5158 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z5814,Z1114,Z1114⟩,⟨Z2246,Z7258,Z2246,Z2246⟩,Z3503⟩,⟨⟨Z459,Z5281,Z459,Z459⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6068,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7535,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R Z595 u92 92),Z5405,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1755,Z6408,Z1755,Z1755⟩,(R u62 (R u54 Z2787 54) 62),Z4861⟩,⟨⟨(R u65 Z851 65),(R Z5550 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1976 u118 118),Z6802,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u116 Z3114 116),Z5045⟩⟩,⟨⟨⟨Z269,(R Z5174 u84 84),Z269,Z269⟩,⟨(R u87 Z1177 87),(R (R Z5836 u109 109) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u100 Z2276 100),Z7296,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3596⟩,⟨⟨Z486,Z5301,Z486,Z486⟩,⟨(R Z1496 u94 94),Z6160,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2509 57),Z7668,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3886⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5425,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1845 100),Z6484,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2872 u103 103) u127 127),Z4892⟩,⟨⟨(R Z912 u84 84),(R Z5583 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2054,Z6923,Z2054,Z2054⟩,(R u126 Z3304 126),(R Z5070 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5095 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,Z5758,Z982,Z982⟩,⟨(R (R Z2157 u46 46) u58 58),Z7144,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u7 Z337 7),Z5194,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5868 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2386 126),Z7388,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3691⟩,⟨⟨Z546,Z5370,Z546,Z546⟩,⟨(R u1 Z1672 1),Z6260,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2645 116),Z7778,(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4764 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z5482 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,Z6620,Z1871,Z1871⟩,(R u121 Z2957 121),Z4949⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5142 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R Z5794 u109 109),Z1067,Z1067⟩,⟨Z2224,Z7223,Z2224,Z2224⟩,Z3443⟩,⟨⟨(R u65 Z421 65),Z5231,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z6012,Z1381,Z1381⟩,⟨Z2427,Z7464,Z2427,Z2427⟩,Z3754⟩,⟨⟨(R u28 Z563 28),(R Z5391 u109 109),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1738 u36 36),Z6340,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u54 Z2729 54),Z7818,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4799⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z5501,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z1925,Z6727,Z1925,Z1925⟩,(R u57 Z3029 57),Z5017⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5162 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5819 u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2254,Z7264,Z2254,Z2254⟩,Z3519⟩,⟨⟨Z469,(R Z5286 u109 109),Z469,Z469⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6092,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2487,Z7584,Z2487,Z2487⟩,Z3859⟩,⟨⟨Z599,Z5410,Z599,Z599⟩,⟨Z1765,Z6428,Z1765,Z1765⟩,Z2825,Z4869⟩,⟨⟨Z864,(R Z5562 u109 109),Z864,Z864⟩,⟨(R u7 Z1987 7),Z6817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3195 126),(R Z5055 u127 127)⟩⟩,⟨⟨⟨Z291,(R Z5178 u84 84),Z291,Z291⟩,⟨(R u32 Z1197 32),Z5845,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2280,Z7304,Z2280,Z2280⟩,Z3619⟩,⟨⟨Z493,Z5308,Z493,Z493⟩,⟨(R u32 Z1554 32),Z6180,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 Z2542 121),Z7700,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4603⟩,⟨⟨Z654,Z5429,Z654,Z654⟩,⟨(R u100 Z1849 100),Z6508,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u54 Z2894 54),(R Z4903 u127 127)⟩,⟨⟨Z917,Z5715,Z917,Z917⟩,⟨Z2070,Z6978,Z2070,Z2070⟩,Z3319,(R Z5077 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5099 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5771,Z1023,Z1023⟩,⟨Z2185,Z7166,Z2185,Z2185⟩,Z3386⟩,⟨⟨(R u7 Z341 7),Z5204,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1302 28),Z5956,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2393 126),Z7436,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3708⟩,⟨⟨Z550,Z5376,Z550,Z550⟩,⟨(R u65 Z1695 65),Z6276,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z7788,Z2665,Z2665⟩,Z4768⟩,⟨⟨(R u7 Z719 7),(R (R Z5487 u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1888,Z6640,Z1888,Z1888⟩,(R u121 Z2961 121),Z4960⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5148 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5800,Z1079,Z1079⟩,⟨Z2237,Z7239,Z2237,Z2237⟩,Z3452⟩,⟨⟨(R u65 Z428 65),Z5264,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1390 u92 92),Z6032,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z7470,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3760⟩,⟨⟨Z573,(R (R Z5396 u109 109) u127 127),Z573,Z573⟩,⟨Z1743,Z6360,Z1743,Z1743⟩,⟨(R Z2767 u118 118),Z7829,(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z4811⟩,⟨⟨Z811,(R Z5505 u127 127),Z811,Z811⟩,⟨Z1954,Z6749,Z1954,Z1954⟩,(R u57 Z3033 57),(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5166 u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5826 u109 109),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2268 u36 36),Z7274,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3546⟩,⟨⟨Z478,(R Z5290 u109 109),Z478,Z478⟩,⟨(R u32 (R u28 Z1413 28) 32),Z6112,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2498,Z7602,Z2498,Z2498⟩,Z3866⟩,⟨⟨Z620,Z5415,Z620,Z620⟩,⟨(R Z1789 u36 36),Z6448,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2830,(R (R Z4882 u109 109) u127 127)⟩,⟨⟨Z895,Z5566,Z895,Z895⟩,⟨(R u7 Z1995 7),Z6838,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3228,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5182 u84 84) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 Z1212 87),(R Z5851 u127 127),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2284,Z7338,Z2284,Z2284⟩,Z3635⟩,⟨⟨Z517,(R Z5312 u127 127),Z517,Z517⟩,⟨Z1569,Z6200,Z1569,Z1569⟩,⟨(R u121 Z2550 121),Z7708,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4745⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5461,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1853 100),Z6524,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u116 Z2923 116),(R Z4912 u84 84)⟩,⟨⟨(R Z942 u23 23),Z5735,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u57 Z2086 57),Z7030,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324,(R Z5081 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5086 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,Z5747,Z971,Z971⟩,⟨(R u121 Z2119 121),Z7049,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨(R u7 Z304 7),(R Z5187 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1265 121),Z5860,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2291,Z7366,Z2291,Z2291⟩,Z3647⟩,⟨⟨Z529,Z5324,Z529,Z529⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6224,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u116 Z2602 116),Z7717,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4753 u84 84)⟩,⟨⟨Z683,Z5471,Z683,Z683⟩,⟨(R u100 Z1859 100),Z6584,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z2947 57),(R (R Z4920 u84 84) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5108 u84 84),Z35,Z35⟩,⟨(R Z1047 u23 23),Z5783,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2194,Z7185,Z2194,Z2194⟩,Z3415⟩,⟨⟨(R u1 Z389 1),Z5216,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),Z5976,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2404,Z7443,Z2404,Z2404⟩,Z3722⟩,⟨⟨Z555,Z5384,Z555,Z555⟩,⟨(R u65 Z1704 65),Z6304,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2703 116),Z7798,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4781⟩,⟨⟨Z758,Z5494,Z758,Z758⟩,⟨Z1903,Z6664,Z1903,Z1903⟩,(R u126 (R u121 Z2996 121) 126),(R Z4971 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5155 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5810 u127 127),Z1103,Z1103⟩,⟨Z2242,Z7245,Z2242,Z2242⟩,Z3498⟩,⟨⟨Z452,Z5275,Z452,Z452⟩,⟨(R u28 Z1398 28),Z6052,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2463,Z7485,Z2463,Z2463⟩,Z3787⟩,⟨⟨Z583,(R Z5402 u127 127),Z583,Z583⟩,⟨(R u100 Z1752 100),Z6392,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u62 (R u54 Z2781 54) 62),Z4856⟩,⟨⟨(R u65 Z843 65),Z5538,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1973 u118 118),Z6784,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3060 121),(R Z5041 u127 127)⟩⟩,⟨⟨⟨Z259,(R (R (R Z5171 u84 84) u109 109) u127 127),Z259,Z259⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5832 u109 109),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u100 Z2273 100),Z7287,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3589⟩,⟨⟨Z483,Z5298,Z483,Z483⟩,⟨(R (R Z1469 u30 30) u61 61),Z6136,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2504,Z7639,Z2504,Z2504⟩,Z3882⟩,⟨⟨Z631,Z5422,Z631,Z631⟩,⟨(R u100 Z1799 100),Z6472,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2850 u23 23),(R Z4888 u127 127)⟩,⟨⟨Z909,Z5578,Z909,Z909⟩,⟨Z2046,Z6880,Z2046,Z2046⟩,(R (R Z3235 u61 61) u64 64),(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5092 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z976,(R Z5753 u109 109),Z976,Z976⟩,⟨Z2136,Z7079,Z2136,Z2136⟩,Z3357⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5191 u84 84) u127 127),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1274 121),(R Z5865 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7380,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3666⟩,⟨⟨(R Z543 u67 67),Z5337,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1659,Z6244,Z1659,Z1659⟩,⟨(R Z2634 u52 52),Z7772,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4761 u84 84)⟩,⟨⟨(R Z702 u94 94),Z5478,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6604,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u121 Z2954 121),Z4935⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5112 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R Z5788 u127 127),Z1054,Z1054⟩,⟨Z2212,Z7197,Z2212,Z2212⟩,Z3427⟩,⟨⟨(R u1 Z405 1),Z5224,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1347 28),Z5996,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2417,Z7458,Z2417,Z2417⟩,Z3737⟩,⟨⟨(R u28 Z560 28),Z5388,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1729,Z6328,Z1729,Z1729⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7811,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z4795⟩,⟨⟨(R u32 Z777 32),(R Z5498 u127 127),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1922 u69 69) u109 109),Z6688,(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u57 Z3019 57),(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5159 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5815 u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2248,Z7260,Z2248,Z2248⟩,Z3505⟩,⟨⟨Z461,Z5283,Z461,Z461⟩,⟨(R u28 Z1403 28),Z6076,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7567,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3837⟩,⟨⟨(R Z596 u92 92),Z5406,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1756,Z6416,Z1756,Z1756⟩,(R u62 (R u54 Z2789 54) 62),Z4864⟩,⟨⟨(R u65 Z854 65),(R Z5558 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),Z6806,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3120 u92 92),Z5047⟩⟩,⟨⟨⟨Z270,(R Z5175 u84 84),Z270,Z270⟩,⟨Z1182,(R (R Z5837 u109 109) u127 127),Z1182,Z1182⟩,⟨(R u100 Z2277 100),Z7298,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3610⟩,⟨⟨Z487,(R Z5302 u127 127),Z487,Z487⟩,⟨(R Z1497 u94 94),Z6168,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2512 57),Z7672,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4221 u109 109)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5426,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1846 100),Z6492,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2878,Z4899⟩,⟨⟨(R Z913 u84 84),(R Z5585 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2055 u36 36),Z6937,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z3315 u96 96) u127 127),(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5096 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z984 28),Z5759,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7157,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R u7 Z338 7),Z5198,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z5869,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2388 126),Z7392,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3694⟩,⟨⟨Z547,Z5371,Z547,Z547⟩,⟨(R u65 Z1689 65),Z6264,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2646 116),Z7781,(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4765 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5484 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1873,Z6628,Z1873,Z1873⟩,(R u121 Z2958 121),Z4950⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5144 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u69 69),(R (R Z5795 u109 109) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2226,Z7233,Z2226,Z2226⟩,Z3445⟩,⟨⟨(R u65 Z422 65),Z5233,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z6016,Z1384,Z1384⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z7465,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3756⟩,⟨⟨Z564,(R Z5393 u109 109),Z564,Z564⟩,⟨(R u100 Z1739 100),Z6348,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2735,Z7822,Z2735,Z2735⟩,Z4807⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R Z5502 u127 127),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1928,Z6731,Z1928,Z1928⟩,(R u57 Z3030 57),(R Z5021 u109 109)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5163 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5820 u109 109),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2255,Z7267,Z2255,Z2255⟩,Z3521⟩,⟨⟨Z470,(R Z5287 u109 109),Z470,Z470⟩,⟨(R u28 Z1409 28),Z6100,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2489,Z7587,Z2489,Z2489⟩,Z3860⟩,⟨⟨Z606,Z5412,Z606,Z606⟩,⟨Z1779,Z6432,Z1779,Z1779⟩,Z2826,Z4874⟩,⟨⟨Z868,(R Z5563 u109 109),Z868,Z868⟩,⟨(R u7 Z1990 7),Z6818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3198 126),(R Z5057 u84 84)⟩⟩,⟨⟨⟨Z292,(R Z5179 u84 84),Z292,Z292⟩,⟨(R u32 Z1200 32),Z5847,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2281,Z7306,Z2281,Z2281⟩,Z3620⟩,⟨⟨Z503,(R Z5309 u127 127),Z503,Z503⟩,⟨(R u32 Z1557 32),Z6184,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 Z2544 121),Z7701,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4707 u127 127)⟩,⟨⟨Z657,(R Z5430 u127 127),Z657,Z657⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6512,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u116 Z2910 116),(R Z4904 u84 84)⟩,⟨⟨Z926,Z5722,Z926,Z926⟩,⟨(R u100 Z2073 100),Z6988,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z3320,(R Z5078 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5100 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z5772,Z1032,Z1032⟩,⟨Z2186,Z7169,Z2186,Z2186⟩,Z3388⟩,⟨⟨(R u7 Z342 7),Z5205,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5960,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z7437,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3710⟩,⟨⟨Z551,Z5379,Z551,Z551⟩,⟨(R u65 Z1698 65),Z6280,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7790,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z4774⟩,⟨⟨(R u7 Z720 7),Z5488,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z6644,Z1893,Z1893⟩,(R u121 Z2962 121),Z4963⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5150 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1080 54),Z5802,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2238,Z7240,Z2238,Z2238⟩,Z3458⟩,⟨⟨(R u65 Z430 65),Z5265,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),Z6036,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z7473,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3762⟩,⟨⟨Z574,Z5397,Z574,Z574⟩,⟨Z1744,Z6368,Z1744,Z1744⟩,⟨(R Z2770 u118 118),Z7833,(R Z2770 u118 118),(R Z2770 u118 118)⟩,(R Z4812 u127 127)⟩,⟨⟨(R u1 Z814 1),Z5506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z6755,Z1957,Z1957⟩,(R u121 Z3047 121),(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5167 u84 84) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R Z5827 u109 109) u127 127),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2269,Z7277,Z2269,Z2269⟩,Z3550⟩,⟨⟨Z479,(R (R Z5291 u109 109) u127 127),Z479,Z479⟩,⟨(R u28 Z1414 28),Z6116,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2500,Z7604,Z2500,Z2500⟩,Z3868⟩,⟨⟨Z621,(R Z5416 u127 127),Z621,Z621⟩,⟨(R Z1790 u36 36),Z6452,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2836,Z4883⟩,⟨⟨Z897,(R Z5571 u127 127),Z897,Z897⟩,⟨(R u7 Z1996 7),Z6848,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3231,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5183 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R Z5852 u127 127),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u100 Z2285 100),Z7340,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3637⟩,⟨⟨Z518,(R Z5319 u109 109),Z518,Z518⟩,⟨(R Z1579 u23 23),Z6208,(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u121 Z2551 121),Z7711,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4747⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5462,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6532,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R Z2928 u118 118),(R Z4914 u84 84)⟩,⟨⟨(R Z943 u23 23),Z5736,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u57 Z2089 57),Z7033,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R Z5082 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5087 u84 84) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z972 28),Z5748,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2123 121),Z7059,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352⟩,⟨⟨(R u7 Z308 7),(R Z5188 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1268 121),(R Z5861 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,Z7367,Z2310,Z2310⟩,Z3649⟩,⟨⟨Z535,Z5325,Z535,Z535⟩,⟨(R u32 Z1614 32),Z6232,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2611 u118 118),Z7723,(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R Z4757 u84 84)⟩,⟨⟨Z689,(R Z5472 u127 127),Z689,Z689⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6588,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4921⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5109 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u23 23),Z5784,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2198,Z7187,Z2198,Z2198⟩,Z3422⟩,⟨⟨(R u1 Z392 1),Z5219,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5980,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2407,Z7454,Z2407,Z2407⟩,Z3729⟩,⟨⟨(R u28 Z556 28),Z5385,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1706,Z6308,Z1706,Z1706⟩,⟨(R u116 (R u100 Z2704 100) 116),Z7802,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z4782⟩,⟨⟨(R u32 Z770 32),Z5495,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1918 u103 103) u109 109),Z6672,(R (R Z1918 u103 103) u109 109),(R (R Z1918 u103 103) u109 109)⟩,(R u126 (R u121 Z2997 121) 126),Z4973⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5156 u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,Z5811,Z1105,Z1105⟩,⟨Z2243,Z7247,Z2243,Z2243⟩,Z3500⟩,⟨⟨Z453,(R Z5277 u109 109),Z453,Z453⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6056,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2472,Z7508,Z2472,Z2472⟩,Z3823⟩,⟨⟨Z590,Z5403,Z590,Z590⟩,⟨(R u100 Z1753 100),Z6400,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u62 (R u54 Z2783 54) 62),Z4857⟩,⟨⟨(R u65 Z845 65),Z5540,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1974 u118 118),Z6789,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3071,Z5043⟩⟩,⟨⟨⟨Z267,(R Z5172 u84 84),Z267,Z267⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5834 u109 109) u127 127),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2274,Z7289,Z2274,Z2274⟩,Z3591⟩,⟨⟨Z484,Z5299,Z484,Z484⟩,⟨(R (R Z1470 u30 30) u61 61),Z6144,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2505,Z7656,Z2505,Z2505⟩,Z3883⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5423 u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨Z1805,Z6476,Z1805,Z1805⟩,Z2852,Z4890⟩,⟨⟨Z910,(R Z5580 u127 127),Z910,Z910⟩,⟨(R Z2052 u36 36),Z6892,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3301 126),(R Z5068 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5093 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z978 28),Z5754,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2145,Z7124,Z2145,Z2145⟩,Z3372⟩,⟨⟨(R u7 Z335 7),(R (R Z5192 u84 84) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z5866,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7382,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3670⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z5338,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u1 Z1663 1),Z6248,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u52 52),Z7775,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4762 u84 84)⟩,⟨⟨(R Z703 u94 94),Z5479,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6608,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u121 Z2955 121),(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5113 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,(R Z5790 u109 109),Z1056,Z1056⟩,⟨Z2220,Z7198,Z2220,Z2220⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R Z5227 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1349 28),Z6004,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2425,Z7460,Z2425,Z2425⟩,Z3739⟩,⟨⟨Z561,(R Z5389 u127 127),Z561,Z561⟩,⟨(R Z1735 u36 36),Z6332,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u54 Z2722 54),Z7812,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4796⟩,⟨⟨Z780,Z5499,Z780,Z780⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),Z6700,(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R u57 Z3020 57),Z5008⟩⟩,⟨⟨⟨Z141,(R Z5160 u84 84),Z141,Z141⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5816 u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2249,Z7261,Z2249,Z2249⟩,Z3508⟩,⟨⟨Z462,(R Z5284 u127 127),Z462,Z462⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6080,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7579,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3854⟩,⟨⟨(R Z597 u92 92),(R Z5407 u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1757,Z6420,Z1757,Z1757⟩,(R u62 (R u54 Z2790 54) 62),Z4866⟩,⟨⟨(R u65 Z856 65),(R Z5559 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),Z6812,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z3155 121) 126),(R Z5050 u127 127)⟩⟩,⟨⟨⟨Z271,(R Z5176 u84 84),Z271,Z271⟩,⟨(R u32 Z1193 32),Z5841,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2278,Z7300,Z2278,Z2278⟩,Z3613⟩,⟨⟨Z488,Z5304,Z488,Z488⟩,⟨(R Z1498 u94 94),Z6172,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2538 121),Z7678,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4313⟩,⟨⟨Z652,Z5427,Z652,Z652⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6500,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u54 Z2882 54),(R Z4900 u127 127)⟩,⟨⟨(R Z914 u84 84),(R Z5586 u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z2067 100),Z6945,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3317,(R (R Z5072 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5097 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z987 28),(R Z5761 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7163,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u7 Z339 7),(R Z5200 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,(R Z5871 u127 127),Z1288,Z1288⟩,⟨(R u126 Z2390 126),Z7414,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3696⟩,⟨⟨Z548,Z5373,Z548,Z548⟩,⟨(R u65 Z1692 65),Z6268,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2648 116),Z7783,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4766 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5485 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,Z6632,Z1879,Z1879⟩,(R u121 Z2959 121),Z4952⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5145 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5796,Z1076,Z1076⟩,⟨Z2233,Z7234,Z2233,Z2233⟩,Z3446⟩,⟨⟨(R u65 Z424 65),(R Z5234 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1388 u92 92),Z6020,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7467,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3758⟩,⟨⟨(R u28 Z565 28),(R Z5394 u109 109),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1740 100),Z6352,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2738,Z7823,Z2738,Z2738⟩,Z4809⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5503,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1931,Z6739,Z1931,Z1931⟩,(R u57 Z3031 57),Z5022⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5164 u84 84) u127 127),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5821 u109 109),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2258,Z7271,Z2258,Z2258⟩,Z3522⟩,⟨⟨Z472,(R Z5288 u109 109),Z472,Z472⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6104,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2490,Z7597,Z2490,Z2490⟩,Z3861⟩,⟨⟨Z609,Z5413,Z609,Z609⟩,⟨(R Z1787 u36 36),Z6436,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2827,(R Z4875 u127 127)⟩,⟨⟨Z879,(R Z5564 u109 109),Z879,Z879⟩,⟨(R u7 Z1992 7),Z6833,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3202 126),(R Z5058 u84 84)⟩⟩,⟨⟨⟨Z293,(R Z5180 u84 84),Z293,Z293⟩,⟨(R u32 Z1202 32),Z5848,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u100 Z2282 100),Z7328,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3632⟩,⟨⟨Z514,Z5310,Z514,Z514⟩,⟨(R u32 Z1560 32),Z6188,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 Z2547 121),Z7702,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4733 u84 84)⟩,⟨⟨Z663,(R Z5456 u109 109),Z663,Z663⟩,⟨(R u100 Z1851 100),Z6516,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u116 Z2911 116),(R Z4906 u84 84)⟩,⟨⟨(R Z938 u23 23),(R Z5730 u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7005,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3322,(R Z5079 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5101 u84 84) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,Z5775,Z1041,Z1041⟩,⟨Z2187,Z7173,Z2187,Z2187⟩,Z3390⟩,⟨⟨(R u7 Z343 7),Z5206,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1322,Z5964,Z1322,Z1322⟩,⟨(R Z2396 u109 109),Z7439,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3713⟩,⟨⟨(R u28 Z552 28),Z5380,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1700 65),Z6284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2697 116),Z7791,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4776 u109 109)⟩,⟨⟨(R u7 Z722 7),Z5491,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z6652,Z1894,Z1894⟩,(R u121 Z2963 121),Z4964⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5151 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z5805,Z1082,Z1082⟩,⟨Z2239,Z7241,Z2239,Z2239⟩,Z3469⟩,⟨⟨(R u65 Z431 65),Z5266,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1392 u92 92),Z6040,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2454,Z7479,Z2454,Z2454⟩,Z3763⟩,⟨⟨Z576,Z5399,Z576,Z576⟩,⟨(R u100 Z1749 100),Z6372,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z7836,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,(R Z4818 u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5507 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,Z6760,Z1963,Z1963⟩,(R u121 Z3048 121),Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5168 u84 84) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5828 u109 109),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u100 Z2270 100),Z7283,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3564⟩,⟨⟨Z480,Z5292,Z480,Z480⟩,⟨(R u28 Z1418 28),Z6120,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2501,Z7623,Z2501,Z2501⟩,Z3875⟩,⟨⟨Z623,(R Z5417 u127 127),Z623,Z623⟩,⟨Z1791,Z6460,Z1791,Z1791⟩,Z2837,Z4885⟩,⟨⟨Z899,Z5575,Z899,Z899⟩,⟨(R u7 Z1997 7),Z6852,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3232 u61 61) u64 64),(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5184 u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1235,Z5857,Z1235,Z1235⟩,⟨(R u100 Z2286 100),Z7342,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3642⟩,⟨⟨Z519,Z5321,Z519,Z519⟩,⟨(R u87 Z1590 87),Z6212,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2560,Z7713,Z2560,Z2560⟩,Z4748⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5463 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6572,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R u57 Z2940 57),(R Z4915 u84 84)⟩,⟨⟨Z958,Z5739,Z958,Z958⟩,⟨(R u57 Z2095 57),Z7042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3328,(R Z5083 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25578 ok25578)
