import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35670 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490135) (lf 91269800181786) (lf 90117)) (node (lf 15503581351) (lf 1117021358502264856) (lf 15503581351) (lf 15503581351)) (node (lf 13490495625) (lf 116561118134336) (lf 13490495625) (lf 13490495625)) (node (lf 9076870068535266394278) (lf 1103503965503078436) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217805837) (lf 774704907143184412) (lf 7453340380972290916390) (lf 42334217805837)) (node (lf 3288719403) (lf 8633895976193365557292) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 126457528238156) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 1103503968053215306) (lf 2007251) (lf 2007251))) (node (node (lf 954848892909928580) (lf 1053958870366240852) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 116560312827956) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023639) (lf 1053965466563592288) (lf 2023639) (lf 2023639)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 1116991671687872536) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 8265123229802647207990) (lf 14161633475) (lf 14161633475)) (node (lf 122610177982670) (lf 1130500273425743892) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309867) (lf 90169885884436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3539301) (lf 8560172040397571784730) (lf 1335435)) (node (lf 1044931881714614408) (lf 810733703289798684) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 129206509478091) (lf 128655746220096) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016073) (lf 1103512761730449446) (lf 16712016073) (lf 16712016073))) (node (node (lf 385035) (lf 1116978478823964700) (lf 8560289142783976652842) (lf 385035)) (node (lf 16040452267) (lf 918828890439909420) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 123159530176596) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007221) (lf 5903624711100845686792) (lf 2007221) (lf 2007221))) (node (node (lf 13745439023113) (lf 14630871130) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276715) (lf 12080627764) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354475983060) (lf 16644030584) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244301) (lf 87970325725196) (lf 3244301) (lf 3244301))) (node (node (lf 87046200935750735069642768) (lf 963875879145439256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747322053) (lf 12214845494) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1130500273559961622) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 7453340371076686266388) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630814725) (lf 3359091) (lf 127554087092256) (lf 4630814725)) (node (lf 129204361715875) (lf 900805695837372444) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388872717) (lf 117661166649416) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 1103496269726875696) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288604689) (lf 837769590141796359) (lf 127556503011396) (lf 3288604689)) (node (lf 105564995961004) (lf 1035922480751755308) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 1008923972731666518) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 7453205256490795139080) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073885339) (lf 1032203) (lf 120409073885339) (lf 120409073885339)) (node (lf 96114251527134608856825886) (lf 7822284278442500816950) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305051) (lf 1130517864806744072) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 122055186694156) (lf 3293463) (lf 3293463))) (node (node (lf 11476983971) (lf 13690830872) (lf 11476983971) (lf 11476983971)) (node (lf 15503794371) (lf 7822338323837052616762) (lf 15503794371) (lf 15503794371)) (node (lf 1876069) (lf 16845586458) (lf 1876069) (lf 1876069)) (node (lf 3457347) (lf 7453205264187376533526) (lf 3457347) (lf 3457347)))) (node (node (node (lf 79791760533807327459983364) (lf 85763786211339) (lf 7453340379872779288612) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 119857237147676) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 1117002667207360584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407411994799) (lf 16443572328) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 918844284475113544) (lf 8560289157077627813956) (lf 7748434236364146507923)) (node (lf 1482805) (lf 864790092957876276) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 8486529214475047567450) (lf 14295916741) (lf 14295916741)) (node (lf 8523735135) (lf 7674728314962298044424) (lf 8523735135) (lf 8523735135))) (node (node (lf 88521223397525) (lf 1116978477548142616) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362477601) (lf 8265060179407863906358) (lf 4362477601) (lf 4362477601)) (node (lf 69825498701855) (lf 16845471756) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211553) (lf 7674521155976508391444) (lf 3211553) (lf 3211553))) (node (node (lf 15369347237) (lf 1008926169741606936) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 123157785346106) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003056068993060733092) (lf 1103492970118201376) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178833) (lf 130851950936086) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286727) (lf 3473755) (lf 8781415875692177211418) (lf 286727)) (node (lf 11879637157) (lf 6641602571436743295004) (lf 11879637157) (lf 11879637157)) (node (lf 128107132035209) (lf 963875881829974080) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755017) (lf 1130534359360454692) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 95118293049477) (lf 900805696709787676) (lf 104465013653546) (lf 95118293049477)) (node (lf 3154468903) (lf 8043618180232095678508) (lf 3154468903) (lf 3154468903)) (node (lf 1827023) (lf 136353133035596) (lf 1827023) (lf 1827023)) (node (lf 2023635) (lf 1130534361910591562) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519248516) (lf 981902372551442443) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 855784546461073558) (lf 8265123228703135580212) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101255893) (lf 126459138850916) (lf 15101255893) (lf 15101255893)) (node (lf 3416479) (lf 7231799293808627335180) (lf 3416479) (lf 3416479))) (node (node (lf 4228112411) (lf 954863182198259736) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 8634085132875273601078) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338081) (lf 1103492969312894996) (lf 6510338081) (lf 6510338081)) (node (lf 3506477) (lf 7453232284685629177876) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597603) (lf 3309929) (lf 8560226083593100328986) (lf 1597603)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 1116998269160849472) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098570) (lf 16845717546) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81605370723245044590002182) (lf 963864887586111532) (lf 127555160834096) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 117659287601196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912791199944) (lf 128657088397396) (lf 114912791199944) (lf 114912791199944)) (node (lf 8121147447) (lf 7674512142180183867400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261025489527668744) (lf 15033171979) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1126004372998078618) (lf 7822257256844736544822) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1794139) (lf 1130488177992351752) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 7453223273088327909388) (lf 3162383) (lf 3162383))) (node (node (lf 12886220956) (lf 105561572507672) (lf 12886220956) (lf 12886220956)) (node (lf 125908377247941) (lf 7896071256936496496698) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913024067) (lf 1103489670912180246) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 7674755343157132083220) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 7674755349754201849888) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 112160655638556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 9150566955237920948296) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726061) (lf 1103509463866605616) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 122059750096976) (lf 1543675923)) (node (lf 3959873587) (lf 136350985551916) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1035945570495938646) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161192) (lf 7453250292487068925960) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981886983818403978) (lf 837755296490422296) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 106115691405487) (lf 8486367065097252634678) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101305045) (lf 1130484879725854732) (lf 15101305045) (lf 15101305045)) (node (lf 3522841) (lf 7453367388276404027404) (lf 3522841) (lf 3522841))) (node (node (lf 1351717) (lf 1026937269984591896) (lf 1351717) (lf 1351717)) (node (lf 15503843523) (lf 9150503897146556252218) (lf 15503843523) (lf 15503843523)) (node (lf 1603338648727339044) (lf 1130514567479771162) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3408201) (lf 91269531746326) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13490004101) (lf 98965375057944) (lf 8781559996377811468324) (lf 13490004101)) (node (lf 130303739125925) (lf 125354795368476) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 954875279644983372) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344681134) (lf 1130511271360757822) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 46732801155093) (lf 13422911560) (lf 8560289163674697580624) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 9150485879449511854132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295802005) (lf 126458467762266) (lf 14295802005) (lf 14295802005)) (node (lf 1040505) (lf 8191264170624869285896) (lf 1040505) (lf 1040505))) (node (node (lf 121506572230805) (lf 954857684640038936) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624206496) (lf 9150503894947532996662) (lf 106115624206496) (lf 106115624206496)) (node (lf 69825364418639) (lf 1103496267310956556) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 84672327663636) (lf 3178789) (lf 3178789))) (node (node (lf 125906229502117) (lf 119855223881752) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646789) (lf 128655343566906) (lf 1646789) (lf 1646789)) (node (lf 61029942616103) (lf 1103509462792863776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293521) (lf 7674728322658879438870) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3342687) (lf 111061009776666) (lf 548883)) (node (lf 15637815463) (lf 6715425576528734748700) (lf 15637815463) (lf 15637815463)) (node (lf 58829979639883) (lf 8412724209487914467392) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608659657) (lf 16845684774) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 774704907278172292) (lf 963856087935844363) (lf 127554758180906) (lf 774704907278172292)) (node (lf 7449468967) (lf 7822320301741961707564) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 8634040113371674230868) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056371) (lf 1130531064717836382) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 1053959969877868630) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974220062870) (lf 123157382692916) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711950551) (lf 1117018060370149476) (lf 16711950551) (lf 16711950551)) (node (lf 3178761) (lf 6051225687487578062860) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 1116992771199516696) (lf 6375858207) (lf 6375858207)) (node (lf 97926090784102505085681668) (lf 1026920779055136822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321377) (lf 1130525562193559572) (lf 15101321377) (lf 15101321377)) (node (lf 3244337) (lf 7231916391796985692180) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 7453232291282698944544) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 102265050841116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634004080183119200394) (lf 9150503904843137646664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245291) (lf 1103503965905731626) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 13825851530) (lf 11543863340) (lf 111063425695806) (lf 13825851530)) (node (lf 1369121227842879504) (lf 119858310889516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1728595) (lf 1117009264277127252) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7453160220494521352200) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673615379) (lf 15435874315) (lf 32437673615379) (lf 32437673615379)) (node (lf 35738356244535) (lf 8412553067204515938358) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224209946) (lf 1130496974085505032) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3293455) (lf 7453250294686092181516) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 1008916274136809496) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 8633941019886220738618) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 1103509462121775126) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 6272586621870053474326) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 7453250307880231714852) (lf 11074183301)) (node (lf 1417261) (lf 8634031075386093895708) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 8486529204579442917448) (lf 121509793849485) (lf 121509793849485)) (node (lf 1067481769849749676) (lf 16443277380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403094675) (lf 918836587893719098) (lf 130856782774366) (lf 10403094675)) (node (lf 12148170915) (lf 8264961099116549947444) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 136353804124246) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 107761266884616) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 954848888546885656) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935583414) (lf 8043681236124437119030) (lf 105565935583414) (lf 105565935583414)) (node (lf 14832803997) (lf 1130491476795719692) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 8191264172823892541452) (lf 3277083) (lf 3277083))) (node (node (lf 10773348927598900822020) (lf 1117009263874179096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 126457663258818) (lf 9150539925943575281722) (lf 126457663258818) (lf 126457663258818)) (node (lf 128108474425509) (lf 1130534358689366042) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195211) (lf 8191120063133374562326) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 116553869885451) (lf 7453277330577507614758) (lf 352267)) (node (lf 130304007577741) (lf 1053928083168247836) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 8265123241897275113548) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 1103512763341062206) (lf 974899) (lf 974899))) (node (node (lf 99516339626131) (lf 1008918476045942860) (lf 99516339626131) (lf 99516339626131)) (node (lf 134152566751380) (lf 8412634130898297126964) (lf 134152566751380) (lf 134152566751380)) (node (lf 12618104422856248672278) (lf 136354072559706) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 991297) (lf 8781650052977196253192) (lf 991297) (lf 991297))) (node (node (lf 121506840682637) (lf 819754091852234776) (lf 121506840682637) (lf 121506840682637)) (node (lf 11880144581317376901187) (lf 8634031089679745056822) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 123710025195735) (lf 1130534357749841932) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211559) (lf 6051252713483388846100) (lf 3211559) (lf 3211559))) (node (node (lf 10846928735012479320070) (lf 15033171992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638077641) (lf 1116994970625966138) (lf 15638077641) (lf 15638077641)) (node (lf 131407277777063) (lf 1130496975964553252) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 6051252716781923729434) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 7453340374375221149722) (lf 1204357)) (node (lf 15637717129) (lf 8486313007608072929308) (lf 15637717129) (lf 15637717129)) (node (lf 99740291233317385855918090) (lf 125357211287616) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15638257865) (lf 1130517866820010022) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980775231620) (lf 1026906486276390940) (lf 7453367404769078444074) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 8043699245025388494892) (lf 12819243183) (lf 12819243183)) (node (lf 12396644407632502292496) (lf 8265123246295321624660) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9224480056518695862450) (lf 1130534363923857512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14362534034) (lf 1008926169741606923) (lf 14362534034) (lf 14362534034)) (node (lf 32439015923739) (lf 126455917625396) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711852233) (lf 1117019159881777254) (lf 16711852233) (lf 16711852233)) (node (lf 3293449) (lf 7010456379322219577356) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777241) (lf 12482723864) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571876035) (lf 128655075131446) (lf 125907571876035) (lf 125907571876035)) (node (lf 123709890896033) (lf 1103472078725873686) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391797) (lf 114359142055956) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 107762877497376) (lf 2483134469)) (node (lf 102816082665643) (lf 8412580074508629049372) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 954873080621727816) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 16443113520) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 954862086377865268) (lf 130854635290686) (lf 5435957261)) (node (lf 11879702701) (lf 123156845821996) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 981902374967394390) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 7453178234893030866952) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897477251082) (lf 128652189614186) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576148527) (lf 9150422830154240180278) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675162) (lf 1130507969201946632) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162391) (lf 104463000387596) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 109959619084312) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 7527172404258653405242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 1130494776270176282) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 7453178242589612261398) (lf 3309887) (lf 3309887)))) (node (node (node (lf 188423) (lf 3187075) (lf 114360215797796) (lf 188423)) (node (lf 26941055082509) (lf 117658213859356) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 126457259802696) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503516619794991923246) (lf 16443375696) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 12482723851) (lf 8560199081786545356862) (lf 12013723795)) (node (lf 12282388627) (lf 8633913994989921583156) (lf 12282388627) (lf 12282388627)) (node (lf 186922681647124) (lf 8634085152666482901082) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007277) (lf 127552476479496) (lf 2007277) (lf 2007277))) (node (node (lf 1279039888305635348) (lf 1026906483658555416) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581121) (lf 900819989488533558) (lf 1581121) (lf 1581121)) (node (lf 53332690034767) (lf 1130494775330652172) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473693) (lf 5682272796012252938260) (lf 3473693) (lf 3473693))) (node (node (lf 125905692565667) (lf 1053959967663112216) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 963872583295090746) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 1130500274231050272) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375437) (lf 111060741341206) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1400971) (lf 128652189450264) (lf 114360350015526) (lf 1400971)) (node (lf 1062946280693907596) (lf 7822230229749414133804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449862223) (lf 123158993305676) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 1103509465208782916) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108525670533) (lf 963886877818667092) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307581975) (lf 8265096207105371308084) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134423) (lf 9150612004428334268512) (lf 14430134423) (lf 14430134423)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 1026919677798285336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 8265105215404137693238) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926708973774) (lf 1130493676355878932) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162411) (lf 7453205263087864905748) (lf 3162411) (lf 3162411))) (node (node (lf 11745419427) (lf 15435874328) (lf 11745419427) (lf 11745419427)) (node (lf 15638012041) (lf 7822338327135587500096) (lf 15638012041) (lf 15638012041)) (node (lf 15504007335) (lf 1103489671851704356) (lf 15504007335) (lf 15504007335)) (node (lf 3359063) (lf 7010483408616565243930) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 7453232287984164061210) (lf 155653)) (node (lf 15503646887) (lf 16643981336) (lf 15503646887) (lf 15503646887)) (node (lf 128106595131529) (lf 954868682575216704) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 1130525563267301412) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 810733704162213916) (lf 7674755353052736733222) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 100067101294636) (lf 3288719399) (lf 3288719399)) (node (lf 1695947) (lf 1035940072937799756) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519248530) (lf 14227767307) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642742935) (lf 9150539922645040398388) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761431) (lf 136354475212896) (lf 1761431) (lf 1761431)) (node (lf 3293443) (lf 7674512144379207122956) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 98964502642712) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8486484158687564480566) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 16442884116) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 7010501419716539875348) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597579) (lf 3359079) (lf 7674755346455666966554) (lf 1597579)) (node (lf 127554490237064) (lf 6863008536317934354460) (lf 127554490237064) (lf 127554490237064)) (node (lf 120410282221763) (lf 1053947874377547840) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 1130534359494672422) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 385031) (lf 85771236130844) (lf 111062486171696) (lf 385031)) (node (lf 12819226791) (lf 8265096202707324796972) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 125358553464916) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523817079) (lf 81372987424776) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768329) (lf 119856096591962) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276699) (lf 1116991672091082804) (lf 105015911276699) (lf 105015911276699)) (node (lf 136353804878024) (lf 1130480481410842632) (lf 136353804878024) (lf 136353804878024)) (node (lf 3260685) (lf 7010483400919983849484) (lf 3260685) (lf 3260685))) (node (node (lf 87046201075363972919820304) (lf 1008911876090232856) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840344261) (lf 1116992771602710582) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 16442900502) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 7453367392674450538516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3391859) (lf 7453340377673756033056) (lf 9463472261)) (node (lf 129205167055019) (lf 7822338307344378200092) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495239061920104516) (lf 963880279876485192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224444022773874507946) (lf 1130517867491098672) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5436088337) (lf 837769595577647158) (lf 130855037943876) (lf 5436088337)) (node (lf 1466419) (lf 128654404042796) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 125358687682646) (lf 14698586323) (lf 14698586323)) (node (lf 1117028512710705334) (lf 7674566185375712411656) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120409073868947) (lf 1138814) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 7896071254737473241142) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853205) (lf 1130525561388253192) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 127552744914956) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 1117004865827602456) (lf 12013887651) (lf 12013887651)) (node (lf 15503843529) (lf 8043699252721969889338) (lf 15503843529) (lf 15503843529)) (node (lf 57731139264581) (lf 1130507970409906202) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195205) (lf 7674566193072293806102) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740205138888510980100) (lf 85771235328024) (lf 7453367401470543560740) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 8412724189696705167388) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 8265096220299510841420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877774) (lf 16846225512) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1220629) (lf 963880280748900424) (lf 8191291228506517274698) (lf 1220629)) (node (lf 169328347856932) (lf 7822320306140008218676) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916693) (lf 8634103167064992415834) (lf 14295916693) (lf 14295916693)) (node (lf 8523735103) (lf 8191237149027105013768) (lf 8523735103) (lf 8523735103))) (node (node (lf 88521223397517) (lf 85770362912792) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691323553) (lf 8412634131997808754742) (lf 106115691323553) (lf 106115691323553)) (node (lf 52232909938767) (lf 1130507969470382092) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 6051225691885624573972) (lf 3244321) (lf 3244321))) (node (node (lf 12148056197) (lf 1026940568519524376) (lf 12148056197) (lf 12148056197)) (node (lf 1477237857751474244) (lf 125356808634426) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 9003074083391570215076) (lf 1130514567882424352) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211601) (lf 7453340372176197894166) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 7453277323980437848090) (lf 155659)) (node (lf 11208532105) (lf 7527046286976412385308) (lf 11208532105) (lf 11208532105)) (node (lf 15638012041) (lf 8265123235300205346880) (lf 15638012041) (lf 15638012041)) (node (lf 66527500738633) (lf 1130496976098770982) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479093893) (lf 918820090991050763) (lf 111062083518506) (lf 112710479093893)) (node (lf 4228243499) (lf 8633913990591875072044) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 13691240524) (lf 1958095) (lf 1958095)) (node (lf 2023603) (lf 1130525566220091472) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 981902375839809622) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 119858847760436) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14430150857) (lf 128658162139236) (lf 14430150857) (lf 14430150857)) (node (lf 3449251) (lf 7453160222693544607756) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 981884780365135896) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 123157516910646) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510223393) (lf 1130514567077117972) (lf 6510223393) (lf 6510223393)) (node (lf 3522861) (lf 93468420816916) (lf 3522861) (lf 3522861)))) (node (node (node (lf 873787397950750852) (lf 3342697) (lf 90170691190816) (lf 873787397950750852)) (node (lf 58827831877675) (lf 819740902544556060) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314800843) (lf 7896125307828606435400) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098538) (lf 1130507971483648042) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433739) (lf 981879286095626284) (lf 130853695766576) (lf 1433739)) (node (lf 1450033) (lf 9150548925446248644652) (lf 1450033) (lf 1450033)) (node (lf 123159329751244) (lf 9150639019429028773972) (lf 123159329751244) (lf 123159329751244)) (node (lf 8523800679) (lf 8559955857719852957704) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 123154631475296) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 7896044233139708969014) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 52232909840411) (lf 1130491476527284232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 91268860657676) (lf 3211535) (lf 3211535))) (node (node (lf 15033704604) (lf 918844280247222296) (lf 15033704604) (lf 15033704604)) (node (lf 117111747289221) (lf 8043645209526441345082) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181459523) (lf 1130514567211335702) (lf 7181459523) (lf 7181459523)) (node (lf 3359035) (lf 8560226080294565445652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 8191264183819008819232) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 8043735265026314502172) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323595) (lf 981894678385999944) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 1130534360165761072) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 1053942377691824182) (lf 127557308317776) (lf 1812111379)) (node (lf 3959840803) (lf 11543756844) (lf 3959840803) (lf 3959840803)) (node (lf 14430134467) (lf 128657222615126) (lf 14430134467) (lf 14430134467)) (node (lf 16712130793) (lf 8560054936911655288840) (lf 16712130793) (lf 16712130793))) (node (node (lf 8043618171440365453450) (lf 864776894657298456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372719) (lf 8633941017687197483062) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 1103464381473275916) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 7674728317161321299980) (lf 3162395) (lf 3162395))) (node (node (lf 55528894341157) (lf 1035944469373550616) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909059) (lf 7896161328929044070458) (lf 15503909059) (lf 15503909059)) (node (lf 1603336999258325028) (lf 1130517866014703642) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 7453232285785140805654) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13422895236) (lf 102263909990424) (lf 93469628776486) (lf 13422895236)) (node (lf 130303739125901) (lf 1026906485403975708) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 8265105227498765598796) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407076245678) (lf 1130514569895690302) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801187861) (lf 963882476215304203) (lf 8781695136252470034526) (lf 46732801187861)) (node (lf 169328347742228) (lf 900818889976905780) (lf 169328347742228) (lf 169328347742228)) (node (lf 9003002017000365523092) (lf 128657491050586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040481) (lf 8560199052099731406856) (lf 1040481) (lf 1040481))) (node (node (lf 121506572230797) (lf 1008900880973791256) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953452704) (lf 918834387998048310) (lf 12953452704) (lf 12953452704)) (node (lf 105784551419033653416149022) (lf 1130517865075179532) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 7010456383720266088468) (lf 3195173) (lf 3195173))) (node (node (lf 125905692565637) (lf 1026943867054456856) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012101) (lf 1053944575842664506) (lf 15638012101) (lf 15638012101)) (node (lf 13208400242012188368994) (lf 1130534359092019232) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3342673) (lf 8191264178321450680342) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 114359544709146) (lf 548899)) (node (lf 15637733513) (lf 7084360458003596869660) (lf 15637733513) (lf 15637733513)) (node (lf 58829979607107) (lf 8634085138372831739968) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257893) (lf 1130507971215212582) (lf 15638257893) (lf 15638257893))) (node (node (lf 918820095354028164) (lf 963856091493089308) (lf 130853293113386) (lf 918820095354028164)) (node (lf 7449600047) (lf 109962706092076) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 117661971955796) (lf 53331750363153) (lf 53331750363153)) (node (lf 1859795) (lf 1103512765488545886) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 14362001419) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1008905281033994292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711868617) (lf 1053968765098475622) (lf 16711868617) (lf 16711868617)) (node (lf 3211529) (lf 6125012663782550487052) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 100064014286872) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 8634112154473037873206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 1130534358286712852) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309873) (lf 104463537258516) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 7453250305681208459296) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 837755301054070812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478226456714) (lf 918844283602698312) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900334283) (lf 1130525563669954602) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1140957193) (lf 1116987274916986924) (lf 114361960628286) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 9150566939844758159404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 8265123247394833252438) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 7674521149379438624776) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 15704342535) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 8486340043499488362550) (lf 69823350956091) (lf 69823350956091)) (node (lf 1558295504352788506) (lf 1130500272620437512) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326223) (lf 8191120057635816423436) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 1026930672914726936) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 105565599039546) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 1130534358420930582) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 84672461881366) (lf 3211583) (lf 3211583)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 8191120070829955956772) (lf 13221666949)) (node (lf 26941055131685) (lf 116558702215196) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 125357748158536) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 16845930564) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 954865381221548043) (lf 130857453863016) (lf 12013707411)) (node (lf 12148170899) (lf 8633895980591412068404) (lf 12148170899) (lf 12148170899)) (node (lf 8043744303020015894674) (lf 14362329174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056379) (lf 111059801817096) (lf 2056379) (lf 2056379))) (node (node (lf 18143888236557) (lf 963856087935844376) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935583406) (lf 8633977046484216512566) (lf 105565935583406) (lf 105565935583406)) (node (lf 14832738461) (lf 1103472078054785036) (lf 14832738461) (lf 14832738461)) (node (lf 3293467) (lf 8560199054298754662412) (lf 3293467) (lf 3293467))) (node (node (lf 11611185315) (lf 116556688949272) (lf 11611185315) (lf 11611185315)) (node (lf 126458200129730) (lf 954865384040333370) (lf 126458200129730) (lf 126458200129730)) (node (lf 125909316706469) (lf 1130493677161185312) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 7453277321781414592534) (lf 3244363) (lf 3244363)))) (node (node (node (lf 614411) (lf 116557561364504) (lf 104464745218086) (lf 614411)) (node (lf 130303739076749) (lf 136349911810076) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 9150566957436944203852) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 1130534361105285182) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 1053954472319729740) (lf 117108525670547) (lf 117108525670547)) (node (lf 1098977826827436180) (lf 112162266251316) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1540295949585891350) (lf 14630764634) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 794689) (lf 8781695088973470040072) (lf 794689) (lf 794689))) (node (node (lf 121506572181645) (lf 837768490630152216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 123710025195727) (lf 1130485979774369812) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 6272613642368306118676) (lf 3227943) (lf 3227943))) (node (node (lf 10847144907794593103878) (lf 123153758814232) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027399305) (lf 8043681241621995257920) (lf 14027399305) (lf 14027399305)) (node (lf 16577798375) (lf 1130500274499485732) (lf 16577798375) (lf 16577798375)) (node (lf 3473749) (lf 6125039693076896153626) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 8191210137324945391642) (lf 1335429)) (node (lf 15637815433) (lf 8633886960198017777692) (lf 15637815433) (lf 15637815433)) (node (lf 99740291233317385788735498) (lf 1026926276613275712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 1103503965637296166) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 139275) (lf 1053928084040663068) (lf 7674755355251759988778) (lf 139275)) (node (lf 16040468655) (lf 8265060173910305767468) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 119860995244116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040053) (lf 7453115184498247565320) (lf 2040053) (lf 2040053))) (node (node (lf 117659959222418) (lf 1008926172627337306) (lf 117659959222418) (lf 117659959222418)) (node (lf 1414164371814629418) (lf 1035926878798266420) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711950537) (lf 136355146301546) (lf 16711950537) (lf 16711950537)) (node (lf 3326217) (lf 7453178237092054122508) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 1116994970222805016) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 9150639002936354357302) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101206689) (lf 1130493676490096662) (lf 15101206689) (lf 15101206689)) (node (lf 3424565) (lf 122055723565076) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 111061412429856) (lf 4630618117)) (node (lf 102815948431523) (lf 864776898818342940) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 8043744296414825070664) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498250) (lf 16845766704) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 2214731785) (lf 963869282075574283) (lf 111063828348996) (lf 2214731785)) (node (lf 106114751783085) (lf 1008900882987483180) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151171) (lf 8634085150467459645526) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7674539163777948139528) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 16643981323) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 837769594705231926) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029609626) (lf 1130511267736879112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211543) (lf 107761535320076) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 954875276826345496) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 8043681238323460374586) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442819) (lf 1130496975293464602) (lf 15772442819) (lf 15772442819)) (node (lf 3326271) (lf 7674539171474529533974) (lf 3326271) (lf 3326271)))) (node (node (node (lf 319495) (lf 3219847) (lf 122056797306916) (lf 319495)) (node (lf 1351106279510458404) (lf 9150548916650155622428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130306155323533) (lf 128656283091016) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503584176538449985582) (lf 16846028880) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14161207443) (lf 12483387450) (lf 7674755369545411149892) (lf 14161207443)) (node (lf 12550824099) (lf 102266661453876) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 123159932829786) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 130851011411976) (lf 2007261) (lf 2007261))) (node (node (lf 1279039888305635340) (lf 1035913683047514136) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 7822338321638029361206) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 1130496974353940492) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 5903633724897170210836) (lf 3490077) (lf 3490077))) (node (node (lf 125906229436579) (lf 14362001432) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874309) (lf 8634058113476532584506) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307497435301) (lf 16442982432) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457357) (lf 114359276273686) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1663115) (lf 196619) (lf 122056931524646) (lf 1663115)) (node (lf 1062944631225090188) (lf 98967589650476) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448523) (lf 1008918475173527628) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 1103512763743715396) (lf 2023669) (lf 2023669))) (node (node (lf 117110136348821) (lf 981901276328181844) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578646) (lf 8412670159695316156468) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827031) (lf 1026943868799320160) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 81373255860236) (lf 3219847) (lf 3219847))) (node (node (lf 990878240020267148) (lf 1035926877187244056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 8412679167994082541622) (lf 1663171) (lf 1663171)) (node (lf 123160269373654) (lf 1130494775867523092) (lf 123160269373654) (lf 123160269373654)) (node (lf 3195179) (lf 7674566191972782178324) (lf 3195179) (lf 3195179))) (node (node (lf 12282290339) (lf 1117019159478976536) (lf 12282290339) (lf 12282290339)) (node (lf 14027399365) (lf 7896125303430559924288) (lf 14027399365) (lf 14027399365)) (node (lf 16577847527) (lf 1130514568150859812) (lf 16577847527) (lf 16577847527)) (node (lf 3408215) (lf 7453205266386399789082) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 93468823470106) (lf 286725)) (node (lf 127005875364007) (lf 1032216) (lf 127005875364007) (lf 127005875364007)) (node (lf 15638077641) (lf 8265105220901695832128) (lf 15638077641) (lf 15638077641)) (node (lf 66527500755045) (lf 1103509463061299236) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81000833945388945089052676) (lf 819740897712504843) (lf 8191264187117543702566) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 819749698637578284) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 128656551526476) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1103509465611436106) (lf 2056439) (lf 2056439))) (node (node (lf 954862087049461892) (lf 14228217940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 954862085505450036) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430134423) (lf 15033417824) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 5682272791614206427148) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 837769590141796376) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 119858981978166) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 16845537300) (lf 6510338129) (lf 6510338129)) (node (lf 3440941) (lf 7231862348601457147924) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3457383) (lf 8191264180520473935898) (lf 1335443)) (node (lf 127555161342088) (lf 7084369465202851627036) (lf 127555161342088) (lf 127555161342088)) (node (lf 129206375243971) (lf 136352327729216) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 1130500274902138922) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 954857688331354156) (lf 114361021104176) (lf 385055)) (node (lf 16040452263) (lf 116559775957036) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 1026937271729553492) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 7231790284410349322248) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 1026943867054456843) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911211163) (lf 7379535399074901999670) (lf 105015911211163) (lf 105015911211163)) (node (lf 136354475983048) (lf 1130484879457419272) (lf 136354475983048) (lf 136354475983048)) (node (lf 3293453) (lf 7453205258689818394636) (lf 3293453) (lf 3293453))) (node (node (lf 87046201075363972919787536) (lf 1026926274868150296) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377215173) (lf 7379562422871689527354) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806339) (lf 16845553686) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 7674728321559367811092) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000343173) (lf 3424627) (lf 7674728328156437577760) (lf 10000343173)) (node (lf 129205167022243) (lf 8412634117704157593628) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104460) (lf 8265123239698251857992) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726117) (lf 1103503966308384816) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436219409) (lf 918834388870463542) (lf 114362765934666) (lf 5436219409)) (node (lf 3691421747) (lf 9150638997438796218412) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 126458199326806) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 91268592222216) (lf 2039929) (lf 2039929))) (node (node (lf 837755303000948874) (lf 774704900767711256) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 96114251522628260181950494) (lf 8043645207327418089526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853197) (lf 1130531058946473992) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 130851279847436) (lf 3408153) (lf 3408153))) (node (node (lf 15235113123) (lf 981901273039798296) (lf 15235113123) (lf 15235113123)) (node (lf 15503909065) (lf 8265060181606887161914) (lf 15503909065) (lf 15503909065)) (node (lf 57731139018789) (lf 1130511268944838682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227973) (lf 90170020102166) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9740205143286557491204) (lf 94560952975371) (lf 7674755351953225105444) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 123155772080156) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 116561923440716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877742) (lf 16443621486) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 29139004497941) (lf 1008916277022687304) (lf 8560226109981379395658) (lf 29139004497941)) (node (lf 169328347856916) (lf 8412616116499787612212) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832804037) (lf 125358956118106) (lf 14832804037) (lf 14832804037)) (node (lf 8523604031) (lf 8560172030501967134728) (lf 8523604031) (lf 8523604031))) (node (node (lf 121506840682651) (lf 810742494416699416) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953567408) (lf 8486421108292781178934) (lf 12953567408) (lf 12953567408)) (node (lf 69825364451415) (lf 1103492968776024076) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 6125012668180596998164) (lf 3277089) (lf 3277089))) (node (node (lf 15369412773) (lf 14630469656) (lf 15369412773) (lf 15369412773)) (node (lf 1477237857281671176) (lf 1026922978078392378) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 9003074085041038983332) (lf 1130517866417356832) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244369) (lf 8191210135125922136086) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 104463939911706) (lf 286731)) (node (lf 15637733541) (lf 7822194192156302082076) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 119859653066816) (lf 1663051) (lf 1663051)) (node (lf 1621361843598311496) (lf 1130500274633703462) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 112711552835717) (lf 954848888546885643) (lf 114360618450986) (lf 112711552835717)) (node (lf 7449468971) (lf 102266124582956) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1117004866230616140) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1103512764549021776) (lf 2056419) (lf 2056419))) (node (node (lf 47832447000599) (lf 1008923973604081750) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161174) (lf 9150566944242804670516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711868629) (lf 136354743648356) (lf 16711868629) (lf 16711868629)) (node (lf 3514795) (lf 7674521151578461880332) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 1008906378532012056) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1008906380545622070) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 1103496267847827476) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178801) (lf 7231889370199221420052) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3359083) (lf 7453223284083444187168) (lf 1089541)) (node (lf 32438747488291) (lf 7084387479601361141788) (lf 32438747488291) (lf 32438747488291)) (node (lf 129207314768067) (lf 8043699260418551283784) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 1130514568553513002) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695883) (lf 1008900880973791243) (lf 7453340386469849055280) (lf 1695883)) (node (lf 11215908654132681342992) (lf 963864886713696300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159329751240) (lf 136353669906516) (lf 123159329751240) (lf 123159329751240)) (node (lf 8523800663) (lf 5682272789415183171592) (lf 8523800663) (lf 8523800663))) (node (node (lf 32437673631771) (lf 15301640203) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126002723126591642) (lf 8043618185729653817398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1558297154224275530) (lf 1130493675550572552) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244303) (lf 7453232280287582666764) (lf 3244303) (lf 3244303))) (node (node (lf 123158188531868) (lf 954873077803057176) (lf 123158188531868) (lf 123158188531868)) (node (lf 125907840311429) (lf 8412580091001303466042) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 1130517865746268182) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 8781650059574266019860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 91270471270436) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 8412670146501176623132) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082829) (lf 123158724870216) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 16443228222) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 12214255627) (lf 130855843250256) (lf 1812127763)) (node (lf 12282405043) (lf 1116987274044571692) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 9150639020528540401750) (lf 14430134419) (lf 14430134419)) (node (lf 136905708437736) (lf 7453277314084833198088) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 981886983751221386) (lf 900805692213133336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911309487) (lf 105565330604086) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101304989) (lf 1130485979237498892) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 8560172032700990390284) (lf 3195163) (lf 3195163))) (node (node (lf 10773132750418740527108) (lf 1053958868151468056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909071) (lf 8043735281518988918842) (lf 15503909071) (lf 15503909071)) (node (lf 1603338648727093284) (lf 1130525562596212762) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490121) (lf 93468555034646) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 112155286503435) (lf 7453250308979743342630) (lf 106507)) (node (lf 97318390243469) (lf 126454307012636) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 9150548943038434689100) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 1130517868430622782) (lf 974947) (lf 974947))) (node (node (lf 83417800140907063963435012) (lf 963882479772155980) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 99517816152213) (lf 7822338320538517733428) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 9150639022727563657306) (lf 1761367) (lf 1761367)) (node (lf 1040449) (lf 8191291192222633558024) (lf 1040449) (lf 1040449))) (node (node (lf 88521223348365) (lf 1026915279751708696) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 105785658228184424664121374) (lf 1103503963892465676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227941) (lf 7453178241490100633620) (lf 3227941) (lf 3227941))) (node (node (lf 125906229436549) (lf 1035951066443415576) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 136351925076026) (lf 13490495625) (lf 13490495625)) (node (lf 15638257891) (lf 1103473179177041956) (lf 15638257891) (lf 15638257891)) (node (lf 3375445) (lf 8560199059796312801302) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 122056126218266) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 7379508363183486566428) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 123158187999296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 1103489671985922086) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828891447050372) (lf 981870486713761803) (lf 7453340383171314171946) (lf 918828891447050372)) (node (lf 11879702699) (lf 900814491930394668) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 9150548947436481200212) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 1130534363252768862) (lf 1859763) (lf 1859763))) (node (node (lf 118209782145171) (lf 14362435670) (lf 118209782145171) (lf 118209782145171)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (node (lf 15101239497) (lf 136354877866086) (lf 15101239497) (lf 15101239497)) (node (lf 3227913) (lf 6272586616372495335436) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793625) (lf 864793387331960856) (lf 53328528793625) (lf 53328528793625)) (node (lf 97926681115943860034904068) (lf 126456051843126) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101305041) (lf 1130488178931875862) (lf 15101305041) (lf 15101305041)) (node (lf 3326257) (lf 107762072190996) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 7453277327278972731424) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 7822284264148849655836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058123378647646346) (lf 8265096218100487585864) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900334251) (lf 1130531061228175402) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 2214731789) (lf 918833289358835764) (lf 122058542137406) (lf 2214731789)) (node (lf 1369129474381430800) (lf 8412724198492798189612) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107603027) (lf 119861129461846) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 84671522357256) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 15704342539) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 8633913996089433210934) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 16442785800) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 96766418878476) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 1053952271081603096) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 9150449853951027707962) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 1130491477735243802) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 7010456384819777716246) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 107763145932836) (lf 13221798021)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 9150611991234194735176) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438324327) (lf 16443326538) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 981886982677020730) (lf 7453367415764194721854) (lf 14161191059)) (node (lf 12550856883) (lf 100067638165556) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 1117010363788755030) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 114358336749576) (lf 2056429) (lf 2056429))) (node (node (lf 15944730714125) (lf 981870486713761816) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 109963377180726) (lf 105565935550638) (lf 105565935550638)) (node (lf 1826911) (lf 1130493675819008012) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8781559983183671934988) (lf 3326235) (lf 3326235))) (node (node (lf 12148056227) (lf 981902372551442456) (lf 12148056227) (lf 12148056227)) (node (lf 126458200178888) (lf 8043744288718243676218) (lf 126458200178888) (lf 126458200178888)) (node (lf 130307766132933) (lf 1130494776672829472) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293515) (lf 104463671476246) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1155211) (lf 119852807421963) (lf 107763280150566) (lf 1155211)) (node (lf 792728653582860428) (lf 10470015004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 981896877409255500) (lf 6375989323) (lf 6375989323)) (node (lf 811059) (lf 1103496271069052996) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 13690830859) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566636692) (lf 9150503893848021368884) (lf 134152566636692) (lf 134152566636692)) (node (lf 14967038163) (lf 1117012562812010586) (lf 14967038163) (lf 14967038163)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 900818886352863256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 9150539923744552026166) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 1130491477332590612) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 87970862596116) (lf 3260711) (lf 3260711))) (node (node (lf 10847144912193109417990) (lf 15301640216) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1908937) (lf 109964048269376) (lf 1908937) (lf 1908937)) (node (lf 15638257831) (lf 16443015204) (lf 15638257831) (lf 15638257831)) (node (lf 3490133) (lf 6272613645666841002010) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 7453367395972985421850) (lf 1597573)) (node (lf 96768164659336) (lf 98966515908636) (lf 96768164659336) (lf 96768164659336)) (node (lf 113813212455107) (lf 126456722931776) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712016101) (lf 1130525563401519142) (lf 16712016101) (lf 16712016101))) (node (node (lf 253969) (lf 10469212171) (lf 8191264189316566958122) (lf 253969)) (node (lf 11745452199) (lf 112161729380396) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632368042000) (lf 9150566961834990714964) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007269) (lf 8190984947447971807240) (lf 2007269) (lf 2007269))) (node (node (lf 14362787991) (lf 1053962168901124186) (lf 14362787991) (lf 14362787991)) (node (lf 1414164371814629402) (lf 128654940913716) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1117015867253227720) (lf 15704506474) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3178765) (lf 6051252709085342334988) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293657) (lf 102263037575192) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311491) (lf 1053942376819408950) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714698912) (lf 1130494776001740822) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473717) (lf 127553281785876) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 114359947362336) (lf 2483200005)) (node (lf 129205167038635) (lf 7822320292945868685340) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 8265105225299742343240) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498218) (lf 1130507971886301232) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288473609) (lf 12080021515) (lf 114362363281476) (lf 3288473609)) (node (lf 12953460911) (lf 125355869110316) (lf 12953460911) (lf 12953460911)) (node (lf 5839151123) (lf 123159664394326) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 8559982879317617229832) (lf 16577781975) (lf 16577781975))) (node (node (lf 102814874558611) (lf 16644137080) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216705567) (lf 7379562420672666271798) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224362949183415074970) (lf 1130514566271811592) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227927) (lf 111060070252556) (lf 3227927) (lf 3227927))) (node (node (lf 12013838499) (lf 1008918473160097816) (lf 12013838499) (lf 12013838499)) (node (lf 13893181635) (lf 109963645616186) (lf 13893181635) (lf 13893181635)) (node (lf 15772442787) (lf 1130500273828397082) (lf 15772442787) (lf 15772442787)) (node (lf 3350935) (lf 8191048005539336503318) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3416479) (lf 127554355527716) (lf 1122313)) (node (lf 1351104630041640972) (lf 8265123215508996046876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793800333) (lf 136352864600136) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538181550126) (lf 16443490398) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013756563) (lf 1053947873035026439) (lf 8560199085085080240196) (lf 12013756563)) (node (lf 12550824083) (lf 8265006135112823734324) (lf 12550824083) (lf 12550824083)) (node (lf 1531270608053633044) (lf 9150593986731289870426) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1941725) (lf 7453340364479616499720) (lf 1941725) (lf 1941725))) (node (node (lf 1279038238836817932) (lf 1053928081825431576) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362592305) (lf 7896125297933001785398) (lf 4362592305) (lf 4362592305)) (node (lf 53332690034719) (lf 1130500272888872972) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522845) (lf 82473304375316) (lf 3522845) (lf 3522845))) (node (node (lf 12148121765) (lf 1117010363385823256) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 119859250413626) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041039229124) (lf 16845635616) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490125) (lf 122055857782806) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155085) (lf 9329164312) (lf 127554489745446) (lf 1155085)) (node (lf 1062946280693858444) (lf 9150395803058917769260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712335) (lf 125358016593996) (lf 1712335) (lf 1712335)) (node (lf 2056437) (lf 1130534361507938372) (lf 2056437) (lf 2056437))) (node (node (lf 117110136283269) (lf 1008922871206674443) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 8486457135990288580660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716439) (lf 126458870415456) (lf 16577716439) (lf 16577716439)) (node (lf 3227907) (lf 7010429357724455305228) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 1053941275965161496) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1728707) (lf 9150548930943806783542) (lf 1728707) (lf 1728707)) (node (lf 123160269373646) (lf 1130496974890811412) (lf 123160269373646) (lf 123160269373646)) (node (lf 3244331) (lf 6272631656766815633428) (lf 3244331) (lf 3244331))) (node (node (lf 15503515811) (lf 126452293746712) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 8412634137495366893632) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1103496268921569316) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 6272631660065350516762) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 7453250302382673575962) (lf 548869)) (node (lf 1035927981531652258) (lf 136347898544152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14027399305) (lf 117660629778496) (lf 14027399305) (lf 14027399305)) (node (lf 57731273498697) (lf 1103512761596231716) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 837755296490422283) (lf 7453277332776530870314) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 7527109346167288709164) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 9150639015030982262860) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 1130531063375659082) (lf 2023651) (lf 2023651))) (node (node (lf 7822230220957683957892) (lf 116557561708628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322647) (lf 117659824472116) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038103) (lf 1117015861346893920) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 82472767504396) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 864791188308672536) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 981884782781349942) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332689952801) (lf 1130507970007253012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 91269397528596) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3228009) (lf 8560199061995336056858) (lf 1597587)) (node (lf 127555161325704) (lf 7822239228152575868956) (lf 127555161325704) (lf 127555161325704)) (node (lf 129207314784459) (lf 12885934144) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 16443064362) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647215) (lf 963864884028997643) (lf 122057602613296) (lf 647215)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322191048) (lf 126458065109076) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147479) (lf 7453151213295266594824) (lf 8121147479) (lf 8121147479))) (node (node (lf 1261025489527685140) (lf 1053965465221333003) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1126004372998078634) (lf 7527109351664846848054) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 136354475966664) (lf 1130485978969063432) (lf 136354475966664) (lf 136354475966664)) (node (lf 3326221) (lf 90169349013516) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454621) (lf 12885426200) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 7822284280641524072506) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181492323) (lf 1130507970141470742) (lf 7181492323) (lf 7181492323)) (node (lf 3506487) (lf 8560172037099036901396) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074084997) (lf 3473779) (lf 8560172043696106668064) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 8633995046589074866204) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 119860189937736) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726093) (lf 1130525564072607792) (lf 15906726093) (lf 15906726093))) (node (node (lf 1204243) (lf 954863182198259723) (lf 122059347443786) (lf 1204243)) (node (lf 3959857203) (lf 1053936879261270060) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 9150621006130030886998) (lf 14295916691) (lf 14295916691)) (node (lf 8121147497) (lf 7453232278088559411208) (lf 8121147497) (lf 8121147497))) (node (node (lf 981870491076804746) (lf 819740897712504856) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691405495) (lf 8412580088802280210486) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832853149) (lf 1130534357481406472) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 7453340366678639755276) (lf 3490073) (lf 3490073))) (node (node (lf 8338730055520019054755) (lf 1008922871206674456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430101699) (lf 112162668904506) (lf 14430101699) (lf 14430101699)) (node (lf 1603338648727339076) (lf 1103492969715548186) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342661) (lf 7453223278585886048278) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143287027277830) (lf 94567328481304) (lf 8191264186018032074788) (lf 9740205143287027277830)) (node (lf 95119232770189) (lf 1008892086894460956) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 9150539935839179931724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1076488969238724782) (lf 16846274670) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46731190542357) (lf 13422362635) (lf 8560289160376162697290) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 109963242962996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832803989) (lf 1026940570264436826) (lf 14832803989) (lf 14832803989)) (node (lf 69826438225983) (lf 7674755336560062316552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 918828887084204056) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567392) (lf 112162400469046) (lf 12953567392) (lf 12953567392)) (node (lf 69825364451407) (lf 1130514566540247052) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326241) (lf 6272586620770541846548) (lf 3326241) (lf 3326241))) (node (node (lf 15369281669) (lf 1117012562409111576) (lf 15369281669) (lf 15369281669)) (node (lf 14027399365) (lf 1035930177333149754) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 1130525562998865952) (lf 1892455) (lf 1892455)) (node (lf 3260753) (lf 7453367393773962166294) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286739) (lf 3318163) (lf 107762474844186) (lf 286739)) (node (lf 11879637129) (lf 94568469331996) (lf 11879637129) (lf 11879637129)) (node (lf 58829979623499) (lf 981890280339488832) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 16443031590) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 112711552966797) (lf 954848892238331932) (lf 122057199960106) (lf 112711552966797)) (node (lf 4228243495) (lf 105564659515436) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 8043744303011894837332) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1130534362313244752) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 1026938369496236043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107986125593821334) (lf 8634085131775761973300) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101255881) (lf 15301853284) (lf 15101255881) (lf 15101255881)) (node (lf 3547567) (lf 8191029985643268849676) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 12214255640) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 125356540198966) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 1130517865612050452) (lf 15101321425) (lf 15101321425)) (node (lf 3211569) (lf 96766955749396) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3441003) (lf 91270202834976) (lf 872488965)) (node (lf 58827831894059) (lf 7822257242551085383708) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043708269824413548682) (lf 112163608428616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 1130517867088445482) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 11543085067) (lf 107764890763326) (lf 1695919)) (node (lf 1369129474381430828) (lf 8265123224305089069100) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123159329734856) (lf 14228111444) (lf 123159329734856) (lf 123159329734856)) (node (lf 8523800631) (lf 82472499068936) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738724379) (lf 1117018061242564708) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 8264979114614571089974) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 1130494775062216712) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260687) (lf 93467883945996) (lf 3260687) (lf 3260687))) (node (node (lf 15033958561) (lf 981894675969933336) (lf 15033958561) (lf 15033958561)) (node (lf 125908377182341) (lf 8486367067296275890234) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 1130525562327777302) (lf 15772459235) (lf 15772459235)) (node (lf 3473723) (lf 5903651740395191353366) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 93469494558756) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 8486457122796149047324) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 1008916276150272072) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 16845881406) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 12214951990) (lf 127558247841886) (lf 10134659219)) (node (lf 12550840499) (lf 7822239241346715402292) (lf 12550840499) (lf 12550840499)) (node (lf 14698569923) (lf 1053959969005453398) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 104462731952136) (lf 2056427) (lf 2056427))) (node (node (lf 1286173) (lf 918820090991050776) (lf 1286173) (lf 1286173)) (node (lf 864796144299327662) (lf 9150449851752004452406) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 14832804045) (lf 1130488178260787212) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 7674755338759085572108) (lf 3244315) (lf 3244315))) (node (node (lf 10773348923200854310916) (lf 14227767320) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117661570236610) (lf 116560715481146) (lf 117661570236610) (lf 117661570236610)) (node (lf 128108474425541) (lf 1130531060154433562) (lf 128108474425541) (lf 128108474425541)) (node (lf 3162443) (lf 7453250300183650320406) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 112159514787864) (lf 96768163708966) (lf 221195)) (node (lf 130304007577765) (lf 128653330300956) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465227) (lf 963882478899740748) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931))) (node (node (lf 83418980732527781374738436) (lf 981896878281670732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134152566751396) (lf 8265060178308352278580) (lf 134152566751396) (lf 134152566751396)) (node (lf 1540295950055694418) (lf 1053962168028708954) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 991329) (lf 8560289124092278980616) (lf 991329) (lf 991329))) (node (node (lf 121506840682645) (lf 11543085080) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730115) (lf 8265096208204882935862) (lf 5033730115) (lf 5033730115)) (node (lf 105785658223678075989245982) (lf 1130525561656688652) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162407) (lf 8781343814799604269076) (lf 3162407) (lf 3162407))) (node (node (lf 8412526040113556504708) (lf 1053965465221333016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712329) (lf 12483280954) (lf 1712329) (lf 1712329)) (node (lf 16040927463) (lf 1130494776941264932) (lf 16040927463) (lf 16040927463)) (node (lf 3391829) (lf 8781650060673777647638) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 127553684439066) (lf 1138821)) (node (lf 15637815461) (lf 8412526031313100505116) (lf 15637815461) (lf 15637815461)) (node (lf 99740291179273090748661770) (lf 1008911878103760960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 1130514568285077542) (lf 16712016103) (lf 16712016103))) (node (node (lf 918828892453707914) (lf 981870490002604060) (lf 8781505956480817807402) (lf 918828892453707914)) (node (lf 11879702695) (lf 7822338316140471222316) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 963886876946251860) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1728691) (lf 1103512766159634536) (lf 1728691) (lf 1728691))) (node (node (lf 12215050386) (lf 117657073336406) (lf 12215050386) (lf 12215050386)) (node (lf 34638576050203) (lf 1026919679543509044) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950549) (lf 15436071014) (lf 16711950549) (lf 16711950549)) (node (lf 3260681) (lf 84671790792716) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732825) (lf 954865381221548056) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713432342723) (lf 1035927978309894198) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101304993) (lf 1130491477466808342) (lf 15101304993) (lf 15101304993)) (node (lf 3375413) (lf 111060607123476) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3244399) (lf 104464342564896) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 7896071240443822080028) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 116561655005256) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307900137643) (lf 1130534359763107882) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473613) (lf 954862082686615563) (lf 127556100358206) (lf 3288473613)) (node (lf 1369129474381414416) (lf 8634085127377715462188) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5704933443) (lf 9150566962934502342742) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 7231817306008113594376) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 15704612970) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 102266795671606) (lf 69823350956087) (lf 69823350956087)) (node (lf 9224371956933029675210) (lf 16845438984) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 7453277316283856453644) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 13422362648) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 864793391492759610) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 1130493676758532122) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 7231817313704694988822) (lf 3277119) (lf 3277119)))) (node (node (node (lf 73735) (lf 3539321) (lf 111061680865316) (lf 73735)) (node (lf 24741897609229) (lf 954848891365916700) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1026930674659786824) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 16845979722) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 7674755366246876266558) (lf 10403111059)) (node (lf 12282388643) (lf 7822257255745224917044) (lf 12282388643) (lf 12282388643)) (node (lf 186922681647172) (lf 8412724223781565628506) (lf 186922681647172) (lf 186922681647172)) (node (lf 2056413) (lf 122054918258696) (lf 2056413) (lf 2056413))) (node (node (lf 18143888187405) (lf 1008892084880637976) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015844192430) (lf 9150485880549023481910) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332690034775) (lf 1103473177566429196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 8191291194421656813580) (lf 3440925) (lf 3440925))) (node (node (lf 15369281699) (lf 1008923970718318616) (lf 15369281699) (lf 15369281699)) (node (lf 126458200178882) (lf 9150548933142830039098) (lf 126458200178882) (lf 126458200178882)) (node (lf 130307766132901) (lf 1130496975696117792) (lf 130307766132901) (lf 130307766132901)) (node (lf 3342667) (lf 107762206408726) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1269899) (lf 119856096296984) (lf 111061815083046) (lf 1269899)) (node (lf 1062946280693907620) (lf 1116978477951549468) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 8634085144969901506636) (lf 7449731147) (lf 7449731147)) (node (lf 679987) (lf 1103503967650562116) (lf 679987) (lf 679987))) (node (node (lf 99516339626117) (lf 13691347020) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 918833288486420532) (lf 1499191) (lf 1499191)) (node (lf 1761491) (lf 125359358771296) (lf 1761491) (lf 1761491)) (node (lf 3187075) (lf 6051198665889813790732) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 918833285130780696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 954863185017077814) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 1103472078591655956) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309863) (lf 7010483405318030360596) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120685952352403462) (lf 1117018059967332376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646729) (lf 900825487046672448) (lf 1646729) (lf 1646729)) (node (lf 16040911075) (lf 16845668388) (lf 16040911075) (lf 16040911075)) (node (lf 3539285) (lf 87971265249306) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204363) (lf 3506533) (lf 7674728324857902694426) (lf 1204363)) (node (lf 127555161342116) (lf 9150395794262824747036) (lf 127555161342116) (lf 127555161342116)) (node (lf 120410416455883) (lf 1035933475868033088) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638241481) (lf 1103509463195516966) (lf 15638241481) (lf 15638241481))) (node (node (lf 385041) (lf 10470121500) (lf 8560199070791429079082) (lf 385041)) (node (lf 12819226795) (lf 9150503889449974857772) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 8634085149367948017748) (lf 114912858317001) (lf 114912858317001)) (node (lf 2007253) (lf 5682263782215928414216) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768341) (lf 14630469643) (lf 18143619768341) (lf 18143619768341)) (node (lf 1414162721943142426) (lf 136351522422836) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123159665344712) (lf 1117021358905032810) (lf 123159665344712) (lf 123159665344712)) (node (lf 3195149) (lf 6272613637970259607564) (lf 3195149) (lf 3195149))) (node (node (lf 87045020344130017658339344) (lf 954868679756480536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377182403) (lf 136351656640566) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 1130496975025029142) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 130851816718356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 122056528871456) (lf 4630683653)) (node (lf 102816082649251) (lf 109961632350236) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 8634040106774604464200) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1130514568956166192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957257) (lf 1116991672963498036) (lf 122058944790596) (lf 5435957257)) (node (lf 12953460909) (lf 126455380754476) (lf 12953460909) (lf 12953460909)) (node (lf 6107586627) (lf 9150593984532266614870) (lf 6107586627) (lf 6107586627)) (node (lf 16577781943) (lf 87970057289736) (lf 16577781943) (lf 16577781943))) (node (node (lf 120407060603027) (lf 1032199) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 7527136373262611120182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9224371956382669815962) (lf 1103496267042521096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 114358605185036) (lf 3277079) (lf 3277079))) (node (node (lf 15235063971) (lf 1026932871938015256) (lf 15235063971) (lf 15235063971)) (node (lf 14430052547) (lf 900822188511789114) (lf 14430052547) (lf 14430052547)) (node (lf 8634112179769926238370) (lf 16442933274) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3547567) (lf 87970996813846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 130852890460196) (lf 9739988966106397196292)) (node (lf 1351106279510409228) (lf 8634058096983858167836) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886822541) (lf 13422805064) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411994831) (lf 16846143582) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 12885426187) (lf 8191291225207982391364) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 105565196386356) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681532436) (lf 1008926171754922074) (lf 186922681532436) (lf 186922681532436)) (node (lf 137455329968348) (lf 7453367386077380771848) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1279039888305586188) (lf 10469212184) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 4362592289) (lf 8043699250522946633782) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701911) (lf 16442818572) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 7453160227091591118868) (lf 3178785) (lf 3178785))) (node (node (lf 11611185285) (lf 117656200593432) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 981886981804605498) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041039229092) (lf 1130507970812559392) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3539277) (lf 127553416003606) (lf 3539277) (lf 3539277)))) (node (node (node (lf 24740152582149) (lf 774704900767711243) (lf 130853024677926) (lf 24740152582149)) (node (lf 1433647) (lf 8264961094718503436332) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1026932873683042380) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267))) (node (node (lf 810733704834072708) (lf 1008922874092453972) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841255) (lf 8634031088580233429044) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967038103) (lf 128657893703776) (lf 14967038103) (lf 14967038103)) (node (lf 3252619) (lf 7231790286609372577804) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 12080021528) (lf 2214846491) (lf 2214846491)) (node (lf 1859779) (lf 963870384271835190) (lf 1859779) (lf 1859779)) (node (lf 123160269340878) (lf 1103478675661520916) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260715) (lf 6493992585651732906004) (lf 3260715) (lf 3260715))) (node (node (lf 12282355879) (lf 15704342552) (lf 12282355879) (lf 12282355879)) (node (lf 15638012101) (lf 918839885556187200) (lf 15638012101) (lf 15638012101)) (node (lf 16577781927) (lf 1130517866685792292) (lf 16577781927) (lf 16577781927)) (node (lf 3473751) (lf 7453223280784909303834) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p35670 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c0098357026e1054055814f0872020404b8d5aa43b1b4c36783f980f20a7c125824f243a074c10f83f9239648b6021806a906f48548c48e671c760a1c07088372452189c9198db9245a3872919c07100b606dc90d923184661dc4917c85b0ef548b673380e11c7620dc91491f38c4e1b4436791f2a45301c490a86cf0da244ec8c48dc91c2e3a0c0c581b708f2475c06280bd016e39fc69e91a51acd1e4e3c987729267069c1b54837a42a4624143922908ee189c32c88370dfe1dcc4998e1d2457016c90d49338da21b3c4998ceb243614ac6dc522984aa094c1288071242a1b3c368913b23120a1c6b38dc91c2e37ec741805b2436013423c818b0ee21dcc37d86ff0e9a1cb441b80a90cb2031411592291cfd48562449214a45301d436786d1227646246e4828708fa024490a814f1d0611e40c580a9026a03040658de322fe362a913c59b0355489639488590e39487636986cf00f20a7c125921d2395488e05b82590561488603a80430121466e03586d7008601140bd473388f6466a383c0a90e0e1cca90fc72d0151487603a86d30d9e0a7c12582670439486e0db81f2a33701d436886cf2335486602191c8a42f1b4c3488685061e0dac1a852158da2462a909c025049d48468e98dd8a41f069c2be520d8a060472905c04900d5482636886cf08ee44ec71f52078b3606ba8c4c0772311038673386d3054603848e5920706ae080c71d8d6104aa1b3c55f8ac30caa2b2a004c07104aa02dc004520781c2472c8ce8e28a40b44ec6e4520380be000c08752018c4e395a8ffc083055a47f638f91fb90b61e3a8fcc07b08f602c28fbc6d30d9e2cdc541822b173147be426873ca3d71b3c6138c210caa30728efc73d0f27213439640e1854647ac03a91df1cce1b4c1a9835701620d641b5830323a6038412891ee8e0b1c143c951efa3de12248fad1f51b9a063c6ca51f5830e062c6d751ef8da21b3c8f78dbd1c4a44ec2448e3f1c8e189c8f9c52b19d547be8f8846d001211f410591ee80130a1c36886cf055a461c3c6800900b21bdc6cf8779227608cc3138daaa3e301bc0388dbaa3df031405e8d4081c306e402680750daa1a44347868d0cfa02548bf82f101c207bc892820d073a17728f5c2a300ea477c73386d306a60d5c1ac830306d602c48e991eb1c52369471d8dc1051a061c037846d00b2461c06291ed88fa396a8f5ce3b23d347a46fb517f80ea05b48bf51e984a638a28f3c8590e71479602c80330176048c8f1c05f230702a48c18710a3c320e43a851df8da61b3c0e0824ea3bb0bdc1ac9134a3b70a6436982bf06a5476623680b0a3af0a0c02d86d30152461c39683590dfe0d443b982f703e147560c3810ea3a7058c8db51d188fa3a3a89ac2ad226a07c28e7c8590edd473642d874ca3971b5436986cf04f209f403c829f0376093a8e4c3f700d5471e36886cf227547163a691c390b61caa8e0c5910af946fe36991bd85320d8c1a951bb8ebe06828dcc19f0152460c3af51b78da61b448dac077029146ce1ab829906d546c637b871100bd46be0678116a35b07c48d5c73f10721dd28d4c10f00be469e39c88590e211cd642d8734a34b010c89051a3887210528d0c85f1081467e23e80b0a33b1b4c367919180f246428cdc44d0865466624480b0a32f1d040db81f1232b1c143bb517b8da21b3c8bd51938eee02a43828730a3131b4c3689188a3230a7c125518f80ee46228c6c1b703e1462e27f8580a313035c0a65187855a4616054878d230721643945181842e0daa8bfc04b012145f636886cf08ea45ee89d8e88a2f31a1433e861d0d9945de56491758dd22b2a8b9c1e505dd45c636986d10f5301dc0a6470f8e1e1ea28b4d1690f5545be09781588f3321743cc516d8d4245b2277c6b109dd45b616682f0a2d706fc01547a390be1e8a409c7ef10ba204a8b4c85f0f2d459e25a84d8a2cb043417d4845908a19e23f8c7570e8f214c3f84709821a14bc40287090ff613c2386c70d0e8d1ec640588150f61200e3f687fd90be200a385c7fd0a5a1c2c40351638fda1fe642f87f8a2c31b4c194832b05b609228afc2e522bb1e7c38687f509b1456e2df8698a2b30b948abc7570f37214c3cd5155897214ba2dfc025004e16fa8a9c6b522a30434278514f8d1a19fc87e514d853e091a8a5c29d0491452625984d6a28f006401383b2a28b06f40dd832ca2870ca4196807903760a7c124513d891244f28a0c549035544fe2a581aaa21f0dec887513d89f615e289dc07b09060dec21b42ef8d420bba89ccc7d191218146405137856244d63b7913390b21e32196c6d3065944c624485070af144be1e886bd079d44b641c873ea2570f44894c5ed0be61a62893c2cf05dd4496056802a837f06f40df8698a247120c1e75121880e01aa88fc0d509a544762a58466a237100403551198a52164c8855117819e040288ac54b08d5444e23f84aca2231b3c3698beaa21f01ec241842ea21b166436f510b9a7a14ac6a1510988fa0f9c883c37307a1440623e91008b27164c23f857ca20b11f41f983d0a2070ff4035510187e612b20edc1ed03b600aa87fc68f0d0243f62a986dea1f70704123462d881e18b240cc85d103143e62a586dea1ef103c29950f5894602c2879c0df028d43c626284c7005543be0e0829d040d43b62ab84b90a59) (ReplayFast.packedGroup 6 0x36f2540c6910d0a462449c925d061d0b2e16586cf15020afc5614a8185962a0437dd2770df52a0694386cf1502370c8f583331a3947ae9438a811b864a2415f8b4b05721a4434291eb04060c2a8f5c6cf0cca47ac6e852898d9e2b0a5a5c6cf16960cc419d8c2296971b3c5ce833316952a068c492870d221a14367830d25120afc5638a810676393a944c6cf18421a44342830d250e1b3c727833306622e72943c6910d0a1b3c369911115160afc15c8bb10df637048c4830d166a0cdc7275281a4ca18023d5c84d0ee64632165c2cb0f5549d619b8b348f571b3c3698be8867b179c33142cb8d221a1436782cb0f56217c3cb833d24ee37048c48939061e080c940867d0d1a1b5436782090422177c93a91f70396342a942c0752507122c05852818cca00228fbc2c705c50cf6940833d1b8609446e291f71c554a0619e82f71272393a93cce6b08ee39ca6e2c0770d9e1b4c6e249398da649dc1ab433d84a21b3c3699283067a0bdc19d893924f236ec1268025038236e417c81171b2949e6367893904a21b4c7148dc5849a2b4e0129170867b4a0c19782510d221a1436786d315a60ccc19e807723120c345a58365057a092c714433d84a21b3c3698dbb067a01e43ea4ad3a5060cbc12886cf0da624e494091891b760cf43eac1b104990b2e93c832f25060c7c16582c9058e0cf48c480770cfa1b4434886850d9e1b4c1868ad305e203440a6433d84a21b4436786d31b7601e4126824b003600a40dd81c1015e09fc14a82a1086e36dc6dc8dbd1ba2372412c805b03e201cc23b8d4f0eee025440784390e621f5420b836f1b8a115c6e580c501520cf468e52839b824a0c19d86cf1a394a0e19791f7a31209443488685061a47da940c6910d0a1b3c1868b9ca4f30c741639278a4ff45fc1b54195818602a40ca8494a4f701dc36886d324f549f603b86d10da600bc0188d631b0e49ee0688167029549e693a8dc0a4ef0a9c14c8008a4eb496433e86910d9e0bc458e525ba3121a4434286cf0da60aac00482a706ae496c187527385920cec18e4d49824604846ba91d31a9149c636782a724df1204334526d9b76189c6e4510ba21634a2935c48d0cd149a6155800924cf0a9c3679265891619a2931c6cf0cd1498624080b0a4bf179c332525d80120a9c36786d306ae496e10186649bf711d46fd525981a245c26bccd79023e366a92bcde3030236aa8fdc2c723f50abe1578d9502fe365a92acdd702fe06046dd91891b3d494e11991c38152470c3bd524590b21de26aad2451aaa356a928c6d10d9e44ec71651d780f20a7c36986cf0496093c12881b123ad493e0548793231949364268772a497367c6be8d31249304840875247817a02dc691524584b209546f852438ec648fe4268714a47b1b44367913b1a79446602d9118a477189c70b52398246067a91ac0590152477c08940098da21b3c89d8008a42f031405440098012395a8fdc2e322d20c728c2c85f0f551bee36983528def030405e8d2a855f06040c38db482671dec8fd82b080130abc6d280e1055e485c1fc80af0da61a14348830f06a200240c3818f0da2370437b8e5e80130384157921707f20a7c05586d30d0a1a44187835106b24614733847700e638ec14386d11c5200246b091d31b82033409985931cbe14ac37d80bd234a34da37dc1b700b6475c054825104a61cac6fb86fb009a1d34048814f026d04ce73380e1055e0fe414f8e290c4e461423b80731c760a1c72d80c5026535561298d54a4530114035520f8d9e2e628c2c0e11c214466018805e8def483c8db43f98da61a44342830f06ad0abe07086d30d9e0fe407086d10d9e0abc37b8dfba276385a41bc85b0e3d1bfe8c282b08def399c0709189106e0abc88c923523e238ec14386d30da21b3c02d85e9227648549148e871d06094c23c818b1bf6086469e80bd01521ca439686f70dfe1e343b9923b231904ce0db805b0da61b443678ceb17d248fc09986f701521e3439682b50dfe0d643b9835123e70bdc8c651198da21b3c90242afa46a462473386d10d9e189c15792151b9a33ac68e85650a06332a157ce67246a038415786270da21b3c91c92151c390abe73392350c4e11dc206918923e238ec14386cf00b606dc8f982af223248f491f86f70f1a0ad4920c6ed1a3948fe3948779015204cc11b523d8da21b3c675511984a2462436886cf0182031405e80b7247a48dc88c8ceaa46f48547455119a46e446291ed2151add446688c8d2a855f06dc02d8627050e1b4c11987790ef61bdc37d878d0ee2463417b835106b20aba8d0c6792342205a8f9ce6723e648d291cc52b19df1b846775235a31247c441b8e671c760a1c07086d30da21b3c7058dbb00b644ec90a92391c5a38cc23b818b0a5602a4394872b0e5a1bdc37d86ff0f1a1f443b9923503e248ee17b835106b20ad291ac6cf0da244ec71684770026106c32a8cf2a43b01340484837a312399c71d828701c21b44367913b242a20dc90e8e0b1c6636ec716847900e648e402d92151c661b4c0c592350152461c39683590dfe0d443b982f703e948e606280bd016e38bc69891a51ab548d690a8e330a56062c039805b2312094491a80a9018a02f405b8e2f1a62356c91bd22107e6466a91ac25100e6016c369872b0e5a1bec37f874d0fa21dcc0fa81f305ee)) (q (ReplayFast.packedGroup 6 0x1b5c36886d5270e1b9c2b68491082a31d492892b708cd4e1e7418e33082a4adc21e8d6ea6ff015c994848b08da01bc0c492e7015239f4395885b0e9a1cbc41c880d270e4c041ec872d109a1dcc1b68011002604ec18b937f09da0f4c2f381f2a6ff062423680af015a1b3c36993390ade36bc719824f0a064dfa73ec72b10b61dec3a6818900de45ec96c92f71cf94e1e0c4846d1c3a4e1471153018d9e1b4489d872f10722034395885b0fa206242369329270639f498093858dce16142b65301831211b405780ad265201bc9804e7d8e56216c3e8874d031211b4056932900de45ec96c8415062e10e421d843d027239f46b8814f009e024a980d3011d06106c719456f8dce15ba9c1c72910b21c449a753819ac64adc715537f804a04629bec6910d0a0c2c08e537b88fe02c29bcc0cd25fd4dde3689344a6eb1b442c086910d0a1b4c14c835709fe0c3a9b9c0a923be04429b8c6cf26454dbe3688e6d0b26377a9b6c12b0da605fc1578ddf26d70c0c1ab53698da2164c8df8e6ca6cf1b44367843780f610da6ecc6d11bb2164c72153658da24d8c2c98dd7256e35429b1cd6b256e38ba9b0ce37256e35c29a1c6cf08e64d0c8bd535f87ba12529aec07b26b70a5c05853598d9e4d0a9abc29724c54d569a88662a6a748dc6d6535180ae4c7a99cc18900de4ce29a7c057000e018a9a6c47f091a3a3a994d32926971b449a4c489267d4d1e149806f03121b4470592150912367c2c080cd05f213b491a53458b1e15f296cc72d109a1dcc71b80791436388c19792e700ae1b3c36992d9052a06cc12781f1004a0bdc17c81171b654d0e1528668a6831b44246933f89f6160299ec285051e383299dc48d256b1b3c95a5339819a0be491a52b7852a4ada994d3291cbd493e03780570da60a648df83571bce0bdc0bf924e8edf01bc02b86cf0da601e450d829f233a3874127835706a6094414881b105ee0d640f887770ede203c42c87310f1a02a4156817f1c8e46fc6f35337846e003c09a53298d9e1b4489d9328a66b00bc0434e3f817602f471f8de2a66748fc3be533180ae1b3c998530180ae1b3c3698a1b049e38740dd828f2602380a6aec0bd01663572998c33d232538fe8df8e3ea65f01e4058532d88da19a2995c48124c54ca62958e56a64b3a2c037846f26524c9471953299d1611bc03786cf0da601e412591d7057e391a993c4870cd14c96144924ea6470a9c3345321854e02c298fc5e723254c76367931b854219a2980c0a900664c0298cc59b09594c5e737931599de39aa739cdb31ce6033418b813aa627369c6d592f708354b4e37392d2a5f30c5c36786d325f14c466d7852b1b554c3e74a852b22f54c3692884771c6d4c1e9669306a6171b443678e6f227614ac7355309a4a214ac71953079c560a3473953058dce0d12981c0a926031ca442c871100c54bfe02b812302214bf6540926d1ba1106e313841aa59b0a2c96652fba47e1f9297cc6270dc62faa97bc28b062e0044009813b082608da97ac12325294bce091929ca5e31ca405452efa5ae0a1471552ed8da21b3c23a9204a5d71b44367847525d344ec73552e7a5ce0a441498e12a5cf388c1478e72a5cb44ec74152e38c4e2f6a8c9d19303e533be3138ceea5931b44367847725914b1e96380a890bb189c715484390ba210c33c52cb8da21b4c9658331066e2f7a5a2c6d10da62d14607833b17554b7602b92dca5c30c5c19f52dfa47e1e42033c05700cd4b76019805ea5b7048c05d828323514b6671b92a71c1146c602b91b0a5af0a2c1408e3ca5ab1bcc0d052d38c4e3a0a968c02f0062356493d8d7aa59f015c01a83df00c137ee36886cf1bf54b361498e36a407161c24d51a980ae45f4407877703e2003c00291a8a2fb015c38c874124051e4e23c917c83eb1e4c0fa52cb8da21b4c5c3833316594b2689d8de2a58f1cbc3dbc8390f6d4b166eb92a71ba546c68d88728a58738f417c8da0a5831b4c95fc29906ad2ec6066818700e20c5c17c8135253a47bc3a74b4b96962ec295ec80f0f014ae695c8dd0a54f06ec95352bb89fe046295cc3171c6d4ace0c4806f25651f1642687c4a56f01d436786d304c6092a95ac29b0cd14ace19f81350f724ac64078752a55f489405452ad8e5602a28e2c3170152471409a52ab9c4a0c5c71e52a980f2286a953c6cf0da601e4130824ca54b490c0cf52a38dd2343a940c68d0d0a1b3c94052a18242361294fd23f0e414a76066810ea53712e42ab852ea53345c4068817ca52f0a541274a1b8d9e1b4c50d47ad90ba1eb294ac057017606040cf810f1ae747bc3b14d4990721dfa0a4c0770da21b4c0a486d722e203440be807d231235246b981251b2d4a4e3f587bd0e4d4a463c0880f0e492bfe03a826d243929468df8dbc8e0f1c1c3f54a1b83820a74127497d92ba25f457f80e7143525764ae80e501d229424aec9cd01d62572947c80f0e054a3600c804302fa052a402c85d10094a2e1f884a8a5131cc405452879b8646246d351cba37e472a93acda523d746246e047ef90ba1fba899c2c705c94446163831c95030b2c5408dc11c9e462488891330d221a1418651118d221a141868b4b86b21b3c3698b4b24ea4442899c36523d51de63bc9133055947ae36786d323d549760db9231a46246328f5cb4b17612a061658a8124d2) (ReplayFast.packedGroup 6 0x1b4c9ba8e671cd633ac37f862704a2092c7155375a6524b1424480af015a1b3c3699375049e092c0d88251271a388c9c9d36d1c394e36037805701521cb442687732652461c0f882f725954dd6962932902561b4436992e326da4ae695c8bdca6db1b449c753578ada4b1499486d11c7a392c9ab92f326d31b4499f465d8dce19729abc56d26521b4424492f3a71e391a962d267258a4b662459358a58b1b4424592c5231706240c3918aa58b4b14245806f0d9e4b64709931d05064a5471552d9a58a0a1499486d10da64b6424586cf0cc619a4150833d0bde0f8471a52c58ada01bc3678e3d0312122c98e93591c4a383499e9295836e4d5219ec06f0d9e382c19e938c9cfb39ac3138cea9acf1b443678cf319d61954674456da6521b44367856d052e359c23692631cce02c449186571239359e2b682971cfa359c0c4936d237e4da43b74d679cfa15b414b92a9265201bc09580570dae1b4436786d3258a46fc1a9835706b20bdc181935724c6399c94a828d01521cb4426873d25e647e40588075123a05e431388971bc6054c6b352959bae367c09180cd01624a5403a81531ab54d5e0378057262e474414680a90e5a213439e847d25e7015c6f292f31b594b1673e856d052e4aa4994938324c64dd49ab92c527114dd67368e6723f24dd405852c58da21b4c96253898da238dc71593878dce248c05853838912122c98b91d10ed24b8c9bcc6d10da60c5c3738bdea3a3122c8e8531788fa38ba962c31711aa02c2745c48d09023a2a73ec56d052e1b4473e92c50312061c9b691bf23171dbc8c58da6a58b4c5c2b682970da60d5c18182f7237e39f495486cf258a47b298bce7d0ada4c5c9ac9357269639ba9bac85d1cd54d5e954932926964b8e36886cf0da638cc74a913b062e4b8c74153178ada4aa499486d10d9e4c5c9ab8e2b1cce44ec98a53579cfa15b414b92a9265204ac36886d30162235449186e725714c5e73e93570ad94c0621e88ee9cfb15b414b92a90da639f419791bf06ae4db417b83030916399c962c06f00ae38a414680a90e5a213439e8da5253a048c6ee4d739ae6069273ece7d09121dba73ec56d2552122c99486d10d9e39f47158e672276122498b4e7d8ada4aa4245930700de015c054872f1072203499486d10da639f49c292c525b30c5c5ee52c5891238ca3b7c189031639ba2b6c6910d0a1b4c2b6829906ae0c3c3b7846d258a4ad414c8e670f2611dc91b91f9242a3a0a962c46d26ea4e2a3b7c56d26521dbc9628e6705321b44367913b1cae02c403c891d0c4e38a2962c29924c547b63348e668edf1dbc8f6524f800a017a3b7c56d237e1dbc9a592d28edf15b42458e671c224d2c148806f00ae02a4396884d0ee64b1424782990da60d5c17b91bf0dae167496c924f0ede38ca962c2990da60d5c17b91bf00ae07c48c681b325894b66037805705224ca436886cf0b0e337c66c865503eb07d405452d3831605fc6f34cef851246322b6c6d10d9e15b4677846d256a49e689d927899df4c042b68e6d00de015c3688cef1cde4dbc23f817f256a160497384ed01521cb490a884d1b4e1cf49bc4cef8ada4ca436886cf25a64ad4733913b1cd62174058829519dd217636886cf00f2217448e52d3a60215b43b4c47d1cd915b6368856d08da4cfc36886cf0ed21e4c74a847725c91da623692b48adb4d2c99486d10da61da495a9389031201bc02b93010ed24ad497380a90e5e20e440693290da21b3c369913b25b215b418b8bdb25a62f7a2b6c56d25ef4d3c719456d83124ca436886e7124615b42c180b1052a38bc97b83d909594bde99486d107de312a96cc18900de015c054872b10b61f443bd874d26521b4436992d922f60c5c0db92f7082a235409c8231087202040a78251012e35c23b4c18926024ca403780570da21b3c36980ad015e122c97380a90e52216438e87110ed211f47458e8f0dce2f7c18b8e2f26c64a9c127824b005e37fc00d80250362094496e81cd01060b84072814f01fe363a9bfc6e517bd497e367925ea63f216c3e85301a6021b4498f933ea69f01e49c3443380f610ca98fc48926034ca403780570da21b3c980938b270639bc709818b227639ac95a92e71cce02a4394872b10b2216c38887d126fe0db4009934f07b24c7a9c5c6d10d9e11c423792e4a7074c0499486d10da64ad497393832713387471186e717be248c18b8e0b270f0a5405853838d9e1b4489d806f0312015c054872b10b61f4499486d327064e1c9c4831717be4e2c0c4806f26521cac42d874d062e04ec0638e732723140c08c53898e5e20e4406872b10b61f440c4932900de4e2496c538787b201bc0c4805706da004c98fd31f07a14e0e395885b0e9a1ca442c871103124ca4037805727064e1c18b813b0006018a9c5c41b27154e1e36786d122761cac42d87d1265201bc96c9387271f1b9c679538d80ae02a439488590e22018c0029192a6034ca403780570da21b3c05680af08da4c04737818b2276122c73592e71cce02a4394872b10b2216c38e87d126fe001c9c68cef99de38aa9c6c6cf0da64adc1258d6304a210f4043537f88361054715843d256e358a980c46d265201bc02b86d10d9e1b4c0c4848b25ce02a4395872f10b620e43e8880d22764c0473e937f27120c5c20d8bdf27171b9c7415389891e))) (q (q (ReplayFast.packedGroup 6 0x164c3728e948ad34ca415480bd017e0cf405d86d10ad2376471e92f31c9515a699482a9017a02cc05f833d083602ec9b293810ad24aa414b8e3308fa4e222b4c2a9016602ec05f9365067a4d8499486d10d221a142b492f70dce248c05882bd0616286a2b4d329055202f405980bf067a11f420dc6d10d9e1b4c7218e6d1d1e4d8c18b8bdb0c4e1da219ec2a9017a4ca436886d30836120495a833d1aba38f403a831701620a947068569165a483496145698836120495a82a91aba01d405882a51bdd106e15480bf016602f47218d6b05364a12154c56d0836002420d82a908da4dc220dc2a90ada4ca436886cf0da6106c2b487930ade1f445a2831717b62f7c32b8e950b260da46f5835b17552d1615485690da21b3c93c4569855215a43eac2a50d9e4cb22b4c2a908da1b442b492eb267e39ba2b4c7d50ada4ca436886910d0a2d142b486d30da24ca420d83171c3a37bc59682f9241a36ba6f7c6910d0a0c2a5eac14f035115a620d83170da64ca43688bdf055215a45ea856d1bde0d9450d4def8d221a1428183128fab106c154846d0faa4ca436886910d0a1b3c3698e6d26b20c5c70c913b1cfe11d49a9923705f20c4c5964b458b2648541b4831314374b2c5a2441b855211b42b693290da21a4434286cf08361e4c2b787d110ba11dc9868079143635642c98369259244ec90a83131cd60d6c5a24d598da21b3c972485d8da24d1474a47d185521f5436886cf1d1e11dc3b4d13b1cfd15be9048e4a88370aa420d925108ea4d04719441b88da4c7219ece2505424cba154c56d0552002436782a9054e1f5419e926f25b2386219ece7d067a0a0415486d3054e0d5c17b87d500de015c367918d0eee203c39880a903163a2c334433d9cfa1f5415482a724e21b4c1ab82f706a60d6402b86cf1c5e01e450d919d049e386412881b1050644d2154ce7d0faa15b4994806f00ae1b443678def05524aa497780a90e56216c3a6877b0fa20cf42b787691cce44ec735885d0c4e106c20c8011002610e409b8233029e094412a80971ac51da69778def00de1b44369831711aa04ec09c800f019603340a7823104a2095412991c70ed24c4c9bc921525c51da66c98d711ab238222b7c33d0faa37bc03780571cfa15b415492a925de02a43978839101a4ca43688e371c564e0c2b78581271e4b8a2b7ce37265213b427d856f25c50cf63ea8def00de015c73e856d05524aa497780a90e56216c3bd874d0ed237fc19e8e6c9bff0a943ea932900de1b44369831711aa04ec09c800f0196053c118825104aa094c9958d8f1ad637fc6acc05101211da69548e2f067b12049ac42a98faa37bc73e932900de015c36886cf067a4b9c05487290e561cb442c885b109a1e343a687d10ee60aa43b48e6d1c26399c89d8e6b2436106c2f3836f221239a23b4d32925ce1b4436786d3062e2f6c8e387692476388a3b4c7d51bde01bc99483170276031c36986d117be015c8c6921b05ee4a5408b8e7285531f546f7806f00ae0cf497380a90e5e20e4406872b10b61f4439488590e224ca436886cf055239b43b48e13227639ac6ac91091cd200d41b78063082a0f6421c83d5094e13b427d85830ad639ba6acc0a90e56216c3e8868d0d0a179c300919307e2468a154c33d26520aa4711934b27250aa63ea8def00de015c19e92e701521ca442c878d1cfa4ca436882a900f2356490e80af0bce45ec67992958da21b3c3698655272a2f6a8bdce7d00de015c054872910b21c448bd937500c60f649c283d485530cf43ea856d26521b441548e3727064d1c9c392e2a43b01e4054872910b21e3436786d303ea464c17b81b12596093412882ac9ab301e473e86cf0da635628c5c24d0dff094437f4d59849e462c125433d8faa37bc2b6806f0d9e122c19e92d71ab24a547094d5980de015c054872b10b61dec3a6848b1cfa4ca436886d3062e235409d8139001e053c118825104aa094c9988d58867b122c19e931d1c550cf695587d51bde122c73e8285263a4944705833d07b201bc02b80a90e56216c3e8848b26521b3c3319351234712a400991a29bdf06240bf936f0edd35666ac921d1bdd4aae73e87d50d9e1b4c70c8e2f1cda0a3c03c82a1049e092c0c4918b836209449c64e7d8ada39f40048e7d0faa15b49388e429cfb1f542b68e431cfa11f471e8e4b26524da49b68e469cfb1f542b68e43090238f499486d10da64c749b492ab26fe391a3eac7d508da11cc237917b26864dc4239846f22f64e2c23693290da21a4434286cf0da619a41509251227648547358e17062636ac18b82f916591f562b692c500124b1499486d1260e1f549548e7d23164db499f92e2a3174b143ea92a9265239f409586d10da64ae23ead3070da2462c96292e726ae4ca403780570d9e1b4c9cb8e671c2639f46b380790bce1bfc8c982510fa94e5e96292e700de015c054872910b21e349ab93290da21b4c6798bdd272b0ccc15a538589da140c99c8db2a6eb01bc02b80a90e56216c3e8874d265200b40038003000a00bc20a8137271a35c421c814f04a20262983d2c526524dd495493071cfa06249c24e7d8da21b3c7338e2b227639f29c2c06f00ae02a43978839101a4aa4962932902561b44369848925c64e1495c537589121dbc36786d126524b149ab913b25ce02bc056806f00ae) (ReplayFast.packedGroup 6 0x15be20d82a90d221a14369829906ae47ac187441b8da21b3c2b792e9055215bc9438dc30da21b4c03b814d01a2361c090841b17be49f454080730cba384c9548e2b0ed2189c73387d50dfe063c737878d891a4d6237fc05723c5197603982a90ade4a1c6e186d10da601dc0a680d11b0e04848db814f08362f7c93e91190e26216c38f865d031e06047378ddf26de474c6b1843d0109197620d856f1c7a0aa49438dc30da21b4c03b814d01a2361c0908bdf22321c4442c87390e520a0c03980c700ae02a4088846d08ea13b42c08e6e8adf1b3c368913b05522a0432e86ff25522eac8c48dd90cba1bfc9548bab0da21b4c03b814d01a2106c5ef9189259a015c2b78dab1b1638b4018812100e246c4054846d0f264cfc741456f8cba1bfc9548bab0da21b4c03b814d01a2106c5ef9189259a015c039856f015211b423a8477267e3a522b7c2a915024aa46b580570e522164388878d0c4e15bc6be478d8e52216438880570ade364a37fc2a90da21bfc9a4833c8dff106c32e92e70f1a1b443698077029a03445ef91891c321974973841b0f1a01dc8c48bdf0da21b4c0a68025018e03446ae8d910dfe11d423b846f10ba3a3a37fcdc500e61b443698077029a03440638bdf2312015c054872d109a1cf46a8807300ae1bfa6a8c0571b4236046a88e0c9b231b443698077029a034406391891bfe37923c6c2a91ba22eac6de8dc91b7201cc23b878d031a0cf490a8d948f1b02f403c82a900ae1b3c36980a90e521cb442c884d0f1a1dcc6c88d9505f207c40d8918a9b2302f403c86cf0da64e44012824d04a20ac26bdc35b033d35ae6b58db29abb1b3c36980af049e378a32ec48b26b2122c20d8e252312357420d848b1c4a01dc8c48bdf0da21b4c0a680d124c60a84063933d00ae36442c084ed1bde382c6ce8d7b1c2e01c409081110e721cfc42c88390e221cbc32e80a89bdf122c367866309161b446c8858109da106c712807723122f7c369814d01a2498c15080c7267a015c2f38def243601c40db877726a2203c38c87410cba36ac17c81128cbb1a44342831308360aa454086d108de104432e8a1b0b260da26c8c41b0916389403b918917be1b44369814d01a2498c150933d00ae364470592d11b3a35ec70e8071024237ec8f14d918836122c712807723122f7c36886d3029a034493182a1267a37bc7178d911c1138be36786629b2306dc03880570bce4d4490d84750eee36bc6c8880f05f204848be4def9afa37bc6cf4e25a67a0aa43688dc91b724cfc154931d1b7606dc0398dbd017a1b3c19e8dcd25da4d5270cce171c1336ac6c58def85f204848d44d5d85521b440c68183067a47046cb4bdf817602f49088d5c8ed34b5c9778e248cbb195c70c8dad1b1e048488c441b85522a0436886cf0ed21974733841b0c4e4ba220dc65d08360a54715465d8ed219745ef92a9052e1f449ae8baa97bf1b44367913b0ed24b9c32e86d10d221a146f791890fa20c4c99f8bde9bcb015c6d98e371c46063417c91971bc92f7e14a918905520cf45ef8dff1ab2385c6d586e705f22e826ffc6d10da601dc0a680d1018e46241548a8100ae01cc23b86271c1635f46cf812105f2043c39f88390e5e02a405d80b31bae474c6ad4bdf85520cf436886d300ee053406880c72312015c71b8e951bca01c43c9873f10721cbc5ef80a89bdf4d3c5d54bdf817602cc5ef4bab85524bf232ec2a915021b44367865d17564aa48e893170c4e44ec23e8e7e9bd7367c97a8dd697570aa432e8bab067a02bc05687690da21b3c36992e71b6e46240a68025018e0344127913b1bc611f432b4db788fa372a5d5c0af015a0aa454086d10d9e1b4c23f934d090a372c73f814d0c4e00941278e2e8cbb02bc056876905521b443698489067a37ac95492cd1b6e46240a6802501a22eac2f392a9259a0aa419e80bf08da2a0402b85f5078637bc03880a90e521cc442c880f0e2220ec6ff86270cba35626ffc0bf00ae36cc6c98e99006204841f080609bdf38dc7198e350dce0f8462f4deb8552122419e876925ce02fc05780ad0da21b3c3698db72312053401280c701a2093c89d8de388da0aa454080571bc601c4054872d109a1cf46f286271c2e36ac6a88d8a9bcb015c6d98d931aa2388a6f1c46d015e02b402b805d0ad2382c6cf807305f202a48ef924a9b6f02fc23680af015a0aa454080570da21b3c3698dd1227649b46e492a7256e092c0398db71a9e09440548033087a48940434dd9831a36cc6d58d6b8c4e367a6a8c2f924912f7e6f591d31ae12f6e36b86d10daa01dc03a807b1a9e119c9808dc897571a44342830d040d2d161478e0a8fa301dc05847698d9e0a6c9324657855202ec05980bf1bca35ac8e98dca8adf00c4090805e8adb120495a441b85521b4436786d31b8638ac03b841a8ad30aa436886cf0da63724716841ba426053219ec18d032236bc8c48dcc85530aa405e80bf067a106c6ae8e4300ea0024153926088370cf415480bf016602ec14c91bf1bca354403a919e867b15a499482a9017a02cc05f833d083602ec36886cf0ada4dbc6b18e671cde1ccc98a456d8ad208a499482a9017a02cc05f833d083602ec36886cf0da60c5c5ed913b0ada4de431392e30b26378a2b6c6d105521b4c9948569062e02ec05f833d017a02cc20d8bdf1bd6)) (q (ReplayFast.packedGroup 6 0x11403b86d70da21b4c9464195943635ac207823105f2382c3138e2281c30d9c19e91890d221a1418980e11cae1a3434881c7143646243c6812b150201dc36b86d500e61044209840f1c5236940c688d70462119c230927b008638440db918d0eee203c39887030fd2294403583d9072e00ac0638015032a35d401e8dd2832b065472d4a518e621d04054810f019235d40618d8e814b1b3c0524a2d881e369446b82309447103c11848d785f23842118c231167d1e3602c805b1b391cb60958a81231201dc04e86cf0da634bc69e8d2b1a4e0a3c0c182f90292351c3138d3106bb0a54569824e829301cc02d809d0d9e1b4c14d856d1a82052423780a90e5a21343b9835d03ee06c40db824f1a610d7614d925e867b3704727835d25521a4434286d511ae288c468820b06ca09dc72b8a2d0f1a4854186833d1ccd28b618b86d10da638ec72f852b1512094c6fb4a2386ba4aa471448d786ba083c468c09d1a6d232e66f86ed181523168e1823691870124881435d9c9e01fc348868506ca38ec185835d0da62ecc613833b169908c6118833316d50cf636786d3062e0cf2460c259016e461a3eac6271d2907ce02d81f28f6b1864035479385424a0a3bac0c508e202a23b7c72f01511cfe23792168adf143c0354569808601d436b86d5244202548cd840108c1106e7478d711d3210f489c433d8c4e2d2a154c05b176108c636886cf0da62cd4596840f164d01fe04e86d70daa01fc03c92b7052a15a41188dc31b9234a46dc8dd11a9e02c49a5919f043615bc6db8dcd08ce373c21e86e70bd2320a118c569013a08c469c8e67269615bc9858d66846301bc2b486d300fe1b3c03c82950496094495b92a704521a4434281892696467c19e82a9062615bc10d82311d0e385c7448d590bd21b9c68b42318daa1b5c233841b0e7e195c1188d668caf195c907865517411cfe71182f90e7d15be34686850add1cfe3688e8f26c24c3c21e8b5e867b027419e8d3c855301fc03c86d30d9e0a54154824e867b02746a384771a5e016c19e46578da21b3c5c18b93081e2d922b4c07f09161b3c14a866888371b5436b84670da21b4c9888dad1a9a10f45e18c7506762d7a154c0250d221a14154433d813a34bc6a08d2d1a460a3c01c843d01720abe957808680ff01fc15792fd0312061c3b792151b4d0abe1578dc326760cf2157d33b0edd01fe8f882af08364bf42b48e4f0d221a1418980e10da21b3c369831700fe385c6d58e8900b606dc06682f916762cd437386551d0607dc24485810eee13b44078741022501fe34886850626038403f865705f24be46d942318a564c4417c8e1c80ff0c5c36886cf0da623044618b2d166a10442958d6b0c4e104c0668e231d2a12240db858109da4ce4089873f0e7a20e442687010efe1d3c00a8231026a00b403f8251029e02446b8465d94460cdc5164657a5f2388a2b4c41b25fa1a4434282af0626038404e86d11a6238ac7058d9f1c6e016c06682f90ad212242c084ed02261cfc41c8775042a37c40d981f08adf086c30045698da238cc98486e7170d106e3488685055e0c4c36b86d5053615b42b48a811b8637246dc8d951b960be424580b100ea106c5ed4569855e15a4245934b0ada0a6c348868506261b5c36886d5016201d4233856f1cd64c2c73693011ac515be36886cf0da60c5c46188d511ae2344988840f05f2385a2b4c56d05361a4434283130dae1b4436a86cf1c5638b47058d9f05f2122c05880751196232420dc467081e23121fcc58719b10c0e15e80b0855f140c9be42a98616045a117c7ab0f69052604e8d2b01863502070c0e105160a2470940e1968a38aa052d2810cc90276369841b02920274151835306ae0d6417b830301c208bc8df82af014a12143e8422f845e038620d83f924b6027420d82a901c20fe403b82a30da60d5c058848d060605246d0818f1c8d0aa61fc841b013a1b4c151835706060bdc1a98359255246fc3e882a9014a123473343f98836027436982a306ae0c0c954814923ea1e345d5409d8ade0274117c41b0012106c36782a7264d027604e856f083608bc00442a982920aa454092550c4e495a117c41b23120a9c1fc40a58da21b4c03b814d018e46dc0a791890292029497a818f1bcd02966cb81851b5d02762b78149013a029420d82a900ae1b3c3698db91b7a08bc03c919d053e093c128835306ae06c48ee422f88361b3c5d582a724c905268e3841b05522a0436886d30cba4aa4151835306ae0d6417b83030292195c71f87d500ee46dc0a68bdf029e031c8df856d1bd6189c73341498836197436982a306ae0c0c954856902920384933841a82931b44369879300ee053406391b7029e106c1ab82f706a60d641548a81237e05246f5822f13311e4e3679265175515a620d865d0da60a8c02b86d10f2601dc0a69259018e02c42368a51015201c4039856894a3106c36982a306ae0bdc02b872d109a1cf452892a1021d294615492748cbb106c34886850cba1f548c48bdf10bb0c3c96047d5817a02ec20d82a914a236d232ec41b0d221a14369865d04fe0d5c3c99189061d1e4e1548dc08cbb106c32e927723120fe420d465d8ade0aa46de8dc91b721974236847508de37349bb8dca8cbb0aa46e480730836015c36980a923ae1cb45d58dbb109a0a9c3b991f306ad) (q (ReplayFast.packedGroup 6 0x15c18b8285253a1ce442c871100ae01c48be880f0f02493c11b433d868248d408985670e820cf41a243418aca158c96383448567015c038874f0ea2213441c873d0efe4a7411a812302420944818917f1f1108c6054814d051e016c1188eb92016401c7dc80bd00e206dc0c692db231a46a47fd8773024221347b6877d22fe09441194231851e016c037856d211507d62c881aa8153106c11881f506b641c48368ec720063cb41428071062e02f40c4802f04aa08d43bd878110b6203c395878f0f661c94041814f02a640c4054908505660d642c942b3850a0aca054c0bd00ae0a1405487750ace420c1a083590b3606b21adc2f906b63ee20fac41b0826106c118806f031207d4838906d1d8e3f2c7968285062e015c05e80cd005e095411a877d0ef61e04426885b101e1cf43d98725253a044c97083450106048c2b28359029e40c484285938b2206b20fac18900de016c14781f51d9a421c7e98f37062e06dc06680b3005e08dc3be877b109a216c37e873d0ee61cac00a811303ee02a41b684ed0bce11b41eb41f5851e016c03781f50adb0c5c0db8569846e1eac3be41f5831214a47e78ec91e624b6c81981f5093f164489e41f5805e427405e8189051e4b6c819805b00de127c2cd909b0eea11c4394933903ea216427685e70e22018c1ec83dd07a60dcc84c449f851e127c99c85670ab22e3224fc5650aae2e3220dd081215a406484a8edd1e8e0a0c03781b7017a0954099c1330465104e801900b1e36401c02d828f00da095492e441186ba08da1fcc4fb0afd0fce2be857f099214f21aecd490ea10d6e037828f05f23f4c7588fcf1e1602f418b81b704aa04cc11b4231a02242c40a6823120ed0cf640787b8845f0a3c02d8189045e4b82118c28f00b60624037908b1fb20c5c066918d02764ac43bb414da0ee038617c8fd8814b00f43488685014a462442e40a5807a0a643698357007a0a643698353029a038401e86850d220c3c19e8231242a2a0414c868d0d0a085410d80a50c02399c1ad852b1acd0d6e70e8e331ade380c748828904ae17a4919433d807a0a6403a80b1067a476c01e433d808601d404a92210ad2127c8cd42318d0a1a4418792150dae00f48df86d305320d4c36a82311b6a37346dd92fd1a9e15b42338dcb0b3a161c21e8bc504560afc54d4231807a46fc369829906a61b3c11880ad067a375c31391ec867b1b5c0bc86d10da60cf4295889711aa054c6ad822b057e22aa19ec0ad0d9e19a41f94231807a46fc14c80b10462375c313848b1ccd0abe3de87d6846300f407082990d0a0bdc3468231043602943008d671ccd08c614c91bf25a61b4c1a9852b1c3a0fcc6b7805b0ada02d499240e18da600f414c835301c2053615f919c81c300f48df829905ee03840a68075269600f404e91bf0532442c8cf809d1a8634ac36b86d10d9e35042ce83f8829b00f48df809d1a5634a414c86d70daa1b3c0bc8d23029a054c885889b26f63504233843d148d038604e8d311a5234ac0bf86cf01c2189c05686691a8d053604e8d2b15021b5c36886cf02f2348c0a98a5e829321643a540e1813a34bc69882890c4e05246a3403d9cae393c118833d236e05848e9807302561a443429189061a2a0407083650b26286c208840f029a4aa43b48da500b206341ad820b1aaa37dc6c28d61007a02dc157435b81c238ea0a6c33d02561a443429189061a2a0407083650462164c36886d300ee053400c91d30dae1b541ae872d2242119a118ce4f067a038420d807302561a443429189061a2a041b28a1b082208c4954820b0ed2104c3b48e3b1bba063402c80c106b647a48c3441380e646246cb8da10dee0d6c32b4231867a1a443429189061a03841b2841b082608648c4812b15021c0c11880770dae19f436886910d1a1b5436991b7029a0094068817d05e2023c0f785dd074601aa209c36923121a44342831300e604ac5408a1b0822104c8c4878d267a1bdc03b86d10da6053406380d10e3e37546e98d7505f206cc01e81f1002a4a3c3bb471f8da21b4c03b814d01a246dc0a7818d267a46243c6871f01820d6c05491870e52094442c8dc50ebe067c08f8d7904a635f238fc78d1c1a36046f992c3036646b416546f7a312365c6d08d9b030603041ad918704a2094c6e28d9e8837027469c8d330b260a1420d459380e646dc0b0814f23a6462404e86d11a66349c9238d231a4a0a1402c818d006e1bdc041871f10b61cac39f80a91a8211d42c98d428def027412882551b8a34c232bd2a90d9e237496c8d6a8837462404e8d330dee349c695818d06b6496469280c9023e02748c48d2700b201cc36891b7029e067c3b18765109a20e439e872f022202a4276846d08ea16046a142cb8192047c08740e1867a04ac07082cb041e0384954809d1a7a34c496c86271a8d0fce3ea8e32832b009c1dc40e1867a462434886850626038472780770da21b4c0a6802511ae00648e9812b1502462446883f30e62448436b86d508ce065472b43f38cfa46248e980770da21b4c0a6868511a2086c366868d042a1b542ef835d00320af4052928100d6395c1f986d70daa119c32b841a91af1b3c36992968e6301dc14d92828e5b288c50d435d91ae3692070ce4f067a01dc36786d306ba0382381ca2d1435038619e872d042a038439691210463) (ReplayFast.packedGroup 6 0x48fc03147418916441a076c0ed1a4d1c5608b8bc50c9611842ec822481db013438a809d036e016c14080711caa1d0432b8f97029e03b2693c05d04391c5605e828104a62d7a076c0cb0e2a00c43888713239e491437a873503e248ac11b85a901da03bc359831923ee12dc691c7010f2d302e83b8d271a46302a693d2191da534960db82530265348e05b8f3c99df116c04a4c83815e0d5a63acf2504aa04ca605cbb104aa3cf25efc2a725052f6e8bf816d04a20d6c3974bd586e60fac1db4bc5804a036417881ee97870e8c325914f0bb92ece50d91ab12b92ec60db8132975705cc36f4b93900221025c3d23f00cd2e0e91f805e96d705fc0a880310e792d961b983b68567048c1594b5f836a00cc119933300bd2d363248278969700e40da8083252208ca5a2c1a9035e15340bd4b3f819e4e4259ac509079d2cb68d3805e964f4ccc0314ad982e21b7a1bccad30dbd0dde1bc83770d312b4e026827308be025254dc7a30f2d2a2613986de94bf1db43be4a2d82aa230242fc283016e00e412c885e862313b41ea40a9a0ee02a417b8311145a422a3a0c04b0e8128b683b8a2d0151294611b922f0f65291e08c86c1061528b685882f7036e0a0c50d8771245e08dc18b90109183032c1a04311a15a402c843828b062e06dc11b877d249a07c2184c3090d160c42118c0c504611cbe140872e90bf01b48ff485b80da230242cc05b2325214e0229120909b06048f2434185160d02425c0bf26bd21262389202908f154c89f48458aa2450241fc6d322850b2e0c082ca907b060497f483b80da4cd241cc2892465018e02b806280bf015c02f406580ae0192030c05700c104d6037813483e3016c0f8408780da021a119c071046504de0378136827701bc09d408380da020a20bc073082d04e6037813883ef016c0fb411380b2044a088c0590221043e02c810e882b01cc20a441980e61062042c06d010908de0388236904f214c422481b90a6206a37ec84d0df9205642688268edb21343b64737909a1cda3e7c85925e11bd642c86f48f7f21643e747a18f7e1e823c5c7bf0f151d763df875c8e931efc3a4480b902a202a400c81510011fd640a87f48fbb20543ee47cd902a1f323adc8150eb50dc641f8370906320fc4184825907e20923edc83f0fb51f2e41f87ca903b20fc40e470190be1c02416c85f1059208e42f88228f7b1ef441e482b8f7a20aa408c7bd10211fae3de87ea8f8f1ef43e3480f901e20ea414c80f1051203641c880c8ecb20e43b246f990b61be23e1c85b0f851dae42d876a8cf3212c33c4841909219e23e0c8470cf11c06420867886e31f041b840158e02005237ec6fd00291be637c80148deb1bd400a473d8176015c39e4a23862e0624145833e9437016c677495d819a01648ea473982fe1ce246ec0792295235e03c914c885f01ec217409980ea026204ac0750129177e34e85de85e71a84179443180f610c221ac07b086918f6367863c849f01e4127424780f2091a124c0790491092e03c824a90bb01e487d424d80f20932194c6d3065114e636885388c831b3c320453b8da214ea29ec6d10a7914de3688536812701d4049409180ea024204bc075012d177634e85dc8bcb1a742f245e18d3a17822f1c69d0bc513ae34f84ea8c7f1b3c31f46438d9e190a31dc6cf0c750bc635082f085eb1a8417a46cd8d361b32195c6d306550c9e36983268faf01dc879414780ee051a0a2c0770289052e03b814a8a7f1b4429f40a5881a02923eac07911ad1ee604e923c8f571a84893478f86f6448a3c6c04922351e1e04e8d468f0302746a1477b813a35023bcc09d1a791dde04e8d3a8eeb02746994773813a34c23b4c09d1a551d4e04e8d228ea30274694474d813a34e23a5c09d1a891d060b6865682670a0403881328e7f46bc7d0472f8ef208ca1b0c17f06c21cba39ed2a500bd1ce603780cb02a204d2398c5bb00551cbe05e812502a24a9488c472d8c8e1b7a395c79d0e5320fc3c3471f846a067a38ac0bd22311c0e03a83170682053c04980910356193c2a586df0d421a7c33f8d890c82257456c40a9a41a02a237bc64b0dbd195e03a8093012206ac32790f88b27193c13b456d803247222b4c0c7019e0d042b3c56702a6054478045679e4a05547bc4411a07605447cb42ad84661dec3c0885b101e1e3c39282ad01060d645ea434180e2062418b8411026908d603887650ec220e442d877f0e9a4cda054c0a9216208d48059071210e3f4c0378189062e033414781b705f208dc3be877b0f02213442d880f0e7a1ecc3a9833d25c204d41ac8197029e06a481a4235850a486411a83411f9e3cc417c841320a2106e02391c8882702dc02d81b304b244dc0f84341850a01c40db84131f720c5c11b877d109a1dcc1a0441385f206dc038805b050a104c78d82552461104e17c81b700e2016c14283170ad108d6142906d20063f2c796807103120c5c06680b704aa08d43bd878110b6203c3c78753026a053c0a99031055a0d6e1ac81a8868b193c230434180b60a140a6918c867b062402d82f9253902a605490b08567061c05e8715109a1d8c1b0819e84631dd423885870e5221643f08498815302a4118907120da3b1c8018fcb029a03340c480bd00ae0c5c0388285056604ec09a814f067a42141a0812303ea40c21a0c189017a))))) (q (q (q (ReplayFast.packedGroup 6 0xe0019010826300bc1ee844100c204b694f8084821728b479e4003827241dc14481b700e2016c0548b5f0216000c0c4833d1e8e00bc02f87110e26473c92288370e6a286c915823705ee1acc18c812d026246bc04286f51f4216a41c380ee867b06246b08289036e01c402d833d22fe3e84065803100be1c4438991cf248a1bd439a8a1b245608dc2d486b3063204b407784b70cf21c3c17d4003815241dc09c8b5f051206dc038805b0006355411b831706323d1c017805f0e221c4c8e788370e6a286c91582f70d661cfc0a483609aab0a24038805b0efa48bc91f924d255a017c033922b08da00d401783d90bce441c7a44003815241dc09c8003216112fe323864080070a240db807100b60c5c0018237029e1df49178aff247e493495692dd00be019c915846d006a0f642f3910720c50d8606581550dea04dc04280ef0b5212fc1b04d51836e08bc17b8f3d235e28b65168f9696bf0a240db8d511fc60c5c0018237029e1df491f92dd00be3f1c0178b5e9aa30a246a891a905f242c25afcaff1e150cf6128826d16be418209cd077015204e419e90109a7b1dc49178d3c867b0cf47694d4386c60a640d781a90a9a1b7c13782c09a7b350c119486b85320d7c03a829923b10cf66aa8569051221ac19e4d31a3ce46ea52fc5af0bb921ae0a9903a8e3f0a24038805b016211b41af8359237115a614c836306a70d4c52f83548ab315bc08c44f9869e045c06c832c86bf0a240db807100b6487c944924d257a13e2076c36305320a240db8187019a03b418a834f05ee2eca154c0711ab504e68089077051202a409c82a9039a156476e8ec1062e0d7c38f455985120cf65a5821520ad073603e8289036e053c0a985671d82410c0228317046e1df48f7876d067a3f042b4821501fe40b4170803904ae0732154c289036e0ae42ac8edd062e28b415482371d4e3ac43be8d31235d15661448b4b1ade0a240db8317068208dc063877d249a34f46ac42b9829e055411ad0b1051206dc18b82370efe1edc0d48a231f2d04e683b8289036e01c402d82b910d635846aa8edd1d820c5c1548235046e3ac40d0877f245e160c8f092ad027214a42ac91311dd1355690c8f3c90d70ae483b8289036e21ac76e8e9b062e0d0411b80cb0efe3a9c3db816d144606a2435c2b920ee0a240db886b1e8e0c5c1a082a9046e031c785877d022e34c69268d3090d70ae483b8d551ae221aa6aac2b920ee35546b8c16d1acf359c8584d6f842a41826b3c1b71ac70d040658f96857341dc14481b700e2016c15c8d671ac235bc76e8e9b062e358a6b7cf3d1ac2053c14481b700e2016c6adc075244209446ad82329ad70afc9104d678572053c83b8289036e01c402d886b1dba3a6c18b81891ac701d411b8d5ba45e4764956486ba0ee0a240db807100b602a46a08f47062e062411b922f255a11b4058832b10d535066a092209ab3053450d4d518312061c7f142b9829e41dc0548d551aa23a6c15c8d5a9aa335446ac88530acd354614d8289036e016c6ac8d511e9d35660a78d589ac306240bf90429abb47bc19e4d5b829e48840488ec1009605447534d55815235540d44d59857248826aac2bb1e7a48847694d5180e23d1c7aa8317031211cc4624d4d8b42172a5d5c0b3005e017a511c35914460bdc8d7814c800b2b4c5d540039a9a1c4402f8003000a0d026a6c317051605249228d4d001e08da6a7c363053209b41604d4d862e062409a4d4986c606a252fc2d50659073e0da823314be073a6a3c1010212034c1774d458cd619a42da86408e3f05fc38f4d4384a20b026a0c2bf035102a605490a29a7b286c17b8d3b8a06046a69cc0cf023534de02a83b2870f12dc1b0c38706c134ce08c8027079d34c617b8a1a98eb068404288370ec102a6054908a86ef0ddc1db4bb187ee48a21b8c02f02a61cf21b0c3710f8104ce2d78640815341dc0db80a904aa02dc09940a981524042118d24300cd02a679e80a920ee48647698231024a048c5d88f9684630d841188bb1967e3f62188d2bb218d0ace92181a08463042c1b0804b02fe0304118831104a2024404a814f08ae0acc63a90ba846305fc06080710506016c8628bb104a2024404a814f08720acc118805f00ce431c01a83d921760dcc27d8d2f89120f3a1b0c3611f2d2d2e12b8b4a9a5b0b1c18d4d2b88820212694c3b70c964472692c47d079d067e96a819e802b04448968014907b11f4253417382e611640494311818206dc02d828100e208cc41c877d245e179c91f91ef255a017c033846d000600d41ec84a908ae3f9c188883c98eb00d402f4c0b86e60eca5edc02907692ec60608bb08fc31a6c36f472f804a07ba38ac0f103aa00aa32bc2a70cd50ab602591c8815341dc0db8c0b017a02a41568c748a0b06dc8e7924509f307c411b82f7062a0d3a156c0a9181641dc0db82ad1e790d76282912a855b02f4140807104aa00bc1564301862a0d5a054c0a9207503b609a835d046d02a660580bd20ee06dc03880a901da2f6c05e809d00ba06dc02d828100e23e5c0908fd91caa349482b804d0cae05c418081af0b06166c2c890c5218e1b7c0c5847104e62b4c3e780950fc242ea180c04d0cae05c403883590e5e1b7c12880950c96116c38a8bc5060e0c0408c82f109f206fe0df81ee8fc31f8421c884a9a4f) (ReplayFast.packedGroup 6 0x61c1af4387870e3ed40c7901a870f06340c481911f790d7e0c581891fc90b2e01b8059016a0d7c1658361a3ce1c721afc15701050d6e2da863a868315340be433f8a82152c0a3801901250c060218092846f035c08b41cf8aee132429b414d81ba0b3c0a24133831a0be408740ed899215042b8853681c303440b0814481530dcc2838d2e80ff19140994003a11602a483b800300fe02ec05f80b320764314808809d01c20aa479e40e1813a15a485880e1240d01fe03f8003029a3b4c203806b00860d8203fc0030152073c03f8dc91b8e3ae407688531e3602e4811407f839e41dc054807f06c606bc2cd814c839f404483b80a9029a166c0e78363035d073e1808ed2829b000c7699219218a02e479e407f9da6085403f922902da086c0a683a082e700cc031400382e6000c11b81ce863316f43984237846e2cfc81d81231fb10c4601380d301aa0f5c2fb85fb0d3108de7cb8125207505ce80880a920ee073c11b8311240e05ca188c289036e0d8c18c4173815241dc0e782370ad20cfc0d4814f216206dc02d818902e60d0406380cd218a3f642388310867f0a240db831986b642c2154d17f02da012c138826d0126351c085c54f0d3e1b7a070c1b701c2042a11bc56921620c6404e90b101c206dc0d4814f1ac503860db8289062e08dc3bf87b703120d6419f832b05ee03847cb81170196006438141cf839e0aa4769433d8aa21b7a154c0a920ee2ec480882a9243205d2154c21505120cf414c82a90ace3cf45a5905685530a240db805b207605fc154433d8822359a0e7d0770152073c19e88531da50cf67698289042a0cf47ff9227029e2d2c8d28f1a867b1c3c180829906c606bc2cc817b00ea010c87a806a8603469419e41cf8602073c769435b862e294451141cfa0ee0a2405482152452086c1ad8dc91b8e3ffc81380ed1e3600e412b81cf0b8a0fb480e435b8152086c9148045042a41dc144807f029e05b40a683a105320d8c0d78f3d169641941ad85591f8d0d6e0c3835f08e21644833414d85120e1a03fc21b2452085403f814d1a920e820a6c35b02990e861448f4720c2436401c8257039e17141f690d4829b35440a6822e80ff011410a83bf00fe351c34f80ec860302a483b81b700b6431438f8eb90e7e053c180829906c606bc2c88ee903160e8239fc1f503523ba41b1818b08e205cc76e471fa02202a483b870f029e15a46b390768e1f35046a4833c874311c41af42b986fe0df434c423580e20a2c8e2417380e20a2c18b88c481db0114035821522fe05b413882bf1a8e06b4049910d0742152c2304003a116404400180ed01663cf400180ed017e02ec0548075046a05cc14c83bf057105ce11a804b000603b405f80bb013a41dc04f80a90e1e37840b990488e1f06dc8bf825104661df49268a1b05ee46bc37ec14d216108d600180ed015208d414c8075017e02ec2b482b9a33e412211ac00301da02fc04d809f20ee43147cb80cb006242c40db805b062e08dc3be923f249a1bf4032922b06da0f642f381cd88fa0f42076c0ed202105ce0b984f90dbd03b600190770152073415c82351da603b41b046f5820a15440bc40ed808a0d8c10a81a9035e086c0a780ed0dea156606785588deb027c79e90571fda02e401c8257218a073c46185c51fcd14161f783d489f309c467743bf82da352215cc23505720d8679e80b520750ae61b18b44855b201c2964235813e08d403a82992076030c8cf90c4846b35240a780ed06c60a640db8fd909f20bdc69e8a1a839b000c83b82b9039a08d41568361077e3a6c05a8ec0877f01140db809f062e0d0411b80c70efa493404f8a1b24560bdc07085e7207601ac08d80c3077e44148624235857202a483b8003046a3b4c04f821504360e1c7a3906121b202e401c8257039e435c2e288c321a90e1e0db8317046e1df49268d5914360bdc8d7423581c605b411a41cd8572038c83b80a9070e073479e82ad85720ab47694387829e08d21b0cf47016a410a15cd0770152000c04f82b91acd0cf68588319836e042a180cedd11823a9a15cc4111da6053c15c830103520d646b58d511e8d0c060db83011e7a488412882330efa42c46ae8fd886033b7475882f9176504e6394825a8007000c8454005859a0bba001d077015204e40018319000a3c6c0178299051206dc18040058632371c04e833d06c21c4496e805f1ffe00d40188aff203a00147b6436180ea0a64144850506c63fec0c280b10912409219ec07505320cf438892dd00be019c7ff802d006a09b404a901d08ae408c1f08217204d0cf6144807100b60d8218cc31902fe0a6414481b7070e0cf4792802f06030c0402f45a989120f5a19ec33d070f0c640c583870b5201d414c80b11a9e122483345a980ea062c0bf82992332412a1c3c299051206dc96e83018e22473c9228a1b046e0bdc180437987d60f4218cc31906f20e1a25bc01f022d0e1e1c387170eca3cf481d837102a64b521c3c05f005e3cf21bcc319067b0a6404e828906c61414388805f067a00bc6b28d42867b4b7402f802f1e510c6618c829900ea0a2402d8071067a1c441b0d1d90f9d0cf696e805f00ce00b401a833d15fe09b410b80950aa602741b090dd1d0a0de21b0c3e1218a115c85d433d80ea0a6481680b10e3e11b40a7835f057e024218cc36310d5)) (q (ReplayFast.packedGroup 6 0x1dc312807f1b9e000c1db88ed10de043445148779ce6144470b807b00f201dc46488e10456000c43c85170a3601ec03c807f096e01d40118017076e238c2a585410b2a242c4778877021a3a12471cdcf11c5239605680ab00f601e434386b71c75238e25b8075003e005c08088e3121623ec47788770102039c0868ef491c712dc055807b00ee14ec1ab8591124521e6288807b00ee247448888730a8214ec29e89010aaa12c443c48c98676145c46485410a2201ec03b853b0a7a245c725890691c302ac03c8357211121f60738d629027250c49e44059286101449e458d8c221772202c0ad00ea008c00b887d11c21014471890d0d7239a428986cd1d06129c1d9858d11fe239448d88f1096a0e2426b8f3b0fda1ff4296843d2179163643e88e1080a238c482890d0a2621f4470840511c61ae43668e831cd224544748193124223dc25a84910712135c409858c922b02ac1ab8366921b21f448a48f981c61362471c0ad00ea01e403b88730aa214340bc88a90af23d0480a908f062e095485a8363214d1016470887d080a21cc28688e31125101644f887d003e005c20281ab0202377c097892091c702b403b890b0af239f2202c0750046005c7348e6b115223e43668e6f11c61014476808107120ecc79d44058a8a1012470c87d015a01ec03a8023002e01dc2aa88e110e639a4735853b1d0e22a4486889311f2151473783b3094e23b44718081071212447a548e190fa238436680ad0046185c31083d091c31ae4485890d0ab6245a451c07500ee3a1447788e10a563ab47dd83dd1f6d21f6451887d0aaa24ac743c07b00ee151c29d4e859d0a3c3421d8f089d0b10f421f8fe890fb21f4467437182fe0dc2741c553080921f627684b7015a02ac1ab857f10f939ce0558021040e39cc736c6b70d9921f603c8077202a42d419d831710fa04347e848a389da233c05680ab00ee39b42bc83571256405485a833b119204bc4514e7f821a3f7273ec12f202924ae73e891b0aca24aa73ec557124139ce05580210c2e081a202c07b00ea39cc20283ff08c539ce056807b00ea008c00b8e73015a01ec03a864b1bad39ce25683b708c539b62768e6b1cda39be31086cc9cdb13b40568023079d39ae056807b00ee1a242bf853e9cd302ac6ea854706ae393e0d583669c9715542588dff10f9250e37489429b9f01ec03c807f00ea008c00b86471b9d391e4208e438fea135a71fc7f5108138f62a984669c7719ac3214e3783ca1a541774de59eea3da40a98efa9b9f11a423384a5076d248e4918dcf062e379271ac5c91c6720743ce4e2f83c209d2716c2c501ca0b92715c2c505c9385e03a80771c2d21e66ff88789c4b3dc40a98ef69bcb01d403b8de51b9d388e2a081aa9c3b0cbc1b44e198b461722491c079124638640a981551ee53866491807500f23be40a88f1e9c2f15340d381789c27103c31448b98b4608ac3154883881e14b2439c07b00ee150c6f54869910622e443480eb10e522e607380e51171220e431888301d2223a706cf591dea054c7ad4e0b8d6a4592704c79f1c071fd46b14dff8d6a043407384f122c613626fdc40f0c5d37de25a8df381d2457a6f8c2e51bdf1e843fb46f580ea007c00b80770dea05d26f5c4c30a7937966f282f91eb23ebc0ab8f049bcf15542974de580ea01dc7f98f6502ae3c4a6f1c8310f5d378640e85c6924701d403c80771e2a3fd40ab8f669193248c19d88c89b9f01d403b8dcd9b9e37347bb81551e45373e6e78ff89bbf01d403b8ff71e2e055c7b44ddd842a0daa6ecc6a10dbd2e0e0d28b830ec5375e25684669bab01ec03b84c90a79374e35482c91ba30b9454dca9b05f5373e7b581571e3137360a881531df9372e02780948387070c0e286989b931a640e2832c9b8f16442bf437986e60de26e1c07308ea1f3a6e0c263012936f67cc83dd1f2936ee24583d49b7311f42544db7852a09846dac1bb048d36ce023806a9b5f1ba468b4dad8c163162629c6090c0a314a6d5c6e918bd30966d38d210dda30926d3c6e90de2309a6d0c4c91459367e2d185ca9b3b10f421d8efe9b3700bc21e80849b2f14ac20a4d9580a204126c9c187019a04d26c8cb830e41020e94f80829b1f01e414f80b09b1703743d44d898df21c4a6c3c05926e536062db86bf0d3108ce14081b504a608ca6bec0d7023535e627d8d7589120f521ddc483077535c6284850f076535be13880949ad70d9c0b786de9acf0d1c16a83268ad30cbc2b44d658b4217226b1c4b309b1208e41188169ac3132429c410981a20512081c1090032040a6aec29f06a90eee1bd83d087630ec400e83ba9ab7013c2278375076535663d082e29aab1a542f14d51884e03b26a7c2cf065935263f788190b8e19cc26b4d43898613aa6a0c3a909d534f6360830c99df079417a4bb3a2d244ca5afc23d06592d2e2d7863a968b069c1b34a518a8e28b60a08538944701bc0398559096a2316403874709b1230607c84ea90d716cc2d8802a8f6f130c29b477f81f60bca3bec0eb02b91cfe3c5825c8e6316bc2ef471f8fb62022387c2c7063d1c0e0dd82488bef01cc03885668b330afc1b2456983260d9a2b3c5a30c5d156625a85328a0f0a7c1928356882301cc23b87ce87db151429e43bf86e60fa41e743a1809e024a1c3c433086e0dd488a435f870e) (q (ReplayFast.packedGroup 6 0x22bc0e5825d0f121f74223838b11ce0e3c4818783230a21ec46c87fd0c4a01bc04d85550a62247c29a8ffd228a028602681ee813701cc036873f00e222bc12e87890fba11143c1918510f623643ad87fd087201bc28a87850136246448f85850a61026e037806d00e2227404c815b009a161c8294001917a1cfc21c806f00e601b4038878b126a09c41c08f511e623c6c00088af0ca21f643d7887b11b20c947a386e512810006036807100e63cc439f809b00020284128864d04d209944968f291e6e17dc15888330f221f7491f84470b8a0e2c7a988e700c6102c74d438184e222f43c589350e7e10e436e88ad115e19443ec87590f5e21ec46c8589113a0e0448c913a8b1301bc036815b02ba03ac0c980e3120628b423d859d125216242c58f56945b10cc21884c306ea13aa1c0c483086610c40148381145a0932544c01b003a0c7e12480af086109c645e878b063e09c2498c9290dd62502138c93504e21cfc21c86dd00de01cc6e58097012a012c45786510fb21ebc404887b11b2249448f85330ab212c42758902924f16240d04925828214ea138c73f0dba1b6436a809b00020284039806d00e209443268a8904e209ac4969051210e17dc41982b10fba1e44223923f0716171403188e7213e102c764431f917a1e2c49a873f087201bc03888ad012e025400d801d086a10c40578249123222bc32888d90fb20b1c3d7831e92331b74489c1410a721a5c19648ad926a22b439f487b80de01c4387478b926a1e2c45e47df891a0a84058478b8e7e22b421c88af0f1619423ecc07300da01c439487db10620974223862f03920e142cf85a70bc2184c498478b80e601b403888fd127621ec3ec87df105a1e2c317825d0b3e169c0e489310c1e1784466c48909f60efa43dc8fd12761554039806d088e111448c89030712239c30d851310f6244c50b8e0d1199246628c851711ce124449448fd8dd22502456c07300da193449685f710661f74223838f0716240c47385150a3224a4377893a8f0b1cfc36e807300da01c449386490c8a22b449281cb04ba1e143c187890f361ff43ee8447070a0e3c47e891909d6038c175491980de01cc25884c30a66246247ac1a7119120d60a08f488e7f1cfc32588f48e7f24b403680711ece23d43238935115e17dc0e5873f10693d9e32788f49ecb0b541854f618b5e19142ef4f5b8d2e0c3a7acc2cf06513d3e02881069e970e3c6cf4d198d621a9c3568d1898ab27d44e0838f139d314e36086bf07a5314662a8c5318a1020e01780829e93130c29c4f2d8b7200aa792c3731a493c8e1b7843b08293c7e19683569e3317bc48e48dd83822372041c0b30106017a1c9c04107b617141c94f138c8e16ec212863a9c47059471181468ccb06e410346638cc602bc332476b836607c40e8876b0ee13c36027809088070124201806a9e17154c0be4f098a9e13aa782c4b509ad31d601b8c748b2b165436f4eff830203046c34efda1a2431c313908e9df3063c0874ef783021cf2159c18101760aca77ac157016a0212774c637049131d60ab8c748567048c159805e9023096404347438ad620443a147078e0e126276ec7f70f420baa42cc1b710b13b360e582eb1d8f38cc2e64ec1814a1de275cc5ad0bbd3ace01791e29d5b3f5c091903888230a442084ea79b2202126a0c54f1a813a7e327808f08d53a660a98e9e9d2b072c2e64e91806a01841c987c30e253a3e2d085c69d170f740908fd69d13193436f4e8581d2137a741cd2305c539f696f82b09ce7047c7574e6b9cd6048c0928f5c9cd73dd40908fbe822707dc8d581129cd33acc08f8ea89c97048c81f4e0d8d761b326efc547028205da6acc79905c9200609181251ec11e9e40087a69aab151c36f4d2981d225e4693cdef22652bee32681e91aaa0bba526cfdb1daa048c81e4a17896625e48b1915292f303a46b1492b892a349c3f24923a24a0f4248ec48b07a1246e151936a922f113c48ac375085d24460658155026d2436295813a921706441499304920f01640c79288920b132c1c18698920314d488748ff82ce042247dc545083e073a47bc3af00a2178a479c82d0f2d170e3cb87a10e02215c2e186c891e323c4479895901d22932479c0e501d62722478c979142e039c57d48ef8232007c058488981022222476c6d30dbd23a626088e38d821a62470c38d119f168c2e3466f8cde19c48af48c98a9a1672455c4c9077614da454c38b0c16171a452c6cf1cce0a9c33248a3871a352244dc6dd113305e40bb804b012916362d6858c91270b4c07a82f2911f0e641d3802a9113057c3f884dc832b00640ca4881809e026243cd06b20ee189c83f48779ab2208230ac6b70c2a1b32437c07500f20afc433c1dd04e910168488f4304aa42a2001c8db096e233c2028e171026144400188a9110201ec03a801f002e01dc28b8101114a219c25980e7021a37fc7ac8f5f1c1a155429585970a7622aa001c5111c2e12dc001889310de226c115807910c604347e6486f8a22224c03d8023002e01e403f88990a2e146c447886311120edc086838d1fad000e73985111c2e12dc43b8529025e01dc03a8f170102007c00b80790a2e146c0808ddf0b2e166c2c89015000621e447988ed10de08ac0868fb090f301ec03a8023002e34a42314003802e01ac03d802300f2) (ReplayFast.packedGroup 6 0x6c01483b30bc1442e34586cc9abb0cb46ae83289be303a46f8510999b631e467e840f063d337e63d90d719bd441e2428430a20b0e248a4409b8282151c04d853aa20706ec7f550fb8b5a1782879c2c505f543b642886c8a1c712d41c48491081e135c22187db0fe5436604a817aa1af12d487b50d5803600a41d950c780920882856c5b303ae178a853c61f0bb924962a9864b01162492851c5530c96007404583ad086d427e34a85b320614276242857e9baf01d403d80ad1bad426e16d8326847f071c11f80b0a13301dc0109030a12b1a8c35486a5172d42261a3908782320c22842c329065601e416d508380ee01e41955081827a40c216dc2db05ba00aa836c07700ea05ea21bc43708d13fae14a82489ed7079c2f0462f8c5e08a41954f678aa23fac2618783028214f4242857f0a1a3d9c7f584c30aa2050429e8783090a15fc2868f6a9fd73fac8368f671fd641b47b5c6eb1ed541b6286857a9fd744ec8308f55123e3fac7b3850d0a3212bc6828cf31916334c62f840f0aae41b27f5d0610dd61ba466d8d0318f2103c7ff8b8b0a1a32f44f88565021a04747f550718c1e39b2836c49121c541a635f82030b5a184c3005067825643da832c60120c7122c1e7458d8c961632830c69d0c962ad281dc6bb05aa0c9c19488dd027a40ea7fac6171cd9026e2a389131fea026a7f6cd67068e3fb2829c2e30f321fea828c3750869412e685860b18b519c63388876a09306640ac50439c66359281dc119062540e60258090997f15942ad8cbea06b2374193503382ce13aa818c32d06520a7c124502d858a03948ac815ca04f038c71550258b66075c2ef50238a86130c02a805109d5407634d86d305aa1aec34c501b9c86233a80cc4b320230e344708e439c86207a805c4b3196d303e66f86f3181d33ee3778cfa9fa303a426c4d49896a0e3426b4ab58da643f253fc38f1a911f061018fd08a5b1bac5578a7f156a12d416286af0b461f044138831100e14b4314500781ce260a801c2290acd3ffe16a8d67068e1aec46e830a9f8f3f1c40f4ffd8d760c2a7fdc2c50d661c027fcc5a70caa17aa7fac545083e050448985390d2e363c1944ff38d7e0c3a4a6c0e912993fb646e8f649fcf0e3426f4df19be225e27f2c2c503960b8a40dc81b1a2217227f1c04d01313f6616282e29227151c4894d118c061b32544c2e51f8e1e7a18fc5a70caa18a204dc31f1512026c0a0810502f533e668886eb19f13f4e16a834706513f4635f8f64863f0094013831e9f9f38cc1744fcb83c209da7e3c7f509bd3efe075838f09bd3ef60958d609f7711ec2184fb9871e45227dbc37b090610c27dac0eb144527ae0cd819713d53ec603582209f5f182c5734fa18c1628fa21bc43708f611aa481c903147123062a783ab11813e26417881b119d3de665786e919593dde65786eb19413dce7ab8f6d9ece3dae3748d029ecf34147abc6eb0dde34827aaccff1ea71bac68e4f5196223d1e3758b208a5b1b842964f37804a009c12780af086d3cce013801d0209338632a8ce098431bc46104f31857e09f2794c4cb00553c8e8b48d2c9e371fd440f4f15838a06ec2ef458d8746163277ac30d1d93035c0a34e9f90a21e643f78e9b85ca19dc26c4803a1da200c6b14e3f8c3a38760f085e49bff0afc0f0827c942f155c50b4dbd9b7a3a8a6e7c65518b136b632a8ca69b4303ac07489629a57195458c4c75899a1a62613c4b50ab2308e40184d6929703ac074894a982b1e6c4034c138aca39fa602c67b0dbd30069a78368978b30043768cae96d70b1c71f4b4b904e20bc317491f96961bcc48f4b4b984e1bac60a4add98121bac60248e791ce2c4c3768adc95c30e348a44adfa48230824d2c9a50de633fa4d2cc130dd6308a4abc3ad03d6178a49acf931f3e1b9c7cd492d9a3a1ba468d492b96421bb456f49298dd22c82492c3ad08d5247e68286ed1829246607480eb12ad24361c68d9e920706644d248e99dba137a473c6f311b31bac57048af83820a7412748ad96421ba458f489d8326387238ac0bf125508d60f187148313062411a485d819e2f12424c0b518e9204623f857e8623122c18840398072204241dc18b121920d634f88e8906718146d647dd817234aa3ecc29901611ebe2598dfe867f153419f4131817204c23c5c12516d51e2606188488f0b151c49247838a8620d23acc46f1e451cfe01b8ef48c63154c74f45f78a96373a2c5c0d7272116262a38da08a6302cc41d438180de1b3c3688073240909c6167832684d319145a5415b853a217204dca890129000645e806f00e601b403880010c921914457892d039609743c1918510f623640ad809b1e623c6c31883251eaa09a47a3409b82b60004322892d117a1cfc036807300e2192445781cb04ba1e243ee84470716239c1c789030f06461443d88d90ffa189421c806f04e2401c828809b009a155404c85310282247a138c15b0002191449688bd00da01cc0388649115e072c12e8783230a21ec46c806f0c62091405090691ffe0c9483082698dc625020adc0010c8a24b445e873f00da01cc0388649115e072c12e87890fba111c1c588e7071e240c22287830ffa1894037863702b63c5413485550a6a14c448f426980da01c428a8f330b0a1e120adc0010c6e191449688bd0e7e01b403980710c92)))) (q (q (ReplayFast.packedGroup 6 0x1a6c462812b0a36327c3768c0717ea15941c68c230a5d327e62f8c99871a344480d4c6383962c821a6c09b069a304c63186b70a3633ac64d8cb519d2311c2598b6e98c73ffc04d8ceb19362e1465a89e50966318c8bd8b0a98c70bc436680e30a36180c6f5838d188d304e0a083290692318a1a6cc1320760d346318c7a9827304c63dcc0d18ef1bb46794c63a132026c058841f0ae61e12609c1411ab92e365ba82ad13a12e2604d854d0da619443f04b6f871a181c80d4b61896a12e464a480d81ee2032588c4a101612c3e81a82e29613072c7e78d9e95df032c95946718ce21722568c6bd0d3216dc796462f8d5218ba55dc1c905dd2ade8788aaf873613aa551c2291bf508fe84c8141107e40c419688dd047d285e46e8312937b07540f1802a904f0b143578826847f050419681c50b1215dc11f409b81363db404d8f5691f72de46464877859e42046b3834711ba3d943609088905f1efc38e480d83c60bca384cf89223118be16287011c8e170c42782e30b8a1b22296c2c51d050ab635a870882d30ab467b409b82d2026c67b816901360ab63758d0e82d305a4286891f02d218bc7ff882f229a15ec1568cbb171227bc66c8c131a010ab60b4882f123e3ffc57c862f0b463d4466d8ab9039632f425c8b8b058a3a0c35786b5198105a6317891f1ffe05a48a982ad15de14b455b8c9f18ee2c3c5c489ef19b2072c25a838f058a03a41718def09b914b604d891f02d2454c1568aef0c5e3ffc28988fb15a2203425a852d10ee2d82296c40f1c86072c2968aba90ef0b146f989bc901b318c5518b6f03960b1443b880c91f7285c64c42ad9eaa247c0b491530c5e3ffc2d182ad11f63ddc7a889f1096a03a46828ab91716072c35782c51a460ba247dcb09155d0ab62a9891f0282375447d80b106920cac14a836482d318bc48f8fff1cfe05a45778b111eaa3ddc66d85a3096a2e3463c8cbd1716103c1564b8d8b46330455d8b8d18f61ad40e582c523423d2a0b4c1691cff18bc73f8cdb0af6247c7ff89f1229a341465e8c13171539fe0a090e30d261a5c84c883f065a40c446e823f083e12243c24c2f91f205da317c62f0a1a247c3178af91ffe20bc3758f511ea6334c5d08a0519e6168c35a855709720b1489e482f95de130c871462f923e3ffc73f91530c5e1bac7a88caf1742281466f8cf290370e3c1c68c2e8c5f247c8a986b90dd61b4c0a0854715de16246ea88fb07e63d447a98acb081a168c05881cb10360d24417862e9cff247c7ff8e7f224d45ee1628df0a24f1bac7a88f5319a632bc5d082c50b461ad425987010fda25e45024e7f923e3ffc1678c0f229a0bc4095814101c615ec3758e7f19e53ac60928eb0901b3d2c4064e43871e3d2c721881ea06b38cc6cf42ad8aca0ab2721c7f51e091c7e78d8d9e88871c7c2214c359c863d2a589c6510dbd05a604d816895f30b3c8934aef8d36026c2a3865111d92b462d18aef15f22c4c568838f096a1abc72382c316f120366cf838b186915ae3b7880d0ad52c262898b0913c231144748c989ecb0b5481a8f64855b457c1565081804a4202045c08b1e1545a61c68e46a2cb0b1407482e4a2bf0b1435a8826a2b304ac0bb51538d720b3c60782ef05e21b340b09180a29b35f408d802505ba40c289ecb9322a539fe66985572536201c3a38d6316ee39fc4e951358c0639b2634c38d18d1449e07d82f0a247156c2af8cb493ab156c2af89d4a233168c315425d8396097439582ea9b931b4c6e49030a213108c16d50e382820fb4528841f0afd427e2298178a0071e643a24f67803600940824deb89ba3c6c4674cdf858a37da638c6071ac9309e2a881411bd523a61c680e911d12de6207838f1e0a309c3f9812b1062400c1964169859e1a6c36982ef05e2194441f81690dbd23a60e588e8918b1b4c818832d004a00a426981c28c373c6c2e6409b9ee63d9c7bb8b790c360504095809b20c22312635cc6b021a2d8250bca1718e123167a88f5519b627c487184b501d223125bcc61b01363d9c89a8cde8c37186c8308f670c3a442c88c461b923e3ffc04d90611ece144c30d909f0256050466f8f511eaa3ddc4f890e316f2201a871ccdb21ae31e25bcc0e90f361d1c1728979058a2de266fc1410256418416782f10d9a038c35b8f551eee336c25a84d90fe61fb441887fd2212337a84fc61b22453d1e00d8025224d303e167913c97ff0b1425a915e942f2e0458489e1188a0b140748389151126960bb817911cf012c082409b9ece3ddc84f906101363dcc47389a5142d2b7607488e8942f1bac6458cf31ea6438c62f49a59ffe144c3758f4719a628146798a171741239e37986eb11ce26946078bff081e438c5fb851315ba200c07489a8a25712cc723509f9ece3ddc37786eb1a42427c16786eb20c23d9c89a913105e2144c0718c8b19a633cc7a9840f1005427e16781412279026e7b3809b1ee6050484f85470d3a1b4c8a686b9099215dc34c853d05ba44aa8a6c54702823d9c2bf84850a7a1a24366861b0a3d452e26581da88671214219514383ca17828a0c4cb0d3144fe23d8432a27b20fc17751358da60b3c17782f1107e175c0b48dd8a2631b3435c851ea25710c400e9127820a4362891d09f0d9a1a2c41f9031065a17840e084010445446e86c804f02f5446684f9031107e) (ReplayFast.packedGroup 6 0x1b0c34c4b41974e0cec5a04b39866e0ccc59c4b2f979615945e64ad58d762b52589c54d0fc12c3606980d50d312ba632486cf0dbd17ae35185ea95ab0b641854ac58a8e14da55dd1f706663c8a55bc2c7058a2cba559c4d10a712a7e3528cc894031ba45f7416b8b5e192411e863d02d628040a0832b054e0d4a500d0610b5e192411e863d0c82121c217837503c2178a4d3c69d11d3192443bc6cf10e7153436f416b847a16bc32486410c7a121c03d869d047a19242c4832b01621b3c15d827902d61b7a2c4c349016113d64d386ed140913c600f84f48273026c2a686d302721a7c36f84f10ca114b676382e289e3026c43b81a7118a026c2a6813910ee069c369869f0dbe1624284887309e224a4362892d0b461ba46798acb1742072c354852d0972334a2c4c4c30b1121ce369809b0a9a04e434f88770dbe2a7c328809b034e231404d8a010a9a21cc2848e17034e0dac1b38299162223a447a4a018136145c2848c1315662b146768b9b1a3e333450081cb0d5e0b14829823e9567145c67885a30a2e142469085eb173e334450182c5047e12e45c94a9f827213c454f470b8d6a12e420785650e1608fa54fc09b151f145c45648738d2e23040a088729153168c4544a178d461a9c66949cd8d461aa45d049c38c0a2c624c5c1611ab923ee3558cc691d312242c048738d2e21cc884853c90ef04e404d85171849209e827905f0c4e415a406c37307a5202e2d18628901308946d9821e8c5f181c68a44f18272026c34f854d0da61b7c32882cf01f60bcc84090990136153440681d5156e26f209cc4f102721b14496423f8aca08fa278c1390dd2202427888e9174113c609c86c51ef21ba404d8809034e153436984f10d2e1a0c16786df164219443178589096a33ca278c1390d8a3de4374880909e221dc590880b19e513c609c86c51ef21ba404d88090a9a1b4c6ec8651182633cc25a84f10a1e209c62f44f1940a069c2a68cd309e20ab247cc4b5096632d2474c09b034e23161a3836690ef050460988f8904f0e34305901a901712d4317c5a30c5d20266d381388fff26f4177423f8972454209cc139047e1a0c04d854d0da62c4c16787ff1ef224b404d84d70a1e20223ffc2d50d060b0c34b809b0a9a1b4c61281a70dbe3de42c4892d0136069c2a685a31a4217ac6788b610e0221043f6880b09b2038c785817708b604ac6f388f48b13050484f853c847f08fc5c444f5802e0414836423f8136144404d82dd09ea2b7c04d82dd047e13d60d387ff06460d9a11fc09b05aa0b3c1618bc50b1208fc28d84f5104e2a3c3768aca904f072c38f838d0ff7317c3768bf4847f2c2c28d823f18ee2a3a11fc1cb0ff60e346cf88210f423f9411f47fb98961bb45f945898a9a1b4c3f086970282294429e84530b2205e227ac4b50b462c1c5738ad50d6a45a211fcb5113160e340748b08827304e43fd892d09ea04e411f87fb0b12209c5bc8a9f18620e3438f81c903960bbc57a482782721fec04d84d719e1162604d850f027113d609c87fb1959135e2b88588847f04e43fd892d09ae309411f809b0b463de427a84a5101333c462e838d0e3e13f656481cb163d13d604d823f034e42042a688f50aaa13f428792bb134a13d4095880915662c344f388e91891202625a852f100e1d1c782838d18c22d5c4138ae889eb359c1a38a1689af309411f8f7919e21a8404d81a7213213d425084d7162113d625a809b11ea155427a84fd0a1e3724095852f100e1d1c782838d18b91c7e38f8f048ff7144404d44d78692300419341398136153409c8b89184a069c40488c50ff633346438d1f19da12cc1c7856509ae1fb43fe852f02563f4c5cd82ad14011fee47d887711f204ac4e18b79071e2acc65b87fb1619270e6398c6d15ea2d842b2852f100e1d1c4bc89c290ef026c0d3854d10ee27345bc838f196e12cc26b87f3103a2aec7a549cd98e631b44e18b690aca0ab247dc8fb19e923e604d854d1e8e40c2462c09b027215340a088c4901304e45c48c25192a32c46558c6711f204ac0a08c9d16c2159420790f7101220c42b382291ace2e3247cc09b0a9a231641f903105de3d1a3fdc4b3039630d21a6c20d061d04e61a6892d184a34843fd8b6119a2168c04d81a70a9a1ab42b28f791592231445681cb11f22e7c6b38fd3068e08a409583690a5e0aac09c880891f3457c1628807108214bc3fa812b185d231604d81a70a9a21dc50182ad173d1fee6098cf089e3155447a84a50a450ab625986b5021a0ab4278812b0ff605dc3f788f88bd71ab43578b7c89df4c7c3f1434d813642041a68c071ffe146c3ff812b09de34742f584b5118a0e3426b87ed0ffa14bc2b28cca918b30fc5a98cc1136917ae6488b7119762732277c09b069a301c84087ff0256146c7ff8c2309de12d42f586b719b20e3480d8607198a2e5466089f88fff026c0d3854d181e26922f5c4ef096a3ffc294869b118a04ac64c8cd889df168c6498c370d5a159425c8c9f0d6e36b4653860709de17ac41287fe993f324c25c8fff16e614a434d88c502560ab44e74c238136146c65784b5193e1adc6114ceb962223d266ccc4116aa26dc660c565055932ee2b28c1d89720ab2603cadf069a026c5e284b5180e1adc28d8c230dda2fd45b78c1c9847317c5b78d16980f2f1425a85290136)) (q (ReplayFast.packedGroup 6 0x3d8a395cf1d1fe205547b8425b8e56096a6ebc64b1bae0e8c6fd4e999d323a8290ac6950bc138be03a80791c5d38ee05680ab00f601e471d521389d20eda908d0830b32000a6a7c58f222524de03c80771a9d22c645889370456236a0e6c3bb039a119a907c029004e0b7a904c64b0bb9481e01384cf028a0fb2902c41f0ae614da901c07900f601fa8efc23d012609ea4c4d29f0a6125c61ee91de928f25c44c480eb128d47fe34e869b23eb080c31151f38d361a7c29151f18c0a27e24e1c9c3162947b6064818f022147ae29a85789c8302fc05e8e40a3d34d6c30051e5890a123431d51e38cea0b8a8a8c44d22a146868d085c6a3bf39e402a91d0a3bb06cc8edc28303e5476622b83a0a3af16847fd51d5906e0212763c0bf1d8d474e0248b64a3a31a7434f8b64a38b1a6c34f8cac94ab29540748a1ea3871a7434f89e99946181465349d593aa27a44f943138d7e0c4a8e0c54f209d0cf634f833ca37f13ec3c74bdb80362f6a8ddc1e1237319342ef4bb5976a00aa721c48d1c85068e2c381a2a3631b740bc51ad8d3e1b442a186dea35715042a68146a353010c04a51a7809a02527fbc33b05920c6a441c4b91105307e2469322925f307c49781551fed4696379849aa26f096405b9136a347192c2f2519d81a2035429c519b8aa213aa60fc157125d2ebe32290a696af1a245ab4b49983e2ebc19d8b489777235c1248c9104d207ba5dcc22b1772103c5dd51998166018a8cbc2a1049d464e23e83d49e43080c10f4f178716171a497cf2102a23c5a45fc92f1166072c45f441188221d7a8c6c02501fd462e01183b4a3131ba450251878dd229d28c0c0cd022145f658680fea2d3033409b42418cc2090431e515f8386091a893c1930a92449c28485151e49455e2948146a2a71764840515188f612a23a8d1b70ea145361f38f24a29700bc0305119803244628a0c0270032191c32283b4863b0b2418e513d94f644cc546512b80aa00ac1cf9080a24f23342ce5119804e0ed26b9c1811ae6043a885c281056944263e38726a1ef192458950f38c4248b2307c5ad0c1e177a60bc0d70231299e0228104946f120c1bd83d69343157c4a9c9a1033a066c4a949a19342066451b496392c6305c4d481991475258e4b18a67032e27ca4b1c19d0336258a1c1c3830a7a14e42f08375220d40ee2d6903aa1c748b410e4d5981d23562138c58904e24d3c1b2509f81d638aa338c66d0ce139f605e8e7d00c542661528664a11311bc24b508180aa07ba82fc1e520af442c177505381f645b21c1c6930a7214f41c191069a231a84688504f8d9e191c3f0503b8c26177a81ac1e5000940c62168536a0173fd470690ef043d3ffe02a8c768f631ec42974fe586521a0c1958079156a191c32791609f9f031424b4f8980ae4c0a3cac7eb0f29375601880cb02a202ec09b8dd500c107161258247038a18ea7b6c63926351cc6322861f0e613d262a18f489c1338247154f6b817a018a7abc6211c193d4e09591109c973f747258ed69e971a54343830e9e8f0b1c3804d899b12018a796c09304f93c1608f8f0492af193c4ab4e3f8c9a38fa01cc0b700713c561f88db89a0315046804ab38a8e2aca691c64d1a451196067811888c7119436e84629e0b06046334ec787ba00d403042bb857602c2741c1dd05dd39fe07591329ce7014c1d94e6ba2de455c8994e47896a039c26c87f122dd390e14d80b0971b0b6416b85ad0782223c7b58b8c9bf701d403d84689be701dc03d853c822b04541874bb5971a2ed26f7c6bf040641926f5c5b1073e17720e7c547039d379e34a8687061937568e6871291f71a8c47d4dc9834e0d024c2c3331309367e2b9859c839f073c0584d818986131c3d44d238b6607642ef4d1f9e2a093a66ec691061532fe0be817901a23652614c05302092e2665f8b8919b92fc65f88c289a3300ac09e908498031b048a04a9f9a322a7a0f6c1ed180134461668d8084b708ac12d4d018ae23582676d05d1e86095c8484cd99cd63afc7398ea291e723cc3154ccd8b4e0b1c8954775a4d21dd2664c6d310e5331e3d088570d9133061cf8cbb898a13aa63ac6bd18e932de03b8079065931de03d8c76956704fc5594cb1852a092a471c4c911c532ae64386de87e70fcc29d4c9f852a0a6c31e4c9d852a091a64cc22b06351f7601d87dc992b06ec1264c91859e0bc2643d29902f131de1ba802a8f7b10d42d883750bc51eee05782468cb7196c3de87ba98cf03240884c61853e093a61fd367007930d627585090d121a5c26390f1037230c608c830e98271a74609869d176a452a47dcd1911f52bbe1458aee985f427429e4aef862e2bba611c48907a12d4e3578b5297e32fc41988ba298270b344714a47948e0c22603c54709a204fc6038c0fa20e14f2603c547158a14e4218813f22492d865b0900b193930060ed8b9b18012d3e35f8b8d0d312ce659c8b4e980303c41784b2586662c925f9c37317352f361878bcb81b61a625dac6c118e92e9e078802a97370b44169802a971b0b5c5c64b9389922b125c6c2d9005511fe23f84a6969f2ed419d8b4e9713157c65b4b7981f60bd2266c6c1099a0b6434c4b71811e38f25abc69706152cae199833716552d4e19b90f2965f0ccc597499d866226724eac9d513c215944eb49e993d2277e2ab89de96a3) (q (ReplayFast.packedGroup 6 0x46627b6c4871ed92a7e3628a9e8f6f150c3db52cb82da49da89dc16124f1297e3228a5ea0bf187482f4cbb8d9e122c368913b264600f261ac54918692f3616c8bcc980f0064603423f8d5a08fa42ec01910b9238e36888e2953f1a8c54f4c4586e632ea61dcc3b1896157c62247438e86319a792c78f1e4a119a3c9c63b0f2619028c0c3e7107945ae028916a97cb061c8c04133a3de49345f28132a3a311ec8e84639854218e43814f5b8d123d6a964c6870d2a1a3493a43a38a96192c25283a308c14b1e04d8ab58c9e2ad2962c3f51e314b0e1648e0aa2b3038c8ac52bd8f1e0d1295cc3a31c3b187c70e52838c3e4a0a95bc20306114ad632788eca2c7458c2794de1871e3ee46f087f291130e3c25980e711113f2e32682bf1f954ace94a90ef064d4ac60758158a55f172471982e8a15733cc0978a74a127424c7a2825521554ab668a86551a353c7678e8ece9d6701b402b80b31d654aae0e7842b01614a9e320863b054219aa952c4e92501494e0389252a427014c909520fa41e0ae2950c199021a400a94fc05309d2451c08242e9858e0ba294ec61d1c194a668178fc902463b1294bc21d252b0a8c1034c13859a304a948c6471569199e3228666a51f0b24421510980760e448848084a51b072c40c879923c7478c2e44c65932a180240dc81b186e0e2c63252898d8a3dca943c5131ee54a160c081a09def048c77b4dd5824a375251ac0e501d228d233cc5a10d6219e2296c2c70a594a0e1d191a2a503014c79983b6a4fb0ae41e74afd8036009408049cb80a60dda4bdc6171c19256e4ad89cb01ce03ac4bd49cb9396039457e4bf786620cec5fb4d9788ea365a794c179009605da6f1c051009a05ea315c0d51e510c6e3158de3063549ee32487e0a4f303440a352778096024a801c0e5024e400c715527585720f4a5a1cb2b1685245e320827b090e245a683c649058120ce5c48d068c5f20cc317860b0c123422317c62f1a1949c630c82269e2700a4123824d05423c4a673c86b0bc1338e324823d04f533866738ce119c549b61a38fd301ae0c32934c4c1098a37ba90ad1730c3e4852933c5e10d2a0bca932c38f0b8d498e1d58f08a4c30014028916ca4bf42dc8488317202d4976013801d01fd496e92d80e701d2287292dca5301ca2c0292cc07b090a02c292bc4a522293fbe7ed8f9902423b52774c55719a50a7666d912319e507067f78e0d1ee62d148db8309028e46d40e082d91ace0c341b38365053a19ec2cb86df057e3ba27f7d2510611070601281c11ace05127d6c6890d2e0c32744c69d1d113bc67f78ef102423eb292ac5b50b5e188a7fece0d1ffa49461088364a49f193c2544c1f8d9e307c7334443881e110c441524b89f64926244857e90b30a2442c51e181d6349c26f50518c9a178a1c1cf61070509163228245111e297a7fbc22b1fed3146095870e884f109c25f4b718da60cf24cec64f16e1265634a86870615261632681e120751d560818cd88e47113c82842af930a267419b833b1329001e23880b9087a14ac09b875523c20abc3918415000e0212419cc5110663172923c6630cd6121c320524588424906323835aa47b16448f5523b87b21e3a91cc03507ba018a91bc0b100460f4291ac3db1805199e2d785e286f317bc1bc8f190cce188c1bf86450bc52e461b98b909b8706146e143f98b1e0fe2919c5350b0147ae24291ea83e30be40f8483b862a20ea918c5f90bfe1a62917c3f11a4948ae24180b0a44b11cc149921ea43b0a6c930521b8ade12b290bc1c3049d474622484a89f130f8405f84711f1144062a484eaa11302fc7c4500789160f5a7d4c27f233d3e960c68de49f2311bc1b784169b8f166c88041f7803a01aa089c4fb1b8d003e1538f190916003601180b08017063402c82f90016487c91a924d001e07da005c00b001a044a5e5c0d9179508c611881a49bcb01c4145921e98370fbc3c74bf19af213ec7fa852497cf00cc0314be5801e07c2031c0bf00c52eb6062849a90b301c442c483984a620e215ac60d0de20ad25cbcbb322212e461f58f1896930bbc8b68051020124be4978de4968f3e147c682531f212ce65a48be706622e5a598cb9118360cc45f24a7994f22d1c19d8bac94f30cdc1998b30941b2d2419b8333166526a628084f70d3126764c2899d135119963328226930b26144c94a0996722fc24b4c0bb247125962be89d2928b25144b28a0d01d228224b2c0e501ce29e24a2c969128a03ac4b24f038aa611826cecd9d1f493c067808fa9087e3c0a780c44108763c026d0c6db0d361a7c2ce85268fc710ec60186270fc64c7c20b410780a6041a601c43b2111293e97d80609433166c2934987809e47424adc95b149e03a450c4985930a261a2becda1200e28821f9c57d07e602c25e9c0dd02892c9619b8b2496ef2ddc5e98331180530265ec8b7f06623022709c5a71c2541b607d906ca2bb4574174521184060892836c55120d944d625a80e709b1362602b8d88a06f250c81b4dff8c9a37fa055c0ab06ae484287ec07500f22d3281bd03712790fce36880ad00f601dc1f95037815a008c00f8017004244d4491851307ad3fc61f083df1f493dfe12b82551efd111e22283db088d3dc632790fc90df24dc43780029e3b40dc0918fd495371ad40868a9a9d4312e47fd4e259c4a) (ReplayFast.packedGroup 6 0xc4e2d686bf0d3a18041e18312a4cf0d2c18445b3a06e180c2f092670b6216cc73f43138d7e4c8c5e58312976b0e745da50238b5a0ebc81153438eea00f29a0c69d0d9e16bc2664e57814a395a99fca3708c5304e0ed85b118254cf62df8b0c92db25644df808112d94cee2df84cc8b973c6c2e553398a821b7a99bc019012944fe7a48485266918fe89f803c838b071431f53358986150c477d2d101a214f2186cfa1061d081635f830b061a0814477532f8d3e1b442618698a18f011427550238d3e43c45a74faf8a6e1b6c34c4fa1859a046406782f09cff03f499a4e259fb6048c76a495f80aa431a0dfc4c3037d170e95186051b5e170c951860b078a36aa2e1d2a30c0a36bc951860b1b5640dc2e182030d7e1b141e0932f1159170e2e186e919a5170e951860b1b56369c94485c30a2a257a50ec0d10295257e3e086e9195e34a45f745c3a546369c3e0895f2512266450b85c30a2a273a2e1c2c7096639fc2e191e092bf080c35f92892546182c36290371b4e4cdc4af8e251f4228741e0932e9c4b40dc71290231f5d4cde52c90231881257e6d387c125124cdc7d0895f14620b1c6f8851514a54cde951860b206e408c6d54ef585aa0d1c77a8fd2a66b03d40154c658d7e0a6414d8c64a047069c1b3834b1f770f0c05844298ae614dc8e288f5085210ac7dd4e258d7e0b3481b916d1c4a00141018235061e0f2c08c41bf8d3e1b4481181be8f830d1c3e0532f859a45b499780cf061d4cce5e68c30a66312cc075915ca65f26f40024ad189962b42138c93704e14cb616782ef03c620fc64892d381a20402893c2cf1d05438e96187a50f5a49ca7a9d12702b1374e164810d1c16374c3d280e31ea530f661d855b0aca30f25fbc6eb18992e9615f90e31e612d660d38368967b152c9894b259b563172330c65f0cc202c256bcad7164a2cf2159c03305652c9656b8bf717490d6e32f848306b52b5e56b8331164a2d62516ca2d220d070e0e1824c8faf1f5c0a3927925a54cae0728d26969708ac5a54fcda4ba3eea7d8c2a51f613c1e7838fc504ae3f32994c3190c854c9e9938f3d9e7a10f421d8f3a9e7b42ec2208f3ca64f3cfc862843f21794c963d4817a89831304275531d8f5205e2260c4c10a494c6e0358222a62f482c11152698d2649a28fad1f5044d25364ba894c85e72bf4179497581d6039c4ba5315871e26aa989c64f1bb14a4695a92910271380e7018840a62311c424a4a7f94fe43b27a9c7ad1ea605da987c64f0fc119e63d086789dbb072c0758edd22cd413e2a9904ea1c30b0c1775031857e077481850dd8c9e023c13d5031a44648a41134a51a1c24374295902091ef0ebc47b84ea91030264440804d0ccd244e2689031005508ee4898a5104761342986c16103512e9e07b8ba6a617009411d87a897972f2c08c530986c60c22983c6470a963762815d02b20b6161c82c530581ce462a981c6450dbd350e2a18d42915715c445553019032233a97fc08f0c9e09f297ec0fb23364be634b82f09d5b3ab476851a189661ac42d0838d23414bde7e385cca5eb16848c552f389861f5a978c63b0c820a848af52ef853e485a910c6870bc13896013916d046a001267dc6e919f51cae3958e24a0970c04910854b06893cd68258d1a9e230e24578472b8e56055c0a88f10816f02dc79f80c51e6902de05b80b921494a4e1db83b30c963ae27a0d03f1e82054c80a46a38d4e1a8a043c46f087a12549498086a5db43c427552eb8dd2322a974c6d10d32134626884cf00553d3e239849a8f6316bc3d892a6983f307c01e41079e9e041c2f150518b5e4142973d0ef0c794b9676781211f252d3611e8b4ca46b0484759519182b646441854a33818a48d23efc0790fbd25ce2058f9c8e2b00cc38a465d8cba25cc51952e38ab6155c62152e18b7610b432152d988564b6296fd25b12be03ac4bf52db8f5e33427bfcf7f1df54b662a085730a754b5e17882d3022d4ab61a890b2a4cb00c405d812500bd488e0ee82f4a3fb4ab4690518b871e3f1c9324f0d88ce3c342304a2da4ba28b2828c1e120a13c5e30385a11e2d349e663913297ab00e48fe922295af2c945df4a57802e462a243c487085d259603a82748afb15f44b28a5701ca2c1251dc01f01fd1ec6330835a863b04bc25a87b1063928ae02a85d917a919764b9865c8ad701bc29584750ad528960e981df005525ce5158a3b067628924a4cad7129225ca56bc0e501ce2b5a581cd2722cd295696b8a5501ce039458152d793a2258407589809f5f3ebc58f4a2b86660cc45154a2f8a22247a4cbc38d23c125264cb8a2f01d225224cbc0eb01ca265a96ac211115e09d2969d11909d52cc6147828b20d507c614181b3226e07c253cca791661485e34586830d221a5c90b4fa19f4229a28cbc6950d161a4434b81c3115e465c30052d1828a14f25bfc0dd02951a8e35486a316fd4b362f586b5174533d65c48cf4a2c3420c8b052c7a5224b1a936c2d924d948560f292149bab05fc6ea41f1851e07c2903c423240d25a60c089689f9f11cc7e74c07804a301a09cc5c102714b261f78db8a57310ec7c84be787c22f9a93dc67f2591481632792b8955f1b3c93d41138912044a2a7c54f155d47162a09204848316e41204baf8b5e2eba87bc6cf21ed470e8e191c4a29702cc8a55199805e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164c457886783ba01ac10e4431a66a10c4084913e85fb01040ee86a11b4e488c17782bf05fa465c43392cb06d52f0602983b8927f0e341c589ba911f07746f588668083010430990350b5a450c6d38cef22e621bc0298bf28b670e341c58bc0897b32c410f404180821afc166820306160c3c6d380050696217425e8b492512153470b85b3034e4aec421cb110b3912f616686bf04060c3c67f8fa08083010449f89cd03b61b146d386e910de3de449684bd19a62e8468785a31b5612cc364888f10a242c442142ad855a2dca49fc04103b64a242878dab097b273436286e91ef2369468741f383e623b2020cda710de131c3628041059e32443d580fb107e49e47b991ad03e709c48e28650808333fc4e685e703b61b14374892d140a334c5f7893f1742343c4a085a305921b24428884f10324a3c70c88cf097a01040f94cff8d8a14247b94ab9957233fc5c58d051fee2f826d2c8a321d92bf673f89bd05e921061688e7f24c62e6a263c697098e13143ff46f983c216ae15f82268977069c2a68dc901a205e217ec64f108107ce3d1810d1c160bf40d9828f03e61dc437c85ab09761c02447c3c10efd0ab66548caf154a3fdc5e741dba512076c28a92892696076c28782ad15f916ce2a681a712661dfc15f8027003a194404a8dd922e205e2156c5b3111e076c81b86c50dd23acc8c48da5094a30942a681a712662d1447a82990aaa02c42b98cf3055a334a6d2c6e91d660c4c3628c250a9a24cc15f811d19a619440868da51bb1223e944888f03b6143c57ec6c51ef20c4c37486c5115a334c7968ba0911f16cc81b81db19de45cc90a80f7213d1b1e811826d84da02522d9c1db1ebe1b1c2d986c71ebe076c81b888e8b670e942d9488f99de45cc90a8afd05a6223a759c31317411b1e75986c6a527330c3028cc4a3e347c44fa48418d42077415f91271d06465c13b46c78dd21b1453a8f790dd20c4c5d092890dd228140738f5f0dd21b1c0ed850f1a1e1ba43628cd31ac612cc3fa90b1125a168c42050b185860b24741932d17dd427e1cc8b9a9ebf24a494481db0a2a3d7a7e0ccd3097233ca7afc1db2512143c1898f398dd22e846578cd31e5b45ec5024b9586262e3c3028b949d6749a40ed4eb19b5e18146874b7b8d4e1aa45bd4dd3858a2cda65cd09f1715309e8b38d6319712ce685990b1216a40340038f3883a7006c0e98f2c941b283459c46658cca08925a5c18f08f23aca56ec10905e11dfe3fc81e303aa1dfa3fcc2ef05ea03dc5cd477f974e2e6c17842f385a20bca304c1cb01023c9a279c2c91695111e0758a8883b736ac3048daf03b636aa21ac12b02b9076e0ed898526ad0b9e327810a846f4c5c87d41db9b4e2b7494485490d3e40dc9b38dd311da194422381a7046e0b3c07d877f198205dc09e81da846f0c4c56e928926ce374c223936b0a1208dc58e8af312fe2c845838a2d0e162c2a11bcadd2512374c9b3869f0a9223b43288509088e069c18989cd0d8a0b14374892d140a322c6698a2d021a33cc20784b905ce33040bb817d086a08dc9168fc11d623d7a173c2e70f2e1fe42794a2d9f6e309a173c0e301f20b9c0e49352888f4d9c56e869f251215246e988ed0ca24a4c18986c526d61ba4456892d14ea28146458acb1c5a02043ce902d0fb604ac516844719e5374e56e860b25464a4c3748b2115ba4a249b4936d0a121ba40d3854917de28146698dd326df0cbc1b3536d86264dae3748ba0a6d32b749ab929315ba4a249b383130d8a1ba44568ba114ea2b2c6458081140a40b40958a2d21562fba9b3c60315ba4d5c2e1c5ad0b854d5e30592a2a52740dc2d98cef22e63ae61cf82d11cfd2b6e58e8a7b15b63fdc5904deba45a089a223c40f088d28b62a484c31e9214f42b98a2c95bb4d2c6d3935715ba4d9c6f581e50d8a180c87d8eb90c96451c949801d06ea069c49987ab1ade148c8d880ed0f514d9e9ab8add03ca180c75c864b21f6451c17a936580a60402949d2931ce6013c6e4536382063bea9b0d2df15112b766d5936103924d5c2d686c50c0622b4374936315ba28129b1c385071248246455361a6ae180c87d838506261b1445686e917420b1454480e914094cc61639330a5a31504968535f871231f260cc6ed18314d761008808a6af1ba49ab5359871231fa9abcd0f0c16317a9aac1a701354d4e81b860309d203cc67352b1932a2f2a1cec39d241141965868100a0470134028817c9f6316b41b990649bd71b1429345c3875248222d9c1e50b650c4e2e186030626297c95883a51f62170c3018313206e297c95886451bd61b3c81290231b5d0c4e958831324d31b14266c5151ee50c7e206831e86273ec46d792b10b8640dc30185ad20d2133418992691bde122c0588deb073e0a6c36e84eb17624842958c6c50b864ac49a84e1d8c9a3872189d0690c06080c65d9037171a0c4a958d2b126971b147bc52b1a3124d2c36292890dd2334c61280e91ac634a43fb8bef0eba0d1c7e988c5168a04ac0c992b114e94026115812f20114d4681a88aca69b0afc499534ba512170c2668daf0c124d1e374850f18bd3ec63048daa899b1a7481b86030b5a080c83483c5079632ec1e684cd268e4d243228fb10cd14d260f381d700553ec614d90fb12be3ec29a3d0370c0640ec81281e700554d166ca8c290bc1) (ReplayFast.packedGroup 6 0x152428b890d05da03d407e86a10c46075410b8a0aa18327744f38565140d42d657f927ea163188c106830c907f20fc2924dcf8f1e36b2505c78f2686282a2c9c59305e520fe41f82f298b7373c62d50a18d16139c1784a6d973629b25ddc4911381243697c84ea89b3152436f41c383861362179c6a1121a1b3c1798bbb05de0bd43458695008a4192447c2bf06d51ebe2c488d72642190a179c7af121a30cc5dd800505e6223c1138f070cce188a5ddc90d03c607743d78c330f1e0f4c1ea8dbb24f6009c057864302022eec1b24c2d8c923cc23d7c90d057e1ebc17982ef0f560bd434a8c9d1a8e00746164c339fea148a616c78f20c6190a3d7c523042e078c7fa86cd0d161eba615cc33185a1594615509f840202c464183649e0f3fd478350978f1e17bc321508d895212048fc80ad2651420e6dd8642a08f491c31e50218f1e17bc1344f4d80a60eda772c5fd1b750dc682390211e9a0dc4772503185de0b447834231817608c2808d0b51fba0be483d429185120a4414790969f8f45b493092d31fa53b2e013801d0201313e1e480b0953316545888650921b2434291426184c2440a543c47d09590c3616686bf0619282e2f982b9224a49f24b3ca871532282c54b8e4712cd30f61538356987730f461d92e3189d1ebe3d782f0942b089494a8364921b3fd4486851f142a4cb4765859b06ce0dac10b82bd000a0d5a765cecb24523b2c365905f1fea3bcc7d0c01d07a53c1e94b83649de71a840808d4705a603542df82170d323ba63ba83649d973b2c28f8a1520be1a8417882f50d22085c0f1836b0122165c36f86510f1e118a765cff5101939fe029805505e91ab67758ecb0c4e3bca0e1c6ad107e070a6d6cdad0ca1344687590a10c4e439a57dcafb1a220f841ed8ed09a233b641ee90c0838714942c981c31a221e3c692847d0052166c2c7836b06ce1edc15e932304923bf471bccd119e215946904d118a9216dc4688dd90b261e3c6888ee908c6194471b91429a23164c1b983cf015a13a46d28cef0ca116de6d9806b01fa0bd20e1c1c30432131691482f48387164c29285490d4223440e19193245e45342f984c51a22311415c8ee90b6e219c1768a0319a22b245cf810d1e0d070e292854911a237642c986a11cfe1e3c77484630ca233bc0f291730c26138c3d5868b1b76070c8fe8cff1db60f748614ee98a9201d426384eb01fa024273fc4e90baa32448b686510006369627488418736210267fd0cd218a189c84641b3836633fc8ed45b780f21a842db84c70d320b3c0e14cc38c96042a41fc517107d32a68418c4c907f3694437883f1b4a330c727483f8b26417c36982cf0f56324441f81e303aa03d427384e924f22bf43f086511952108c6d6c09108c50a76774829c99874afc623c1ab06d52f8e65e86eb19a52dbe50285b98dd627c22dbc6950b6e16e4536ce7f05e11ab628f86ad0a4528fe2cb8dd8921b1b3434582ef05e2078c3d7c101004e0f4a3a4c0e710491ab67d088670d5a317c4db8a3f16aa310461b887d01ce04343d787ed0fee3d742aa85650f461d2462381270a82064c8ce836702020cbc02890e11c151ab67d08dad0d5a29644ed80e71fea417c6628cc30c0e20961c68fc711c11ab67d08dad10ce2dbc3568a29021a3fd453a866314da19547f046ad9f4236b45b7887d0fda46143f98825103a3fd482f86ad0c061b34818868b265a0bbc0e4890d1a1e2e3c55e8ff717c51ab625990111a1e34243568ff896df12cc7fa905f13f22dbc4fa4dad992632bc4e7886716e604347fa86631b5a3f826e7cdcf18bd426e2488c88853b32f4682856505393ba68918ee90539420e3758c5ea047320c2bf4f5585de0bc4028911695c3320c256461b871a186c57044d9925a13647aa4da59c1a1aec1668005041a0c32654c44b10221eda57dd0cb1daa0f7c85e41e995f607a4447c88f05e9285615f9223224e07746d28d4689b3144428b8fa1173227fc6548ccb142a12cc35a810d22c613627d0c0051ebf45b416686bb16923834067834c9aab1b446aa4f4f827e00aa56ec5ad0c26482213dc07900ea09ea0a6c14d15b93556326869d1aa93a1e3688d5498ef1c6438282b698234d2481d484190820bc2607c4c3181e3d2251ad2fd20da0e7c0f6494b929628d44cf499d8c6231dc4ce4a1593fe039c53749eba5be496c4e74975801200f24a6c975129a28524acc297040d240e4ac89eb12063042420c6971081319614b8c6484773a1c11d4f2d8aa64a42759c0c51e9d33ee35392cc92e30f644b841a38186068a67cccfb19f1321e3679306980f009c60345b18dae321a1cec5b107390c8619092ee8a9f13142a74deb82de139c08147d58daa09f43ea827a977706ec5dd4cff850644da48bc9170c791f8e23787e286f3122c1bc4b49859a2d22122c0790489002e147800a800f062c003497187c225c25c6c64923bd068e0c281a294c718645c64a39a106426a0f6c1ed0ff1170e30985c292b328e44ac819d14c5223e0298d4690cf34e408d82d305e107ce16791730d4207ca2c9d22301fa449c15f859310ce33fc457888e85fb184c87d40418082449c02081dd0d8a0bf430c8da724460afc6d2859303ba488c15f8da50c3233fc6a389330a4d3696025804525aa087267fc2bf244607745bc80fd10ce024c96a459383ba)) (q (ReplayFast.packedGroup 6 0xb3c07a81f3014a01043bf882703920bb42938ff506ca17fc57086c706ca1a5464182ad0cae26dc1bd84fb1fde1ebc62d8ef10b0a3132156c3650d2a320c1bd87af02d23ddc451838d0f9217341f183e5102e207c8c287f50559209e78385268ff301040e7c50d1ee503d60f980f5039e010410b876b8a4e139635c86cc855b2ae415684df1d160d363758a0485e74d7c65141cf814a01042a880fb25fa2be41788e7f05e60ed41ba82bd05a609b40e7932485230e2c1c68a9681eb029402081f316f21fe42938ff5057a0f1c91b40a581ea1a4417780a5238e03d607a903501ea001402086c1059a0d3414884e5061e45b41b585110d42083428489cb0b362bec59245f9a312280a272c041059a14247aa429181ea0d3402085090d820b340028f5504120c3a07ac0f503ba03d41a681f30522139417882d305a2010428881e5137a0f2c44944e5869a0a440f980f5008214440f281d509ca224a148c1f30522010417882bd01ea0b4c4de856b878e02c2148c1f301ea085c15e834d03ca014402085110a12040401383b7164a467c57d40f580820a4415f80f4852321bc17a84e5206103d607a82bd05ea40e43d582ef05a232741a6886f05a61a5402085110b0613b41708367032646bc0708d0101620f348cf83bb078e1b1c48e8c23040e248c4728afd08c6190c1af802d0c4617042fc8efd10f233fc413805b1e7a259c3b58f2f200a0a4484580b90ad51dae144876b0dfa095c3138f448bf301041a685111259029601e87790eea082405244e58d42243402882ed03aa13942f685f90449243611385f504390d36020890d000a0b343608f730a1a38347aa834c921b3dcc48680410d721b3410b8c46921b010428687ab05ea351c00e88411fea0f42472c2ef04460b4410348938c462852420cc831c9d1b1e73f8bf28bff46bc96b45b78b2a12ba273c52b1dd5139663a8ad1005509a61dd891d04d1131e48a92a6861b3c046ce8fa2810f009c1db404180820c3404384c70a3e13944998553168a0a6470b81a71622167410b8e6d1af113965a2893301eb001407a44c7a0da369497e408780820c3404384e520be131a272c9330a9a069c17a86c71b91131e020830d010e24cc2638005042e3832263c04101ee03c41868087168a24cc2a68e17034e1a84263826d02f232ac13786510632139473685070bc1139610b8932898f2d1449980f58f564afa043c041061a147c829855101f64bf40438b79146a2be4178911917b61a4407a8dd915a64c943db821720460d92186c0410d4214940d38e170a9a24cc5a2852301f64bf4829817d1cfe4b044398da51add0bce83680fb1081070e2a885530761010617985b7008103d673f807b06ea29b2020c4e509ce010407a800505de089c111869705a20af4186820681eb139402082f303c607540e185ff142a089407a802307a503d68b680f5059a1b3c35084c706321a6418283648bff13940e182250082139c179921126ba21bc263830d8f1e16d436786a1246217fc77282cf22be190a0e1c2bd041207540f184e509ce070c02086cf05e61a84186886f098e29b42dd8c4f0bc232741678b50861b45b418680f50b5636dc08c82cd061e1a1c2f045ab9fa60d1c2c9cc170611139e0ee85aa8387139402082f320ae145c3668e6d1c1a470404381c303c607544728867121a03d46ba81ab1226139c61d8e4b136d139e2578afa89cb010417984e70b2613922f8c5f10439139692a86cf0a4a13a42728c871bb20bd48b69223192233bc52b914103aa085c7ff836519061eba41fcbbb13e1139e02082f30b26495441f86670c460bbc16882f5000a21bc3d586cf09ce37643248893043a327484b48938422427a41fc59303ca42c431182f303aa078c4378a6d004e085c35085250a9224341768a0a8b2701041798ff50b26001417787ab05ea1a5416884e71e0e2abc64e85e18f1e420a2c9c2f3042e0dac1bcc5170355070e85086cc81fb1e3c6dd8268810f1b3434584e905e101061798593107e1524043800505de0bd40f9869105a203f46ec8a6d00820e6c75c865080831e3c02085e1010e087415e883f05e6152417786911bb2088c2c982f501fa024434b851705a21eac126889325a236b41bc86131aea24b42318cff1dfa3cf461592eb03850106043883f05e60bbc34b85170f56001443388930b36163c3c7919325a2010449b4bb98dd24c9c64545e185e620fc04382ef0a921a446ec82f501fa1a543d580050b262ee42f0836505460d5a2f0c2110bc2373a5dcc83f010e0bbc348859305a200140f986a10b360dac1b38297252a0bf454c4937940638dc725477798da32342b28c72810f0bcc0438593107e01543bb477b84060c323bbc54909d245b417881f30d222e6c6d28dd9073e19420f9c9370005021e2c9883f05e6152448680fd0a2e43843bb81e5010e18bc3a58dcf1bb1021e179883f0a92243407e808703ca1ddc87084e30b2607cc112878f1b5a3b046ec41f383aa09c4176820904020dac1b28f1f06ae07cc89d42718492093405782708eef021c41f859b06d60d9c14c886f233d021e87082f3107e15244868593216a439c0f285170a92160c350878f08c619444768dd9235a32543a587770ef61d4c3b987791e6a00ec1ed80b91772021a873c83f0b360dac104830d23254386179883f03ca) (q (ReplayFast.packedGroup 6 0x33bc911916d05ea0bc4648886f03c61a44345850f0f922e6c07b8e6f10ce024411883c106ee0e5c90384a508c6103420e81e5065e13cc1dc831c86ef03dc32886df0a82165c1b3836b065e085466c9189063908c60ca922301ea0bd40f1916d19220bc407b809100821a2c7378cef03aa21bc3e4850f10ce2e6c16986950d2e321c1e0823104e310b49684231829608c4138832f063a16146ee8cd884e309c41b342318462320c1b883668463079446b86570c860dd4118837183260f5a118c35906d6085c10a8cd9102d07961818364832b03d402085ff03aa0dc40ca8b451c2e2e9c1a58376832b0dc431a8b49003e03d42ff82ed1eaa0ef41a580b101aa06548e2854b008243d47ab81e50e9618cc0ee90b50392038c287877b0462109423183850e3d10965a4801f00820d2c87a84850b3a09c60c98cad140629cc6788e4717d908c618986e91ef2309c78d84ca832b03d42ff83710e9618cc0f281dd0ca20bb431a8f55077a0104287877b0cc606541b58009147d06562ff81e50c6a03d41b882ed1eaa0ef4020850f0ef607543a586330cc62d240ca801f069643d405880d501a2077413890b51eae160c1ec8359042e08541b18489090614fc21289ff126e0c4c1eb86ad1a220614118474b8f923f1a31ac7c901e918ce2ff81e503ba03d4643804106e23d5c17681d50a2a143c5a48f55003e03441de834b11ae02c496c863306d6064c1eb8ac9140632246568a731a1a222466843d787ae4622319c209061e1a1c245862b8906190a1dec36504120c221b8c5ff03aa03d4020886f06e22d145d380f7077a16222c2c50f0b22165c2c285390639161628785910b2e14e41dcce3707710f5e3748bef14ea33cc7238cae86e30dc41fb8040877332b45cf92db14e50dc62ff81e301ea075443787c9020203440ee90b505da3d540f2804107724cb4194832d190e090c2c490f5032a0f5c28d8483078628541b18425140617fc0f280f503aa21bc3e482ed1eaa077485a83b9265a321c02081e302020344196824321ea06541eb851b0652162424183c3142a0d8c21291f106b20dc2212c4c5264e44e21ebc0f50bfe1f240ee83b9265a078c08080d105da010419686d30d42186410b862106d60f5c31a850f0d862c321ebc59711d90ee607a85ff03aa1f240f2804107720d940f1810101a20bb40ee88d71e3e0a8c11286210c32180c071850f0d863bcc643858501ea17fc0f181d50f920ee41b2810101a20bb40ee88d706d63c7c151822503ca010430c86210a1e1b0c7798c870d42035485a87750d32165c6ec86330b360ffc5dc43b98bfe085c15e81e301ea21bc3e4810101aa03440f281dd00821fe421283d70a720ee21ebc50f004e165c1b38c8307ad10962c892bf06cd0ee6020850f0a361b0c85a810101a2009c1768f5501c61a84315859b016210943a583b9190e16fc33191fd0f0e2c323a5c48308c64c9c89c87ae884b010428d86c30202009c35084250772321c2df81db0e962c32212c48308c64c9c89c84248c57143c28d859d094a0fec3154817a3e20dc662a83708ff3010443782bd1f751c7e4968cad19e21c7c68647c98a2a01022ffc0f500821a8417780050f561a4434586950a2a03dc83280690bfe0014020927120611ebe21285848ed74c9c0868c6c863b258486089e71322274418e899a8c5724dc97592a31ef21ba41c78bef2156403a2ffc00501ea1eac05580410d420bbc34a85150d161a4407b906500d20af405883f507862392279d095125a3de43749175254623e45d084f317dd109684a8f790dd24a8c53f8c8a81ef2d1495f893281eb010407b80f505e103de02080f706bb3d5c7b94235884a12fa07bc35d0c5603ec07b81d50bfe08d402085210c420fdc50a44f38b4613ca1ffc40107fe0892363cc2f0a7118ae11a8c468bff010430a8f728b0b32246868d1525ea32b22b5c38f1959132e68b8d651a1d0f9637589fc86332e843758b8a846b03dc020831910de08d415e8377877a02c218cc0f7042a21bc0f281dd063226f442e80d501a20d741f28f5906c6162424184890a7e0dda262ced92082048c7ef43e586ba0c640208f730c2a21041eb4377853a392c5b7435da50e010218cc0f703c6009c0808041055b14647b941f3971220cc67a855719a903de177804101eb1a2c7378f72814b36cc2624041808236cc262804180821a8405280f5000a498407b81a71c2e15344998b45069607cc36a8cab04da02c4588857511e907ce5a2834b1266385c8b680f1059a00143508873182609bc3bf8c01016216ec2ba8a9911e903de07a80a520a600140f9852701ee38320f9c0f50082029482982cd000a1a840f98023015a149c70686c1041a0d7418741f381ea0b3402086c1014a1a8415c877e81eb029407a8933168a0a640208e170ad61dfa07ac041014a03d434882f101f6149c27282ef01ef085c77440f590de03d4052877f03ba0afc0148b79104d03d607a905f014a03d451a852681eb03d40f980a500820ab417882ef01e203ec07b837701360c6429380f70d421ae41b5869902c245143154377814a0ab417880fb00821dac05282ad05e203dc07d80f105de03d40f980410d420f9435c836b06ca0ddc0b7816d15c21f8411a84cb120a1a6423185bb0ca10f96350862315a21dfa156c0410ff21dac30187f905a2) (ReplayFast.packedGroup 6 0x153425d931c86e318d4362871f06d60dc4291872d8a8222aa38fc34706c909c694482710c8a40ec2d78667074a08c2138c6450d9e1a74439866704e20afc1d0827c8d5b1b1445683c79ef227ac30842718c8a1b3c34e88730b5e199c90186350e6240ec8a386ad21aa0d7c1e3819504e20af4024821c8d5b23b48d58fd28c6b18d49b543a7874e0e6468c466d9a3e093c30f90d52159197609e911a8c6b1b147b985cb0a9a1a7431a864d0cba19b46d387bd0dbe23b401e8c3d00130afc004466d8c6a269c2e5465d8cda18d632e85cb0c6a1ab46d381a7099e1aa43648851014a1c7c37488050f32153468e8cf3191638ac071850902ee3f04833471f96162bcc5908b1d12fe1c2c2848b068cbb18d435684cf0d521b2442885cb1b4e1eb43cc80a50cba409c37ec4c32336372c6e4465d945a2b6a31ac5cb0d5a369c0d384cf0d521b2442888050fde153432e86c526961ba449692eb0c6a33ca32ec4cf014a1aa436486ad0b96369c0d3865d0a9a21443d68adb0f5a1e6471580e302ee04ac50092730e1e34741158aca8d5b19142e5869d10ed19b66aa85ca8cbb026c0d3854d180e05044d24635a1ae45648b3463381d618463378e9f0d9110c692e84308bc30afc4c2864d0d3a13642d986cf0f7a198c4ba45cb899e16ee05289cd0d8a1ba44568a7517421b2442887991c5a46222c9cbd30d8d161611e891689a326245d54271a28e43541d984d104e115ae5c6804f19c513ce53d8a0f150638b44b744dba60a19b453f44c78dd2131a267c6031ec2076a263ccaf14fe4baa25bc18f0e85026604c8019028910960408c8884db378c86c404d809a09b21f6c61120410f5e2a48cc0872f2aac0408c6c859b180c52f81da81eb1fc443e40f189a2108c1f68ac502ce204471e40a5872e03d405282cd22da001407883d7145e1aec366820d186110764779107021214e21cbc41d014a0e5c7af83d6878f065405784c6872f0014052435f83f607fc0ca43338ad6322217ac6930b760ed427542f1900239a2177c5150c5d0bb641f89b685a7164c19442d18a2a36aa085c6470215091e9ac8c5684630eec3a0863a840f49ec2f041e5815e081a0f1ccd5140e04345d141dd8f6e27520eac01b0771046e4d69315136503561e392a6814b091c1cb80d5014a324427982cf01ea091c4c5854d0cba12da052c4f3048e03d41a881d51b4e198c052851b141247f485c40a581aa02943bf80ad09e60f42052c0f5048e1094279824701aa077428880a5099e18cc6ba8ac4814b091c0ee851120be009c0ea80f506a213cc06a854d0236029491182f505e24c9434882c30d1648b436685171626180c10686510462114c6ba87a901f6263c80686fd202214ac4f240fba5ca3f52052c24703ba144482f81d501ea0d4427980d50a9a038c07d80a503c63a0c17781c903ca1d345898651232618cc1b98d7508c605b42ce4231866629e4506858523422b5a0f1c24703ba0354161854d0a2203ec07180270236417c07a84f3096e18d48c9816d02c2164407a8351029e18cc1af8fd5201a033459c41dd89e6075433180f51b4e47f46d38a0906a242e20eac4f3048e03540ee82ef05e207540f180f107ae146c49181dd048e0f5c28d82ef0a22075474184f30b7608c20f2c33314f22b5c1c684da83bb077406a84f30d2a0b4412383d721ee146c11841dd81aa13cc34a8e3b0efe007434b82470a9a172c0ee80d5048e144427982d10d9e1534350850f0d5a4c0c31141dd85da077416981e50f524362356c0a5077113ce07a84f28b9715346f985cb01d9197612380f50a223092216c1410a8e133c216853c85e7206c1794657815e0d5231aca79066628342c285a109661ac4701463380f6172e1bd877e846b16ec789823489b729e41998a0d0b0a12cc2d085cb09b517c634486cc8b0b30245a1833b16562ea2279cff51849132e2f88226884b146c61243c193d232b2199cb7716820ccc19b8b288773089c4ac822281ab035412383978a360f5a1bbceb11a410cc625286472229035605280d4863b132c50141e998de2d7419b8bfa81ab035416780f519221eac0f1824707ae145c08080d11ab905362a4859c81ab035401180ad002e007c07a835103520f040808b35048d035620e80f501aa06a491180e31d061a440f480f506a2091c1eb85111fea34e459e833081ab035407a81a881ab03d412380d505e20b4c1eb85110236336427a40d5848e0f5c2888d3901ea0d441bb86a1048e0f5c2c2854b0bfe3fd42888d39083a03d41a884250b1e13cc82f8d3901ea0abc32e8a79072e0c7472586cb01aa006400e87ff0c661a5c1dc814d0a7118ce3a48ade87732ddc5978b4081ab1a846a3810101220bb406a85bf07721a622ffc6cf0e5916161eb82471fea144469c905f01c603d420e835106630cc42c245b38da24ce22c2c35106ed0cc619884f39e3a13d2198ca79141a0c7427985a10b8e3c5c1c685b316b60cc45fc44f3903e1fd47f38bc48997182c4fa44b7a32610966bc859c883b091c28b83d781ea30921e0c4b700ea01dc66c82af1b9a218a1dcc3510e9a1d443b4875302a619721cbc2af063a13121bbcad71e3a26da0f2c2cf17363c4c0f2431d941a181c53c410b8d9e042a123c0f5123d08c61ea87bb0bc1079634a823517350656123904681eb03d402086a1032a)))) (q (q (ReplayFast.packedGroup 6 0x1eb424e44bf8c8e18ec3ef84be8b27369c219c0a5086513ce2a38ab30b2510ce94484330c1636ac2878515103513668d9836688670b4421984f30d3e16f4047864f2512069c2d884d88b7b0b442de81a7251116f6279869f05a210cc2a985c1251214542de83850736142490986a31b9205dc364845f025621444399301150116f627982d10d3e10cc79685e109e64a2428486a309e60b4434f84331e5a038c08586c910a220643cc85bd1c3244f43748c628d530f3c69286fc811703e404545e18aa617840bb467188c605b478445819f2a3e3c7c58f991f2e3e7c2c087e28c7f154c22f90328bc3360478445bd963a4a346938a8a8317062c7d9818f2029062e0c3818b1fb9160606280bd1da910de7998c29086d14d63428c0489e71b147b982d10866154c279808f0c9e069c65f8f3089e724a42798851251a45d2279c6e90d921aa43388a84893b44cc8ac911088671b147b985bd08660afc3bd849d09e60b4415f8b591c2e12242c444f385a21dec6d588f50a12123c35186c910aa1f2c1f1838b25d512763b482d10a9a2d641978c8309e61ba41ab829f0a121a8c2c086c90986214440c87ad093a072413a85350f620dec29e45358256059c6a18385119e2c748888bea886716f42e085350ca20b4470b877b067a2dc48d6863f086600f464185e08c7f23d4279863e8a6b16f416885351c2e0af4058919f0dfb122447a45358a6a0b445ac877b0692385c36285890eea04f419286fd11ea123424286e90c8616d484a87ae8dfb12048fc908d0c86006c07c86930b6a495494a895f220114d629a85bd8a2a1dea29ac2d11c2e1b1429a82bd0b7a02c42dd83c70a4519a6261877e8b7b385c95585bb8cd21dd229ac2d11c2e2d6464184f306ae1dec14f82a70eea178429a86fd25c204fc32180f90b7a00aa279cc83095223d224ec8190f3238645ce8fd916390b466d380a50d8a13cc2dd860b03b60b446d58f7304a2191c36783590872160c2a58769094a1b7c08189eb1b1a0afc6bf80c5056e1e5424e42d1a51216ec30582d10b761ba453a87ff16422b2c6798edd195d1ffe0ed84f31aa23ce45904671839619c2279c0a509e51d46013814689e74bac3628f73230e200427984c703921b143748ba11fb21e7c3fa8fbf10423de2397c0510e5e03fa279c6e9125213cc9444633858e374a279c4f3098e072436287508c13331c7ec44dd871e137226dc5b5169d131e6d38005800a4a22148c9bf13920e244d9411b927e046a002c817052218cc11b86c5000a14543ff40058c66001404b89290dd24bac8ba860914e90a4614886330626001426d82bf0a1e131c3a6c6191e41131e54f84c689b71d3426d42918c660c4c00282370d8a0a443ffc2bf0b320d1c3ff91f504391ffe15f830100d630b413a801b18c10a4614884da8f5f1ebc87646119e222b92148c2370762040c374857d1f023e5430881cb05222a4226dc6e9160a2bdc51084db130518ce05286330ffe205c410c60b05a11ffe3ff881b9e7224a23ffc7ff102f08dc95147ff8c66182c9a34633846e18cc28480a5102e2dec66387fe902f18cc279c0a509e61da440089cd0d92214440c87991036233c4108515102d20864e08b671c5a292240dc9ff14de38b45cc44f3939a24a48768799251a13ca40bc38b1b55200605289288e9b1ba46578c8b14ea2b2c1c7874c8fff27d45348b151c5a2e3a319c237014a1dec31947b18a86303a17cc6450f6104ce17c81328ff313b467d420585b208123f8c6cf25e11f8e1b787e28f7b1b447d745938b26244a3d8c0af0f611eee0a7894882670a3c09947af90321eec94687ae8f772bdc58d8f1715d51ebe5608a951e2e2a82319c6e90c6632923c3c8cf1d1e344a3a8cf7905c20e3c2e688210f421d423bfce170a9a10a4058477b939a131a3b4c69f0d9e192426c47518afa0baa3a6c0eb1d9919b61c7838b187118d61c785cc8c6729ac3198b168bc31dd42c486688b2701dc03d853a878f15cc21587b6858312cc7a3429789723d1a138c223052e0b0211bcda7046e49a413843a78986350c07086c684e30f1c11b82710c6a187c2c9864d057e38747e58e2f1a4619b41d387508b2708dc1e38635014a1b142c9834b068e17841b186f51ee61d2e058877521ea23d42b986688bc31d341e34593878e2d1494443c7a51208dc28a83c686e3130c2a18593265d08de36282371ee50bf62a8801901f24c9211bc23705fa15441b882710c6a385c2f082bd0ed21dd46c080b1085219a63d4933709750bf61b882710c6a1d2c35f861304060bf43348fb08e971b1411b827106e218d415e8f731c2e02c43a5857508fa23d23a5c1a7118a1d2a3bac1a70a9a22623a5ca9f0d8a1ba49a8892d1ef22c949758d1719a62fbc1c48ccc846f18d411b874a8cd341a415e83cd0cd108de3098203046d1d2e1b882bf0e951da636982d5068e3d94169868710691d2e3628f7304e218d43a583c78c6a029426786c5078e4d421b8c63506e21d4e3098f2087970f2c0154751915e46e46918c6113290dc61b8874d8d8a24cc7b9437184e218d41b8864d04fa0c0413b871f115e08721b8c6c51ee60dc413886350e9702942678509153e0b4c3748a0514ea2c849958bee8cdb0d2c1a3866c8e870d1c630437186e24a22169c2d5068e359c46e82d286e324cc1b844bb834e) (ReplayFast.packedGroup 6 0x4cfa0c5ccd9031627d2078c0b70d7617847fa869301e21d24444418b8a2e095a078c8630b323fd4349815b040d02de35d85e11fea1a4c706869b0a3e21dc197834b114618fc1b8833d0aa202c448b873d0cc61d0c449830f058603c412882bf1182223c10e81c904e602dc41083a702560e140c581c902d22c3c7a8418b963a47ec5f440b7895e02dc331846d0af6362c0c58a37053a41ec8478efd00b606da078c6bb061e0b64706851f0aa2245c0a785e10d261a6c1ac81bf01e21944408857b1b1621040c592a5053a3b5c85f903f1c960bf239ec6bb0bc23fd4349864911110dc645788a30d7621dc34d8ff51226224c18782d90d26147c1b891b50af638341ac8c4706c6086c3c5903901fe00b414e818b1dae40fc7a08e4b0e79245e0358403218d244e45786930d7617847fa8888914721dc35d8ff50d36228a3c5c57b19b2275476b903f202a1e2c7cd490da53a3dca47cd1fd0cc62b245398bed125a402467848e3865e00f20dbc1b70512494a470c69d116521563758a74811b074c0f092830c9a2e946ff808d1f961a7436081fb03fe238442a824f10d60b544718ef491c31a7436785af20a2255c5da41158d8204520e9c64d057e3f2c6ff859903a60e848288742910319340f0869d1f962e9495486de90ab3f2c936824e906723142dd472d82323eb488044258b5e215433343ad8432178a1afca372326203478142358d3a21bc28886c111ca142452a810306be08d416a867311c23bd211aca730e5a0eb477d8881013247f43318cf1046a3dba1d6c42515910d7e43788e50a12040c2888a550d3a152c32588ed0e5a071c8fe8663236a3dbc6788a73046b04bc5f641c78a961a7432588ed10de16bc9a0883306be08d41d6934905ae071c6c78a4690df14440d38933118a142415e8303102e15d467585ba874716341d1410b834e23145a2929d021621ba303c0ff08ca009447c439b8736181c29149058c3e145448288fb0a9a24cc5e182d3057a1d2a482c69d120923ee7ab8a5502060e8c47d8acd14ee323404080971df523ee1d18f5711f6244c3398cd114062c7c68a8cad17da243468d49139eae295408188811df62b242128a72877b3f4c1a38c1707790e8e51b83a2914b1b3c322887290df19a48fe88a519850b4e34e88ed0c8a0b4a30dc8e510dd181e303861a921b25e425985a716d51cc62a4869f11da191c1694399975e1cc49a083992691241635f8a63040616b48348cbb266523e61af9267032923be2d79046873b184c2d6839d1bdd0eb611a802b26920eb433348e5a0d2122c1818753840616b435f869d0c2641a465d8bcd09161d4c9a4837314be4c8c1b248e18b5e238a17ec0350e7906fe35d850d037e17840f780a105f922ce2a986f690ab43540ca4825a31e11940bb4823a53a05a23f1c465061103c62a88e8701e21942315c5b50cc218ac058472ba4ba311218bc075002e01e40108077117e22cc0f7872b1efa3d8c7bf831706c63e0a3ebc023003e248a30dc69b0a9a186a3a4c88f0b2e2aba363c12f222119ce7f686c105a50f1e1e387d68c371b1c42a4607834e223c367904f1045095e4f585171c1a180c2888f571fea029412b883511c22394470867311de181c3f18c43104a333a303c6070c3616849578a3117d21d245de48ef8396239658e882515cd19ce3398a95158e406455646738c0e283c54987491585095e3498517014a040c35d85110bc238343018f571fea1a6c2e088e111de085c64e88e5076223e404b8efb04ae19cc7c2838f15e5095e0e5825715e60e3c7c648ef814a3fd47ab85111c1a180c28b869311c2040c2e088ef076224143398af3071e4bda339c90d0ce619d48ae490da55e462c5e349059fea383430188f90d261aec2f080a50392072c579838f168e235c1b248f9953a462c2d08abe91df1a6c472c54b0bfd23865528b0103962f3c95785a1194d1ffe10180a50ffe3654533822291831664004864f0fc2211c44748af8356223a08ac2d9022922ae92e83d291470bfc93a486f90de0f4a449c1190b7e2f2a349c2d5068e3ff21f2c3e513d90dc62a1869306e1222646b820690ef3834928886290df49742a7486799b2280a431cad5210d2156288883512660afc18185bb09421bf2363c6d112662d1415f82bd15320d8c6cf83028d271a4c7a58c170d8d21062a79263224920d61a3859905a50e6e0d38933118a0afc15e83030cd22c4437e40f18986230407886c707363d3a419c6470842128478648238a2238340d38933118a0af410885bb0c7e1dfa25fc6471266453c15e83031622108425f88f4902f24cc15e88170605042e3b481a7118a042c3344811a6120872334c933057a19a42dd4607936e276c4e789ff0c0e27e231fc6bb0d36108e3498697266503c66a184c30a862304079802b084603c43db853d0c7e204423146078d62181c47088231ff11ffe16c80cf0ffd186e55f8cc518b22c640e5861a88d31e3c79284688cdb19b463448279a06426c62e482189861b1a40dc55302f5205e2a684290ae6132447a90f50a451ffe1018ff28fc7186c5df933114811f7e02881ee8e13195438447cb9a562c7226dc6cf09b509e603c807504f11ec698b82232636011488047af8436086497f4795989e28923bdc01700460edc6fd460b80f225922f0c02505ae07ec61845bd8f32)) (q (ReplayFast.packedGroup 6 0xb7a169c7bf0eb10a2663f8b63066e2ff212bc9f3131a0cdc4d1424d92a6275a105c6d306a200f420687b8810f006404342098c9643e20fdcf7b1d8604847e141f38a9a1a6c87b85ff01290656141841283170b648ad414d923e031605b814d0b5603141ec861f121a14540c58905062606540e982151266040c14441d3a50608da0cad07d0d3a0bdc11282231db236dc8488a1b239e1c448cc8f4315fe22cc026418ba69a48140e9410b992a12f2062c0b7253a148c0a6810b016e16ac0628549110223940c581e703e619a40ca88ab186906562a4869d032907ce34e86f68317152434e86f7046d031606280b6821702dc34e814d03be031494e85230216062c6d987b0831702dc34e814d03be03140858549122d042e05b814d018a1524440818b0446239408588ab0a921a740ef9101032b176c36f418b816e0534062929d0a9222042d5869d03be184c085861b0316075c0f385d10bae176497681090c0e497412682088317184c085929d0a921a740ef85ab043a0af40c5819519620c1a0cac5af0c8a065447b918c8317152434e81df2202175436f414d816e07ec101818b041e084c105825700d24a0c11b814d060a24cc0e988fa829b4a0c11b8f61253a14541d290f103e64bb4673814d01a20e0a12bc21304163d841078203253a48b46ff88dd0a463d846ff929d06ba198c8fe90931591062e05b929d0d3a062c169861f0df2095c0818521034e205c459883285a702dc94e8523016e4a7434e85250a9222041698371116619a21b8c2031156062a1aec2370752468a183c431143a23e217fc64511dd082620e88f8831707fc05b929d0316187c37c82ff060e0c4c7ce85210412069c5e188c50e95082694e861f062614840ff8945074608dc10483bd1b6a3f8c2024307920a0c1694e852085ff02dc0c58257a53a13320c5c0b7253a062c291422f857e078497f418b840602dc06283d707a5031694e8524816f02dc0c58257018a08bc08187e312660d2c18190f50df908be05b83f7045d0a264f58972845f031412b818b016e08bc1a590f505fe0c0c37e80b70316095c062822f05fe0c0c2368363057e0d2c87a85ab0b063d5c1ec8289062627ac7518f991f3a085c7c0800508721c52144c46d07b229546c18f871d463e647ba81df05121d541e183a68513360c60b8307023221747b4915f1f0201bc0bf8f8b00660a2484442ff816e0314159c3f5044908be1ac8b450612305c15982ff13d60bdc7c38f931ed208bc7c542ff8b3216ac64e802505ae291a159c59906e20c22062c2570316160c05b8f5703f607fc10180c502063ccc0a7934d102e24cc2a681a7168a1f7c88f820f118a209417f830509761d2c47384bf0b7e1a646fa8d351bb60acc6d140c583fe07ec2c183d906b20d74107893321ea02c423683c7068e27ac7c78f99018a2eb43f48705056e442c12888d71f150f1e1ae820f06c90e9e52a89fb13a2266c4fb898113ba12cc163867922650d760ff835d21ea0d1c48d85831eae0d6417b83a706260f1c10883631f3a3b647ef90cb19b2410406480bf1ae50f1e49989eb07ea3e721d3ca03163e2fb46688d2919590d761ae8313168a1ab21aecb4503fe3d5c52a8ea306ca08441048f9d1f02160c1ec90f506063e6423680bf17ce0b9e38d87eb0935095e0c58515016d07ce422836a83bf1a24211414d8cc615ec0f9814c83170d7405b414da3fa4342078c2f7216e42447ce8aef202d02de0c582570d7e17841a380f103be223c46b8203069602dc1b583030c560b9c7f986830912148c54c814c85cf046407881df01b6305c23280b70a461a7c2a491010dbe05dc88c845f125e0b2e8c38a7283bf095c101818b01e202dc1b1880903be48a403584030c7d077e0c5836304ae1afc2f0820301e202dc10e82cb03be0d2c29182e7074e3fcc16c8794874f119408c911918690b2e1b1880903de454c00c80510b01095e0c5834701e202dc17b83a7111e13149168257042a086c317806b20823d0c00d8019008a235c08c8f9d19da0b2c7ef425784ae0f1a262c257068e0bdc26283030c4618bc236907d04463b64820805b1b6e02ec848807114360a24926921f030205fc7ef8c17202d1316311822484af223c1a383591236056c262922d041e084c105862f1e864104848825721523f7c82e828100b2060442d44c5868e246c2c1872d06b20844104862f20823b647ef84c520ba02ec019818117051cb61a3888f02b6246c0fd86230c5e089c26280a1080a25ba31fc0190b0304647ad91010a450e9e0c580b706c60e9c1e3c62310110e9e0c5830505fe0e6e8f9927486e3087408c8025003207ba0c5c18b06cd0bf680b822f2121095e23683d4831702dc291869f01e216442cd825703161afc10192b1256d095e914806b0f1a0064396418b81e215242cc8b45016e0d9418186230c5e11b485b90cf0322095c0c58fd3106a1cc41e342578612088c42e811883173b64865815b0412424482e8071051600cc844880d15f503c629280b78d7638347fa85e1016e0e6c28b80f10cc621dc3a1818b057e2304447859b04ae43cc10c827484af0ec43318103146e27ac0dfcdbd0b01062e7fa818b036f3e84035418b816e0e6c07886bb0d363fd444985170206062c45180f10d761a6c7fa8893016e17842cb859b0dbe204432880a12102) (q (ReplayFast.packedGroup 6 0xf843668c48811b4b2c023c45d08be1b7a009c01320ea011c04680a91f92016479580b9075240bc7078e1108063b140908f8700a606ec8398255035206bc986814f02de164480086df20f603342388007031241dc83583750c6e0a541329085049509561d4902f002641d4023808d01523f242018ec502423e1c0dd84e904aa2d142664255808e0ea4817808d1f92383c00990750152100c76281211f0e06ec83980591e5602e470881ab029e05846b59001019a233483d8471000e062483b906b0c6e0a5413283bc83770a641b1835481530c247e483a9205e0d8c0d481af0a9a383c05282991c22100c76286df0242341c7c3930d01e20d4c01282651fd5023628184651f0e3cac60b900102aa0464063801320ea0fa4054878f20f6001c83b4047802641d43c6801320ea089410e85d900aa3b140528e0f1c220ffc9528f8702423f241b980d90a06023402340139e5602e4220801307b20f741ed8ec520fa0864035821b209a0074837825900723c64392907f0e0a0a1c15840139e56110401d8385091e004c0dd8255054201ec83b846306de0e4405284d5003e005c45a810501d23e1a150cec5088202e40e892390e361fac24b425580263b1479587c7097d06ee0098ec520de3cac21884410e421f4c3f2853100723f3c1288255209a41fc83581bb0c720a8412490770c4a3e42023d12907a5004e79591c9002e00740238045209a3e1c2b683f720fa1714220803b101207442c0876d0f8a0e4c00983948b03110405c83a9205e1c843f287dd092a053c2c181aa8adb1104205821b20de00e439387eb1f9e3c6483f45598e8a04a20e8c47308e241fc721907a8027004c07481d087530ea476285591f92047c5d88f868ad71104884455987523b14290c56d2721100e201840100924c6c10a88088753064c02e83a8899b029408144cb837e41da262c0a5020912fe38d919881b303649c844bd8a521d6209bc137019a3f22233c46f20ed10de2398496886348fc8cc44258b1640021dbc1571a623c121d4d299024a2cfc7c3419b938e066c4a8425b84b647da1d3ce3323ed0e667fa85990cc600221c3c17b0452314217ec6b70d7a148a16bc94d135a28f40728ae2845f1a74326822f03c20bf48d182d70412247a16bc2bf05ad0bf6902822f0c3a0824661852685eb12c429e8b6085af1b7c22e827c85ab0b6c90b422f8c9a1a3c36786850d1a1a44368898503c246ec3318235045e00f4391827d04362342117c0090df500ae34e808f005616c47b8402b8aa61a742ff822f005600a4013801d0b362672015c0a5045e023c326869d0056128488691cb187d00ae0f0802b004a023c34e87d5116500ae047864d1c7a08bc4928553074e0b5420f8631075200ac892843721ba4c2c0bd42d58c9a1a747438386845f08bc0d742a58d3a229211ac69d0bc61b5434c41ef8cc60a948779046838f1acc3558ba2838b02d449341bf86de10fc6cb882f010903c62748c28811b13841db407f80364632010c5290af5001605286cf00420314288808d057e0c0c43783cd0a12040c078807f0042029436780c5011a0c0c1e682bf10de0d2c0b28645073208d410488ef1b6e0012046c0a50d9e0084062807f069605944998509037e16bc32283990ea6023482381c71b6a10920dfc0a50d9e0084062807f069602c41e68021014a1b3c06289330a12144408180f193d6143c16a402180fe02940b28017003e385c07f81c521fa059403f8e172406005c052801f01fe0714010834b03de03c436e8647098e0b5c0df851b127906fe03d80790c86005c00f80ff240602b401181d9076a12a417a8869037d0b5e056866b0e9a076426540f1815a01ec03c80f0838b01d403b91bd125e227a078cd45038901fe03f80a50d9e031400f81191bce4adc71d407f81e201fc281830903fe48aa16ac6230c5e3e72078c0a500421664901801703de007c2888b450a1221a407f85f71f02131c45f407f81da1b042888599168a02940b2835905ee1424081807f0d2e1a0c34a82d716fe1fc43228365193a190c287866101e2188c317907d05fa42da03fc0a5168a1424081859901da1b040b283591a7a0c2c8c7815b00fe0d94078c2030a220294108850f0c5e3e7492f87bb01e1059636782d5068e32dc052816508622d1406286c101da3bd2218c6931ee5070652f838282cb359c7b686370486189492c81c1068e0d9c7e9831505ee05944768e651cba10c472641c1868e3f4c1b282d5196e0c0c2158ec9038110c6149847912161b9c32d44279e4644ca211cb25084626da0b5c64d0b5e05ac11e86670b0a109c2b544238862317c5fb8423177a145c61b85111882317c2338b550d261fea233c0e9058a04346ac87450f4a049c7058b5303260cbc1b38bf48847108c65442e58f321fbc17244238846145c61b4423884610c60528ae6884726dc16385111be2310220ec61d0d99104e07281991cd50c6e19d831a85cb0b9433b8fd083d708ac479913283b3005c035402b83d60764015440581923be21ebc9930dd626321e3c17d02f2034453343bd8136092a1d3c07500f6119a1d1ced31dae14ac75a4383837602940f742f980fe0be46da42e981d604bc1748c150ab10dc63c79193101a11821aec1cb1a99082634e820886a30c142778758860f17bc6dd430588de10ec42542d98646) (ReplayFast.packedGroup 6 0xcfc2ce40d798ca0892069c3f70f1e034c2908fc881a741d483c9077087611bc0618583005e3e1c009818110923cac825814f250a1d9c3f58498811b0fdc69940539d8e4bec1824045891248ca01dc103020201443d5402f807602347078e11025a045c017907500a613a41b9936516ca39cc069854b0c9611a40e685ad18e900be046803b008a3b140968f2b005e02cc00980d720f2166c2c7902f20f605b483b847506de10fc0a9900104aa06fc3e94255a0ee00ec20a852924f106fe91f8baa82a7054c0df416d811a045c01d878f0a12133206bc11701ad04b6046803b1c1e384481c92770c9e04b42ca9078825b023401d92770a9640e4247812d0a2a142427492bc825b023401d92770a9640e470893130205045e046851500761332022d2290a2a133201dc08d0b06004c0a7803b1e5605b40b3902f200205fc0229075025a41e406181a10ec648fc7638116825b011483a803b1e5605b48178167200205fc046814f0b06004c7078e1110a63b1401a80bb03421d8c91f806107b211f4254845b0b29011601d8f2b008a115c096424f88063b12088c439089e119c24a404580763cac0b68111011900ee046803b20ea0114088803b20ea02347078e110b2a1154096c3e71b71044646688c8808b011401d907500a6053c0468161034e40040888b3f1f9104462cd80cd030e3b14059805700da160c0099079025a41f412a91e7049e044423784ed20ee0fac3c74255a0f23b1401780b300261c743888d9b010a452c83b843907b20dd46b8878e849f061c00991e702921f3c4ae8d9304fe0ce417b8315069e41ca096c187005e02cc00983e10152452c21c843d0e221c6c83b81490fd645a4294891508da126a022c03b080641d201dc03b017202cc0969078807702340228fc9176200ec0a7858300263b1409890790b3640bc1279284808b00ec046814f0b06004c06792bb20f60114762813120f2166c81781850342093e3b18761247e20dc967808520fa10e478a4045a4521454022412d90a63b12054d14b016604b2046c08d07de02a20f6cec5002601920b7c0c300262e1c3f2413786c22f92022c0cf008a1312085c48923d641dc25e8578820f3b140098b86811b41e40838117021641d481780c301520f640098ec70e361fac0468137249641ec2c39310826f10e422092771e550236009810b20ea3b1c38d87eb0e2e1d94388814923ce40bc06180a907b20234071814f02623cac0b3900102fe06842c3907b09f611947e48be522d2273c601880282170fa40544107a0f202a408383e920e9041e08b81ab0026053c0b68106815302a483a8a8701ae41e2083c1311e55035e09b8422818f10e441e40a980a602347078e1116ca0dcc1d984390152400406b9365004a031c06980cf1f92041c2d68c75161a1adc28e4107830e0dcc00983bb07a60f44611874104d241dc27680af08da41ec5f2852b0e76473498f813b08320c54127887881af0234029837307662d942a98dd7011a014c5b28373076600ac32580131c1e384406b92291d8a041c51585d320fa2c34897847d0906122c3c990790136042c1f088791369041e914808d00a62d9408385cf0445041e0298b6506e60ecc3258e0f1c222c342ef85f30a020f4a06bc08d00a62d941b981ed020902a6046805316ca01dc068886b06e60ecc32580a90aa6059c60881cc8153014c5b283730766192c0528106811b023483c84d509d2138c83a80a90a16035c21c816f022d092e4fa8605140505be09b80131c1e384405f80351d8e1c4c38d87c30fd60e441ca836d06de0fd483b907d00f628dc21b85c520fe413418885fb22d502a60b78439015105be046907909d241d409b84d5002626c49148ec5006a3b1c388871323ce1f0c1c8801106de41dc3c791bf137213b4281907b0ac204447e4413787ba045e5d88ec481af035c009850b13b5035e0469079015213b4274907509c6004c70783f707ea3b1483e8ec7206e1c440a480d7088210ec79590772596012c93b910f06f63edc51b902f029e059c079852909b6400408b817f026d035e00989c08153023483c801305d902361f78a868027004c83c83a9205e166c0d5814f075240bc00990790b363844054816102de400406b907507de0234795824b1d8a00bc059801320f2444c256907b08f6132a06bc0a50b360fec27492a5253e149c32587e081530ea4817824b1d8a3e1c0908fc9002641e40468e0f07de166c05484af01ae206a125c08d002641e41d4902f1c1e101c429912102f7006491380a98b36444c25684af08f6154c0bd92c70f521edc5c9851e811b004c83c80a908b60ea4817808d02e206ee7078e110dbd02a600992c920f1023600990790752489c81740138026486400983a9205e02a47c392cb22fe193c762808d091e383c70881bb08a21b7a102cb311f1106ee8bf92cb108e0d12054cec5011a41d41ee80bf02423f242818119182e009c80080a90b5228dc803907b20ee41fc295843b0eb213bc21b40a99d8a04847e48503023a023483a811901520fd40098075078608140c4c7d9044902a660b90011c1e047470881df07ba1e3c6998c4120ee122483d853f0a56312c2af8350811b004c1d4902f1c1e38441b9808d1f0e04847e4850301b20fa4466811d182e077c3c7880d18a641ec800853f20ee44a4295907d0626))))) (q (q (q (ReplayFast.packedGroup 6 0x24a04fc45b249e025201fd22d1d89005621f8848801b0054762800d080e13b40fb8d24802b0fbc00684ed026e41d40548e0f1c2200541ef907d08fa0f542f7928b0be641fc920927d05260a34839832120d5005609b800d09da027c0178f8720ea00fc00980610e2e1d9423e8d2506fa00540df9101029e029416b4015894e153c28f400d802a3f241f7827f08fa140c0068d24802b028c13f80a920ee04dc83a836f005e3e1c01f80cb08ea0614039801301923c1400a873b263e054c76281c51e5605b408b906e82db010c0d880a920ee085482681b520d6098c6e082490872189420b4117850a0a04143907320d6045c83f4153a25a1c5c0b64137805e3e1c0ab8fc902de3c148968717026e4994762413782ae3f240178f8702de3c148f78763026e004c0bd809f250a160c0a983d9015241dc0e28f2b08ae12ba0bdc0cb02ae3f240b7802f1f0e03240a983d9015241dc23a818500e6004c7078e111b0e3bfc05a80bb20de3cac762804308ae13e42db416f89da45320abc5032299054e0ab900100ee054c0549077019600bc7c3801300ae00c405d80610e223ea46e14157819602a483b802f1f0e14ac6ea815391863b1209bc02f1f0e053c0ab91d91e5504460a781110741032e065907a826300bc7c381570021042e98f80210eb1032e054907700e600bc7c38013119a13ec83a803f06de02e483c80c308de10ec06b83d907ee0fd4762907d00a63b1c74885830e221c6c2e281490f7e1fac8268417021628cc312900120de0984065817f0e721bfc6c4822d20d5035e01780b909f6233424483cf06fa2fc48808044817312241fc40a9805e3e1c054902f01723cac0ab801107de035c8df907a81af02a4817818501723cac0178f8702ae004423d80b500260fbc60d84ed0a06093c7e4873b076e20dc2c18153094d02e605c845308a206ea05cc0b909f602e4054902f005e3e1c91d910f0f1e240429483f72002375476240b9815240bc05c9079018604c483a801320f606142c380d70342053c1808ec507ba05bc3c440d7826241d400987630ebe48fc09b8ec71d8a0fdc3c740b987de4542054c0a91e5602e423d844d039902e603d84830162004c03d907902f602e42418a370f1e0fd483e80d71f92179c09890751d8a3b1c38c88290e0a48fc1ee80bf00ae09fc0c682b520dd06360e88299269e41cc7d2906a831341e476280bf00ae0624839818d044a07449a78de520d5035e08e80d70161090601782a11f0d05ee0989075002604dc3888ec701723b1209bd1e709f6093c83d40b98152486479540a9815213ec83d817b017204dc83c417b8152140c7e484fb20f6120c276802f1f0e05ec0a78155244e400483c847104b105ee00880a9005e3e1c0989075007e4b2427d843920f602141b0824e815348ec707802f026201f47c3824120020554008817b1d8a41d401f8013015210e412a417ba242101c0bd42419836305c7e4923d20f6063c0178f8700b201b40989075007e41e405c847109061e3c3e883d907ee09fc8c181ec826309040988f2a854303240658fc9182e4002120c241054104de24183ef0f1e093c39d8837026e40bc05d80b502a63b1479584a7008615ba09bc3ef09064c62077d319205d00de0598ea6802341e405c802f1f0e00dc00980ef1d8a004483b8d911b3500460088131826e0a82077c403002101262488422802341e40178f87006e01f4009907502621f7476287210e6e00441ec804905ce1e3c077846309aa011441f4011a0f241d400981311d8a00bc7c3801109aa0fdc02480450a3d0b9e0178f870192032c2128fc880231f743908737017200dc2b5801101dd012605c802f1f0e00dc00983f709f6140c83d8fc9049e032439d88370e6a1f7404280ef20ea10e426a804918150a861f4878e849f00bc7c3801309da140c8f68fc8837f166c0df902e848301ec2278dcb0742013c1f483bb237e443c7db864909e60904955413787d213b40178f87002604dc8df850320f63f240c78c67225a1c5c8a5824e826f0f648df83d920f60a84905813685430f64241878f0542443c29482e723a241e2173c4ed005e3e1c00984710a063f2425b84930b0e09648178f2b02c60e82150c3d90f1e13b42418449089e41e479580b908e20964132c5031f910966036802f1f0e004c064818f1b0e09fc3e841379d8a09641ec878f09da00bc7c380310026400413284390892113c83c85031e5602e47e48155026e0212132c3bb06ea1e3c8878d011e9235848c083b307621b7483c80550c1e08dc413425987b246fa12ac02f1f0e40040aa8ec5002641d4098907908f607362cd84aa838b06040178f8702ae02d40098f05076e1cec8f78583106e1d8c39f8439087e41d41fe847f038a41ea0dfc0130b06163c0d0818520f505b601792651f0d054e0178f870872113439f8f2a825b03046bd41178902363a080c52b12210116022878d008a0dcc2c19079005e3e1c0098ec5006202fc1f483cf08da040483e83e1149e126a080c04507d2203430b852281a710e421e83b3009e3caa022d0750b0641e4022859120f611c40698ec507ee148c7fa81b681a7004c1ee8ec7017e0b9a022d0750b0641e40178f87002640bc06180d31d8a3b1c029871720ee1d9403d84830f1e28dc05883f501ae04747e4928502ae05447959001008a) (ReplayFast.packedGroup 6 0x1e6c3a3824101d63a6a120c97f10fa22ea0aec06f00da1df40ae80e781ce25fa11ccbb310f508ce00b8a3a845f336479986a883f70bc40fd422d94721d44195420585c622b20fbc63d090e19020f6c64903cb1b3c19e41cf8a12073a0efc2e31ea1074618e89b6839b360c6c286de838f17ac3fc8cd4838b14b44cc41bf8f1e349423141bba54245ec65041b5a58616f43d241b184e62b62030c94700c2289c0748a10834b0f4c1ea802903c906863758cfc83371cac1e7418d814a03120c4c17b014a0114074862f017e0f020bfcb95021a4a4a0bdc24b13f100ee06880e102c200ea0b7c16d071e240a0b6c19b133d05ae58e81db1c310536052850d0299054e2a5896f0c9e13d40a987e082af23c41ec838b071a046c52180e515d905561d38c70825b060c096409f996e027a0a9c6cf0731037606e82d8828f16341ce413782ca19ca098c5410851045e0c391688223197c922410f81ca4122085c2c316bd041e0f0822f046d040635c8e6e81df02bc21740ed858e072c8fb879d0f2e20c48c288b90dc6326206cc2bf0e3d035e7d583dd1f4d034e1628a9b1c55032e1cb8a5a818f252c50940bf8a2a0ab205cc0c5173d02d61d282cc8153152c95a40a39ac63a141c48c40813f16241934091814a22b2047c3630651023652a9362810f0f6c752406181ce03945674057a45a0f1a029c1e102d5013e11c83490655011e2a9808f070e4372022c9c3163d010e05e823300662c9a017c5a70caa00ba01fc3eb101900be11582c90635005635281c6802736bc68a4011853647a2006c01107b200bc7c380151d8a00c4006902f015241dc039801307de0fd41f4907920fa41d405f8ec700a610ec81b836f1d221c4438d85c50f7e1fac82692b90eb228cc21b86250a5241bc83f8261093e122c990907b20e615741024011802a3b14006902f002241d401f83dd20f211f498c403f81ae41ec01f802f1f0e00547628031049e44b438b81ec807f010c83c803f001a03ba021c0a920ee004483a80151d8a004c1ee8ec700a61c4438985830f7e042c3ac92e320f500fe0089075002a3b140549077002611f4244907920f60f74763805318821c442ab82d280230dcc00884ed079e122483d914d20f2418c40680151d8a02a483b80131c1e3844120803f01b2305c08e81df200244a429f852b20fa0f844d7403f891241ec00a8ec509da453483c80bf20fe11b42f3802f1f0e00c4054907700e6004c7e4818f008600fc83782870dfd010e00a8ec5017e41fc054907700e641ac43c828d120e203c32c403f891241ec7e4818f002a3b1405f907f015e015c006902f015241dc039802f1f0e004c01f8711247e479c0a49225080a41cc17b83630a0e0d3c41d9000807f005476280bf005e3e1c018801300bd00460178f87002a3b140188013008641e405f8011119a41ec596824e8023004401f880d0c2e1492008c043007e2e441b980a90026383c70880470022203402283cf248a17cc2f683ab09c202b4057869913b20b5443c4011808e010c01f80a9005e3e1c0768509009e3cac88e80110baa053c0aa8087028e4002027c509008e152c006902f1c1e3844027845f16ca2b647088e890121011e023803f172241fc00989db06e6142428883cd14560ec4134823723f9011e0219079007e0dcc0549077079e142428880d314560ec411b8c88808711f425484390086055c7e440439c22383c0218f2b08fa02a483b803f172241fc23b80471a9e41ea023c0151d8a02cc0178f870062004c0c7825918ce400439d815523a900fe00a8ec5015241dc0178f871c1e384401f907908fa45340ab8fc900863cac05980b920f611d40c7824f04b21cec80091cd0201010e22b804f014500fe83e80151d8a0f84620826500260054762907d07c200bc7c38031017e018438891e7247e123c81b8c67031e41ec2448188802b005483c800d205e02a40178f8700260fdc3c6806b245a41d400c8f2b264e118c0528011135625dc0a7815507b603ac800907d13764bcc7118916802b00346e3902e801b003483c81311e56010c83a803f08720e840278095002a02a483b8e1106e6034c1da85511d1100fe00681311e5600540238057007d011e065800d20f2161c06180a920ee11d40c280730e0e010c83a8015011a3f2404f907f050e011c837409f86e6140c8314047801a04c4795804320ea013c7078e11051a41ac0238dc0811b00bc7c380c9008641d400680cb20f2161c06180a920ee11d40c2801309321f943f391ef0eca3c1408781a509da0bdc1ac8335077e195c8394043802a00340988f2b019641e42c380a920ee004c029803e802b032c00690790b0e02a483b8013002a41d402983f71d8900561ec800d02623cac06590790b0e030c0c280130802041c3b187e502220682006c3ef001a04dc83a80cb030a02a483b802f1f0e004c06380431e5602d421f873f002a1c8438e855723de370c78280571f923b1423e824f0119010e00680a920ee032c23a818500e6383c708847d013e140c1278fc9225a01643b780bb1d8a010c90d40c7815241dc09b907506de00bc7c380cb08ea045c79580a920ee11d40178f870026383c708809f09da140c1278fc90e7612dc98f8583018e105208bc36f087e1cfc4178414813f349400e847d013e028c22c86de814711f404f883d10e6)) (q (ReplayFast.packedGroup 6 0x441ec8d1502fe00341078d3501561b6c34e867d0d361a7c36c86a1008a06248e181cd055200ec23281031abe36fc6d1814f030e03348cc8711029204d4581811682ff17a42458e64802319fc33d830301624d6c0088274800f19fc36c8c9f0d361a8473080ab0db61a7433e869f01620d6c142826104ca06240bd8e5d1cb20734154803b08ca040c7998d5f1b7e368c0a780cd02fe001c72a84210eee2f042208e5084c302bc33f86d9243a0982142c67f0db24792132c67f0cf61a0c340842b0f7902b65048e70815719ec34180ab050a0c2c134836301560d2c14684ff04ca02b46d04265878a0992146c285015619ec341830e850b02ac101826484e709cc6d140ab84ca0f34134868301560c0a140c67f0cf602bc008427f88721cfa056c6db0d3a1a7c36c919f015a1dec25442758cfe19ec341869b0db20a6414a8c9f05360c2c1938a0923fa39c2132c2650d361a741fa8622815732dc055426585561a7434d869f0db21a841328d1504d239843178045057e0624564827f05d61e7440e872904be01f413a835d070a0ccc92b8f7284eb099413a427f8d421a7434d8e61008a099413482bf1592072c13ac69b0d3a3432139cd350246376a134c69b184909966d7869d2546181473042639a1619546874261a3f218ea12ec78f0f2616d493d4259885a0b6c974425582fe368a127c0a10fbe3bea045c6c910a21e64362808a849719141d68a5e8483191452f82170bc5022e0458928840b1ac4160412d83060a140968765040908fe0268dcb0bc908ee3cc913301c6154c3d682091b92069c22788e3093908e63628f73062608e450b86c884730c4c3748a050d92029449482390a1232ba11cc0e90cdd00060008906840b00043b741f9800221320e0c433254506d63758cf2836333cc37588ca81471bbc051417da2f62e020b3c9c516da292c0dd8c8e82bb03a417241318bde188a07ac1c10e0502de05281cf016d02e644780b901ea0afc20d900b04e903d6366868b0d0a383405c8599057e1a6c916851b03562b640d8816304d6087c1518f1e8173383473682bf0cca28540fc822481473d4455b81de811718cc102404b81162fb447a80a3115a06d43c18cf10a1233445018d2100960cbc1a38b9f058a08fc3d38e0a8097022c5f688f5014622b40da87830a12069c70b8e3719e2334450186d30a9a0da418184a1009605e40958c1d0171028e70b81a70082128c0ae408b811606d4048408b834e153404580a301c603d40bb408b8a12069c1b4808b01ea0afc3ba40f58a2a142418a88f5011604c46c080f482630c5425d88ff0f52009400c88f5062a12ec71b8cf11a4233442478e170a9a022c64485bb02621da49768d1b070a110a025ccd11406385c0d3854d0da6012c0bb8ddf025633c46908e37026230743e480b8809732246688a030096059c04a8fd304762e7c6908cf10e1604c43b48d1a826323d470b81a70a46128c0988bed02bb16240ae41318a4623d42518cd11406069c2a681b5115a04c48b68177173e04ac19d90e28263385c0d380e30096028c04a82bb06d103d609884a88117348447a81a70a9a12940208523115a022c035823902fa05e4071812b01ea2e5c19d8b9e8473454422d87b7067a38dc3c041b5995a06d40748a02836b32b45a2823919a212cc47a8e1701462fb41a48b1121ea322421191050fda1ff49a691f90eea1e140958cf11c6e14ba051c32f0472334447a893d036a22b402087c91406028c3f687a325862e7c1a590f4836b0cbc11c8cd1034e153407a8b9f036a280a11cc54d0a12143c6568041115a08e4197824117da2c0c5cb8fbd19e109062878041115a09045cf8509195a135c5ff8cf0848308e42878041115a03d41a38bec8473069c2848cad0a1e23d41b4823917da135c67891670fda1fdc3fe87a104823f4c6b3816502564d3c68d90d709423222120c041115a38ac5cf4239834e0da42878041115a14246568b0319e20af4264877e81eb23d40d3854d127a03d42848cad160633c45c98d6108f604ac5cb832f02bb0c0c1b440f5a2661e7c3fa8797230a1ff40518b45034e145466888f50a9a24f4197834b222234b4588812b045232240bb8f291e9203cc8468cf11c6e220c68d40a399a2358c656404781c6011a039caf5143e020453e407188be46c40be80d101e101be0ed86c8800323f44a086ed0002237a036c0e919410006498893b0a36145c0208001034e153402b824b00e601c487b82550da61b441c087730ef23cdc8b84001926224ec28d8041047222f4051815d0a360104288806d049e0004120406d80de01b443f886501ea229a051d1b70701000634d80010b66028c4308fb510e9028e037806d01d2288c05188950fee1d743be424f8a964c3a120c06f00da222c43688eb01eb03d43be4239926224ec28b851b008201bc03688b7047221c20aec51b0082145c037806d02ba22dc438824104732234072823911a61a4c81688c68483146c020851704a209620aec51b008222f4288851b0082057412885170482096443042418a22146c020815d04a2145c036807101d208e412e82410fee1e848b2824f04b3069c2a680570497092c12ac0011625093e4438693110909060748a230a36144434d80a31ac60902125c071070237143b942419212243c44888eb0c963a1a0aec15d0eae) (q (ReplayFast.packedGroup 6 0x154c32584cf0d8a1ba44568f7320c2238429a914f21fe27345f78691046a1b2411d88508263172c03841178a8a001a077ccb7000502f6336842280e307046d34033800221cc0d38070802320dc13f400798f606d466d89e50022001c0d38033017a1534288811d0a2e010402b822e819b45e44704033800e3fd46748cf3000e31ec94e8693014a00446728b0b17ba03349a68032819b02f42118ab10396055205eccf3000e146c01940ad9e660f4a055c0011e5902a60eb855121e233049768d410cba4d22053c5af0c8a07dc6da80ef05f101e628a8422802300444f24063871a108a01cd17d25d9004601c8cf10de2004201cc0390022065c53040118022303201cc07900c6145c01c80a502060044050c1a91ee901e60528b0a80c706c4008c011000d015600080a880230044349806300aa4a747ab842317ba298464d899719c90156008850d00aa15ec490829d1cbe0532031c0a51ea201560528b0b00221a4c28b851b08464a7402a897b000a198c05281030a2200e46c28f9f018a338464d8897132e235202ac0a512fe278c4cc89c5132e255201cc0e501d2292a008c011000f001c6784011814a2c2c0088511196a279401c917b170900e60088517193500460088423014a00e428686b9036a3d4452e8b8119420b14223838d00a900e665a803919e5015620e8cd680731bac0528f5114ba2e044f082c51c5a04343cb90030f46064c9b78e0a8023146428d85130022059c67980550dd600e44f04011814a004202ac6eb196500e6375817c80671bac66d40118a363d42003c6e919e5000601c80bd0db2001c00880010db61a7434d8e611b46101c429811703a2073408f8dda800f0004008869d0d36102431185e70002004410c84090426001a008c0010d3a1a6c008840b0c46084c10c85e7000f0004003922d1bea38e400681b31abd004600880010cfe19ec01c91f3006618041e681d9040202c2019c03308461b6436d869d0d361a7c31783bb1cf211841794043994224647a8403380021a7434f91d28023000434e869f0022396401c842300660f6c8e98e50806700e40038e3900021a7434d80331cc100e61fb8000802300042038001000e38e434e869b002200ce10c86231bea084c2f3800d036648b46af40118d361a74730862f000e17f44044001800e000421180110565002e50280e9195d000669a800b1cb20f6401980110d3a1a7c1ee83e10002387c70a83b1130e28ac5c884391aae37b40668e2080030f7400089711ca21a7c515400180660a0c1ee83d90022002c003869d0d361a7c1108623000237e41b989871722233405e8f4d1aa6381c7008d991aee11cc0c792348003179c14183dd000e39041ec869b0d3e47743b891cf232a20dc38892dd007217bc29180bd1cf613ec6d48473000239da01cc69d0d3e0ec421c80390d3e1a8434e928107621b6c36c898708d23bec28181211a9500ce0038e388023002c72c8063000e002c69a8e4100221a7434d82270c460f6401990ef1c7237d4713805500863994312866280671a7434d862307b2001c71c8df5006601e412882531c4e056c46e8165184901e60b987190e0a001c71c86f1056d00ce34e869b0c4637d40038e3907b205cc38d87eb0e321c14019869d0d361a844568d0d039639f415b80a72349018e69a80110016001c0318e39041a398403c81ff12e206e40038e4101420944350869d0d3601140e4867f0db20ddc0559047047a08a41338bed1abe2aec63b919881431a6c34e8d0d0db61a7c36c86a121020284728846b066502ae34d866323fa3992031c1b9041a004400386830d36426494a92b3142a369c05580ac802300442fa8e6080ab00cc34d86a1115a0a1c34e8e7d1ed6072c38d8d0d0fd61bbc7594011800e38e400882870bfa3992008cd35001600441ec81fd04021a840038e410c061a7472c822700aa205441587910e360ac4031919904a200c4127405587b240dc2f386d90c1a076c1ad80b080231a7434f842300220f8473a8b650bfa0ec44c380551d1a10e46b48dfd019b0a1c5ea40798cfe1b6418981db03de4b9a005c0790c06002c003822680f30fbc03c8135019a34d408b800b000e05241b5821d23fe04c20a4c0071c9238146f48e97017a0a1c23c81f91b6104d60668149026a033400580070d3a1a6c05782a7053e0a8c25682210b1e188c7008e451c363a4c71885e7036620e46b6862722a23a020a4c00b000e089c8ff821c826b045c003836b06a904c61518354822f1a6c34f8a18819b0fbc34d869f0a4e166c003836904d102f634d869f0a06148a005c00b1ca2015434e869f07ce2d92055c67f0d361b64877863d23f9002e69a800b1cc20f7c1f78422801701e434e869b0d3e0834006847d07e2188c29185e71a6a001c71c80bd1cca13b427d85031cba368c23c818f001621647268d8f1c4d01e6003869d0d3601e411285fd1cc20fbc31740798d3a1a6c1f8813080230f7c1ed8d3e800f001c05591f2800f1b640039037002209ec10b8e608023001c03c86d90cfe01ec3208683196e22c4713400787ea1a6c73080070156045c09a80cd041e00340a48d1502fe00420a4c0ab1cc2045c09a869d0626047412a41358d3a1a6c0bd411785023eea066cddb0db61b6469a8273024a11940e640079cc2001c0ed801107861a6c730800703b6) (ReplayFast.packedGroup 6 0x8762b98006842f15dc003420d8ae2001a0a1c143000d05060a080068403151c00341ff8a86001a0fec541000d07e6264800683ef1b44003414b8da6052a0f7d34d0ee907b62d7824083cf11f428241c18b5e092a0b3c4630381046e2e0811a818b32bc0b3833b01890796379894a83c7168c55141e18f06001a001c0031a1901ce00180728097000c02541df8006219a0e3c003038d032e00180ca811b000c04641db80060bd20ebc003062d074e00184fc83a3000c19941cd8006078a0e0c0030ed506f600191fc8373000c45041b380062df20d8c00317ad063e0018b6882d7000c644416780062dd20a4c003154d04e60018d208263000c66a412d80062e8a083c003179103ae0018bec818b000c5e840c180062c8a05bc003155500ae28a802a816b000c09c90611a19028e0018b9e8117000c8bd8b9e80df3344001c0031b4d00ce1318d088013130c003400380660024037800301b204da037d269001100ce9448009014a00cc284851500de250c062406f80121524189868f1cc6245c46840338012000c28a8009000600cc285800880671a8c0048003006602d436488510f32074c0e480a5014500260378107001101be94486e90116076c03788010d8a309409b8131174227340e48608811701bc9a5800910021b143228c250116035409b80eb0a822e845ff800681170a9453a406f811604c40e48801139a2e847ec87a110ae01bc0048bef011604c40e4934b1002191417c840d054a29d41748167000d022e400823910a21e645f7800b2265002600492a280f303040964039815e00e2023c54b01a900ce3628cf9001305ac023818f0b8200cc2638593001205ac0238033098e15440c7823910a22064045814902d6308494488a900f100ce0e48033031e05ac0f681c9029205ac16883130472214440c85cd0716108c28a82d1062608e442888190b9219d43cc80a503bd00ce05281db0b2608e442888190f3200ca004c2bf0012182c05b41919a86001a0b5c593269608e442888190626011c0c786c51b4e052431a81c9098e4d347b94149a5d6011e02386d30361011e0238545031e193c36880a6808f06cc40085930472214440287ad0f32213c17b8439031e001c5008047029205ac25c85a30b4a1ba43788a71025e455438791110a66158c0c8828b0686105c98f87b2829320042c9823910a21e6450087ad031e011c0a481cf14b220042c9823910a21e6489980e5039e276a0a4c593047221443cc8801140244cc3d6818f008e1fbc0a48423000e352452980e50dd2274a0dac55717b106ce36781b1831e024c9444149831e06c44008593047221443d68799008e1ba43788149027e00245db41b19002164c11c88510f32063c94481b122661ba402a8bee836302fc40082e113d505ce0b98006831f063c8ba419b8a6e001a0c7cda708660c4c11c8851251a20020c5cf49000d05ae35382968067478c0b5402388461b7436a8517034e385c0198b451266015c01182991621055e65c8a6481130e24211400983161b5415f8277255209f404486cf02ae0d9410f80090f6a198a0c5c6d502ae085413c836517be00220abc2bf1dd1052e34886cf232238a2049c64f0a96029a043c4230712322a011c087031e16742a0854b1192024c28885170046029430e83d90f1e052c30b83d28297040c0038027029636f40ab80a9a17e42ec295900e81271b2c57d40238a220f6401183d30c2e021e0c788c90a2e02940818086804714440c7859d0a961b5c46485171d960df41bf80a9203a0b3c0118087004e34ec7658cd90c2e3b2c00e83d907aa195c049836b083a223c10b818b12dd008e013837d06fe407469d82cf031e232428b8ecb003a008c014851107b21e3c2ce85410a961b740cd80af0792024c12e91ab045a09241148251010e180c66c81b31c7e06c20d9cefb061a134474c894e8363256c2be88f102ae1c244be408793d6021a0cdc51107b20f5430b8afa831f2bec1ec86171af1062e4bf842313d63bec4b6893f03963e120c4c1cb05d5035e75b852b1dbd021e06b8ff1010e3aa206bc0d71d55061e28d801d1a5d011e8fb91330392011a000c00111d105fe000933c82fb0004907417b8002062a0b9c0011d0d059e00085b282cb00042ff415b80024cea0aac00110e505260008ab4827f00047b8413580022b6207ec001199103ce0008b0c81ab000447640a980020ae2053c0010dbd027e000869881170004574407180024b1a01cc243013d000e0018db30261000e00080710262000c944854903c2191447682f9005714243c740038d8a3dcc000813100e2075c0f081e71b4e00ac05286c50a92022c2eb85d90ba2184c476850911a21b0c00180388117152401580a5011614242118afb08fa066a045c509000204c403885490bb623b405281db03921a8c045402b80e204d4322802b026202940a480d50bb240941d7839f2406154489580f3015209b409f80a681ab00040158071026a0a9432285af24061b3c2a88131014a1b1452f84c101f203cc07e84f7135214040de82df04b245ac1e5910f01a9052600081350aa22ba209ac0a50262076c0e486c50dd222b44e68609174100ae000813100e21b14325802b0dd2418409a8d1d192a0cf4743917717de08ac851806b0ee504d632581e481fb0fb407e41319b4e01c409880a5046e)))) (q (q (ReplayFast.packedGroup 6 0x6c2045c5091ef1020625a8f7880eb22b4069806e80e7005449981f506d5011600c8e2b004a0d1c051403da2ee02040b5402b808a2a32012c019226603aa00ac0a5004622b40118025057e005415e82ab003200ac1628e2b0f2e1e8c17b8025004617e401e8813060615d4246806f023a043470586e31fc100f60118138805745dc05187c1000a03ac496926b04b641a40e58002804b00ac28480231ef20094011816b0032008c01580a50a1e00f43fb87a1023622b201ec08909bd00ae15f80a50046006401e8137038e00ac1b3832f00e6030409681cd058a3742039c02b00ea009415e82bf014a008c00c80730a2a43d42ce88f503fa025c081808d1f36159406540758046029470b807480e700ac01280b48057166c03980190046029415f8025007a04dc08e836310260c0c06a9229253e00ac7eb8eaf04763f6a015c0a500e6022c0128019004617e415f803d026e04740d38363012e204c18180d5253e00ac9938167031d03567ae81cd091624d2039c02310260c0c1e18014807b009400a82bf014a008c03981a706c6204c07680d50a2a00f206ac07300460d8c00a881301aa03b610186bf19ba063206ac073011602940118363034e064c00c811d01aa03840c588ad059639ac07540d59f363e4c7ae86e5039901ce0128073016b022c2a48db90b39022e011852280e7005400c85150c3201cc3ff8d851f3a40dc0c64073804a0afc01180a501ee00f604b85f9011a3de4039808b019500962a58015057a0afc011802506c6059401e8e17016a0c0c12080ed257e12141018e57031900f60128363057a0294011803d06ae01d406a858880eb01dc03a403d804a0d8c00a80a500461f04101803d022a0514076807580ea06e4119892e81db0af41818575048100f600a87c1004a0d8c15e82bf0046029400c8147007a0c0c06ac489048100f646d81b90466075a012c0150046204c18183cd0a960af4052802310262c4406a82bf11ea0054181811107861e3c291803d1986012c8b092f3004a066a06ac0231026122418140259e1a192c025916122ae009416e8feb064d012e0018139115a24b48bb80ed01d501160408106802b0afc01180450296005406a8091009645da06ac6030a960352025c02302d60afc0a58603002a011411f8023014a074402586d302aa023404082ca80970afc0a58603002a0114011902500260af400c8186802b008c052804500260afc00c8645125a06f42d3801522ee22b40f580ea802b008c00982bf026e00540a5804503a2192c322892d0b4e029401185f9003222b47bc80a31c560b148bd87970e0201bc02584b50419074681b860300260afc05280190a9222b48bb81390d560354322864b125a06f40b585a703d603ac09b80a31c560b143ce87970e0220c425886291c2610340cd821d0605035615f9177014a22b400982bd00320354812818781d6327417f892d037a169c0f5414b808a008c0a5854903a2074c0c381bc83a7074c0ed90d3219a187c10d85d51db608ec86141db8c963c5486941d38a92399c05341d18cc6061e3678645014d052e02280a50032052c15286450b5e07b40818f9d0c3e08c20a5c0230cc606f47338023057e0114048814b22ee004c49685a7037a00640f580eb002624b42d381bd057e006409b8209002a05ac0518e2b058a1e743cb8701106218a4709840d03fa083410e81db00ee0c0a0a5c20900970afc0119177014a012c0b582cb012e0204046411b803244cc15f80eb1c5604dc051409180460242022c02300260afc15580a50006011445682bf014a008c00c811b0f3a06248bb411b903a074c6b2404585de000c00980190236052c8bb804506ee072c0c4824f03a21e741c284a50e5220c412f807d0662118c18f892c82970064456800322ee072c82181888237000c317811b00c63de208dc003115a3b348bb40e382360a42011c5110a36145c7fa80a50032008c20e861d0d0e03740819345019a03440f740dd81c63e72011c5110a36145c7fa80a501ba15340d38e17269a015c5a288d1014e063401181ef0ca2141c10340dd8a22146c28b8ff5014a0064081814b1f2a037411d81b71d45052e7fa851b0a222032071c0e3101a3e52071c23701bb464c7cc409f814a27aa00cc259014a27ac0718dc9269a15340d381870b3a05dc04f81550032116c2878db8813f04ac367868515021ccc01e89390696052c93792011ccd006670b818d01c637242a681a7030e16749a6815508b6025400e80190036469c8d480a5091e05dc12c8d7d168a037449981df19b20af47fa851b06ae0ee40a086030c3a1b2c117809f0b3e27d408d85c7103e1f3411e418781c6069c2a68177025609840c3836684c34d3470b8933060612142ba818d0d0a2a0460f92010295061e05280e304b224e40aa81870bf222b40748f78830f02949a68dc90a36144401181870129096628b80e30a2a096428b85090a9237240d3922d02ee305c0ef425d9dde139c75e42598bf209640728517059509660528a8e823f3f6c08f903c84ab4324295901284a707fc0cd424f831238cc1ae424b8a460bf436642418a96210a032c3d900c9019e1ec8066847b0f8c211423b87ba108a11cc3e1084508de1ed8422846b0f7c211422f8a52134a116c5290f51001e29c8006844b14ec00342218a7a001a10fc41f000d) (ReplayFast.packedGroup 6 0x154c278904f06ce0dac14c808b00f601fc11680148117008c8278553014a005c0bb817f134901fe1b3836b053202c403d822d03f2087c0cd407b82b61362037c0a5000a3d42036c1990251014e82c885f2149014605280171ecd01160368f50802f008c045801680833fd4011403d90aa299200bc0230a32073c01e8617036e008c01e80410c2e005c28c8517039e0f4c0d58027023233645b74041804614640e7803d0c2e010400b88aa807b014c1b580231fea14640e781b70046014c36686891c1a146428b81cf023a01140c88f0919b2008425782ed00790116011806f057a1b343458e0d008a03bc7fa80170a32010492e807f07721cbc028934901ea034419692be80df0d9c029c023002e0de2022c023002e145c457403d83f601cc03d402b80560114029806f046a00f475d406fa1b614ac80f4053847208dc06b4045808a08e411b8ee2808b3bb411a90de80570974528823b0089005e01180171c1a023428b81cf0d9a39b4344802b00a601c426c8a370ce1014e0118517002e073c706805309b215443668535011a1a2427580f906d635bc0bc83670a0e1464736888f040e026a029c0230056154404680170d9a1a2427585190a2e073c914806f0042014a03dd0df21d208d4776402b8046005c73681cf03cd005e01186170a32073c0db80230c2e073c0f38023002e073c28b8519011a185c3658d75005602442a8804107a60e6c0be8c4500e2014c1b3888f06462262029c023039e14643c78161008e014a00bc0230d96024430b8519039e06342f080170fad00ae0488551039e002403d802b031901ee046819103c201ec0c54091804602342a885190d1e032c275408d8046022e0e7808b0a3239b4406408b8046073c30b803e81031ad408682c501d235643a287a5024e15a417d407d81d205742ac407b81c2136203bc80d232642bc11d90b280e701cc4ef89f280e7159403940759da242fc7eb8f3b1696430a039c55b13ad00ae03b802a80df00240ff81cf02c2062c84e822080ab0084864405389c6058400982528097004c023c0a904760e8a022d02921d214ac872403d9dce14ac776402b80f60882012c0e9049d008e7b98005184900660fc8007002b085c1f9401384aa4312002c015000a0cbc1b240058122008c0028003125a0154029804500e617e40098137004a01f4011800300aa014c052804500e600643cf875b007a10d4023402580fa05ac207879f0eb61e743ed8019007a11140af848f032616742a4807480270244011805500a6004c0488003000a015402980a5008a008c039801903fa009401580470132042477d40478316025c046402583ee24b42fc9133058e2e5c2138797025622c411591850316001c0a481f91be2063405a4013804a1e5c8c286c701d5000e01180a5115a01cc2a58023000a24b402a8053014a011400c8081014638ac1628797230a004c8bb80470096011401185f900aa00144968073003202040518e2b22ee014c2a5879f0e1a0b14325844b000616742d180b71612064c05f81290a1e08d2025c06f008a008c02a8005125a01cc00c8081014638ac3ce883100a6152c009804b0c96000c40585670ca608a409c86e11df901be022802300aa00144968073003202040518e2b00a6152c0098797058a1034025864b0006168c09c86af0e0212c40cd84b900dd012e49680a50032028c71591770f2e46141628047808e012c07585c315ba32640628385088d004e00c8e2b0f2e24b400985a71ff612c43ce8831037a18a4206819b1d4201be25a808b00dd02062a58023000a24b402a8053014a01140398019010206f43318f9f1cce08cc0818509031902061018137003245dc01280eb0f2e08ac8c284270e1e0cbc095812f16ae001a002c0050a960592002c005004602040518023008a015404b809100a60064715879f0eb605ac01e815f014a008c2fc8055003238ac3ce87db091e014c039902d011a3bec222812b0a12145469c818b245214ac74e81231e1d020601180a5115a01cc04980050a12008c2fc805500a602040c980a3017f17e4801810d00dd024e02280550046014c04b80a5007a0232040c005014a16742a481fd115a01d403ece2d014501d67bc879f0fea44d202ac0151265014e01182ca808b0114011934d059501160118053008a1662029c0550872008c0298769014a22b49a68073002a17e400c879d0f3e20c43ad808101d6024c03e832f068e028c28480748127152403980a50032062c004812b033605647a9819309d63f342ce40818f3e1d6c3cb91850182062c0958b97113a056202ac023014a22b400a808100a6029401188ad003244cc7158055020e034c04980bf019748a44684053814a008c456934d002a00640818053019644cc71580d300ab015406c818e81a700640838d850125032e05288ad01031e7c3ad8797230a00640b5809300aa07dc06080ea80a7008c00a8073269a029408188ad003216644478d8503260204022879f00a61d6c0fe81591d1204ac00180070962032a022c0a5008a22b2040c0a5115a1e5c0224053905a46143cf875b018203ac02980030102032a029cfcb00a62614114892d037a18b2065c79f0fea13747bc407d86d2064c0af815900fa04ac6ff8b4d0656000c0f1892c81831b1c44e916e816f072c71a8188816b06cc05b81311fee)) (q (ReplayFast.packedGroup 6 0x2f1407488d8809f0134052804b1f32305c024922d02ea27aa026c0231cb6145c28c81d9029a0472025c0cf14ce073c2324049804600fc288851b00d6007428b801507a500fe00181ae807b01740928e25235e3e6201cc003123d00be001892a8043145c01140178a36008a00ac6170495003e001819701ca0282005c511004500165e280038046003c080800b000a000c0378017002a32844e78c9316e64a845294015802a00145b740158016001418c8023002a003c00b806f020200140dd8be2802b008c001800f00de03a4080800b1452382452c400f800a000c01e8023000a005c898861d02d2005c0028f770046029400b8003000a27ac898860300de018c26f87f3103a233c74a800f115e25ba007c017014a000c4f584df0fee1e84007875d00de002c0878e2d23c22a240958a83166e042c5cc400f800a002c001815700dd002e0118693005e002c3758bee8017008c05280030d26005c0818f57002a00847cc802f000a147c276929d00163614706860300de44cc3cf870d0fea00e401f8f9509be3b341d8800f154a045c987403f802e018c11d806d139d00e60378017194627d48f08199047601f2017c0230006005c94e8f570d2600140378ca114ca2f848f0806302d1008600b8003013d006601f81e71f2a08ec7cc4015800a2a1a007c06f002e104c4e7400b804601bc0528017146229a45298a59058e040403193608007005c00181a71eee008c00181a7002e008428f9131002a1a4c037802f0016003c25a86eb171627c47e887ed1fea187467e91d719ed003e1008141009e0062005c003034e005c010801500e2003c03780a51a0a021c0058c8b00923e6494f90bc805f008c0d380170a3e1a4c038806f26aa00bc01c86eb1742337c5024039802e01bc0528b8b18f227c41628089008a2a22017c201028200641a48243065500860118003034e04045f18023005e02e401180150c2a00bc366868b0d26000c0d3807126aa00e4026866506c60ca4193813d009609144038747004101360118003002a4d5401786cd0d16069c038840100d2070401087ed0ffa012c0478023002a1b34345800326aa00e434983651e3e0e0c805404b8256050494d91550aca3412017c62100450086259806f002e3f4462a9148802b00843758a0517de008c00a8003034e208c00b8f77004601bc16380e91a522a24031810119a5008600181a717c2000c0d3819313e2008c03782c7002e3284074807d1be22a2404e8cbd020202240318c7911c233da00ac021002a000c0d3802f0dd631e2017c02300de18cc01080170006069c05285b9005e32840228df1151232f40808088805f1bac0104015804600548278ff50cc5008600b8003034e3ddc0108a050006064c017402180462814037804b002a000c0d3801702d241c4331864502e637dc65740158042281401080170006069c0c980151eee00be037804b01d20574544874500c600bc093404b858e0b1459d402f804601bc080802f1a52334a017cb3b021a2f6200ac023002a000c0d3861d02d1008600a8003034e00b40b48023002a188401080170006069c03780a50dd63ddc55b804500c62a22016c61d0045008600181a70b71005601186cd0d72000c0d38be3002e000c0d38f770046005405c8003034e01bc010802d1a52012c026834d12d627cc01789ee809b008c36686871cda43bc35c8a370c85012e00181a707ad00b6037899901022cda010c0231cda000c0d3806f004226640408b32804301bc69483e4802b008c7368003034e0034010802d02260052016c02304021b3435c86891cda155451b819a8043008c36686b91cda000c0d38021002a01cc0168be10ab606d2016c06f002e0b1c016804b0ab637dc64b404b80de029400b804516063282016c01700de155c6948ca0802b433c86885e90342345a007c3ef0006069c543400386d60afc011801500060dac00b800f235248a41a0821b2261006e01192210d99003e011800f002a000c00284af1fea029400b91310c3a0ec4026810501a222641008d790776012a007c023002a000c00284af1fea0dac0a7801706b2006c00e802d0a3e44c430e82110762013400791af00a23ab45268d79001a08ec96283bb1c96016c75f8edb1da606140d180c30821014600b83b1000a12bc1ac82ed01c63b848228ef71fd1003e0118015002e000c30e83b106d6084400284af1fea0d9c34988d11af2235c00783bb0a063d2c321865100ae012c0b9404d802e147c026850319b10136257801705da038c85e40158046000c1b58615111e18847ab8015235201340ea8094802b008c00a81750202146c447800311320804010889b1eae04741b5814f06b201ec028806700e6022a028c0231eae185402881010a3618840108e6f0d0e029403f808d07721f7c1f485dc811b123c20082151e4e40ac82a8fc5088231aa045c21520b501fe1fb83ef149901ee0118f570c2a00540ba80510c4207241fb83b8802b0dac15f802306ce005419280a50dea185428d836b013639bc181868700f6122c321407b8046040451b4067804201cc76b903f1fba02ec033924312d100561b3836b0532005202bc0230d7619440b9822d01be05ea001c02306ce0dac14c80030a3601c400ac0231eae0d5a001c553014a005c02b88d1004603347fa80170006147c35c8071014a) (q (ReplayFast.packedGroup 6 0x46001803f0c06004c07480111d9a3422009c9f50156072c0e24011804a00ea007c001000a000c01a801f014a345c5028d0f159600945904001800600fc00780010f5e00a2000c0390006007c00780010cc600440028035007e180c00580170026009c0198787103e1fd46458fb919a5004e03182468023004c007c00f0c9e00e4001801f001e005c005854b06e1003e0528039000600840818005006a005c00d80e300c602240088a45001e2bc200dc039002e000c01a80210762029408189eb1f29004e0028003007200d400f803f0c06002c00b80010cc6004c00e8063004e00ac729813f00a2006c2d086551bc2332a00dccc50966006a015c021002e1e341d8802991a204fa013c021002e399c861813f0761007601c8003003e00043318005006a00840058017014a00cc733813f0762430c07180e9015a3e7a009c0010042005c05287cb1cce04fc1d890c300c61842002c03900420012004c00305ee3e3c77d81951f01000e906803900aa000c0058017036e0f5401e80771d9d000e05280210012040c0058017000603747ae8013003300647514013a45a3bec10c821b04263e047c781f10019000e2be8061066e00dc00180e700090026005801700aa203402a800b0012005c0f380428013016402a80210016005c0528009015a004a004c0550016005c004803d07a9004e013859b00aa002c00b8059004200b4009878f07aa118c01e80fb01c642ba009c02d00260154005801700b201040528163026a0f4c1ea801d02fa02bc01e804506563f941358650804f166c003859100b215340058017065e002402481630f1e011c11240098b36164402a854d0016005c00486890d161e3c1e983d5034a013c0148027015e2024111802b045a03f4193803104de0922024c59b000e164402c80550a9a002c00b802d0f1e0c1c1e981a508c64c9c1be800d0092012c027828f00a608ec00c8fd7024201d202cc05500af002c00b81b680ab008400580171865014e01080171da23b5c2b280bc80a3321464586551901006e80d801a809f1e3c6ba819a809b2af409f8c7c8023018c04480108007000c063402382a6008a025c0030511012600181e8808b07cc01140418006082a01fce0d004500f600186568077000c60c40378006252a01ad29d004500c60018d06803f25ec011401b80062b7a00ac00309e9004e36580228023000c5fe40098d9a008a003c0230006004428d81af004600440038f570025001e011800700124324008851b0a2600fc0a085190029004e001801f055e4ab2003c02300124324008851b0a26188401f818b002a08042f880068013008c81e80090022146c289857e8013008c0088f570006008c008851b0a2600fc00f86572166095c1578009202605044b189a109124322004c0030046004400f865721660abc18a80091f32144c08e8fdb019201640c1846d0026146c01f813b02a21d3c03c8133214a083c00640098046000c008801300d2146c289803f003e0294018865721660abc01a80ff020a08040a080090036078201ac02702864212018cf570045006e2428220802b008c00180a5003e25fc008851b0a2606b4081903d1f3209340b689630abe2462009c0230006004428d85130c4200fc28c8ed5003e0fa485e803500ca1c443df86cd0d121a1c35b8a37218a0dbc00990c9033611d436e8201082a429c0d6816f2079004e01180110a36144c9244011800600440d48023002a006c30e8023003e00f400a90bd01c6006c00886170aa60eec6bc801308c5006e01190bd007a007c86582351daa48b46d9806b003a006c07184e5037d0056008803d00763e643c68ed50062008c3c68ed5029e396c00f80150c3a0ec421c8041006e3cfa020c45f026900563c68ed5029e007c0898373002a3cfc6ad81710027058c0094015800602cc5d580830e26094441b8085087234dc1388226802300f400880150082010e6bc88c8802b008c2888014808300f401d809f1f310046008800300763e64052803d0086007c0f2897e802301049058023008240f401e803b1f32007c76a80451e7e44c401180bb0062187402f83b100221c4a022c023008200f489880230c3a00f472d83b10386117c0534041829e00f428f84ed207a00ec7cc801f217a010476a80bb0a063f6c0c08f0523de1d8c0cf40418046007c9168f0b22621874071403d808200f201fc01f00e6015201dc023007600fc736803c807f008c01d80a51e6639b4011803b09ca0f4a01ec023039e1e3c28b801f1af20774864403b8046029472d803b217a1b2c00f861d0c2e35e41dd90c9007a073c28b81dc807b040c071855308c61184323817f11cd00ee078803b2549007e01e804b0f1e007a01dc0230d96173c079401f8046029401f903d003e01147f78deb0092145c2c8803b0027004c112404980060122025c00300461444024c03f035e40f200fc5030046396c60b8119023a007c06d80490a2e0532024c03f207a00f428f85910b2e001c3c78012807f011476a81251c4a2cfc7cc403d8046146c01f8023008a3b5481e8f57007901160118003008a146c48f40458092011408f92291f31011601180a5009240f40258f99009a073c35c85110a2601149168199033a3cfc36682130432086c029800c809b008c00180a500963e64024903d009a013c28d8045033a) (ReplayFast.packedGroup 3 0x600e4010800b002e029400f8005015a0002002c005014a0054074802e800300e400b8003006a008400083b1000a3e54031808918f900060528039002e002c0018021007e007c00089eb02060064052803900060084081803f002e48b410d8219042600344f58008800300040018039003e015a000c039000a000c005801f002e000403180070c8e0d7a003c003007200d400f800b002e198c0198edb0476464c003400191a2003c01c8003003e00040028035014a00bc21c800b014a0044026802315522afc05585a101d22a3489e82050f2d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35670 : (runProg 6 (evenMask 217) (s35670,get4 s35670 0) p35670).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h56 h64 h72 h76 h79 h84 h92 h94 h99 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35670 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3722,(R (R Z7322 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R Z4899 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u108 Z1859 108),(R (R Z5614 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2661,Z6390,Z2661,Z2661⟩⟩,⟨⟨Z267,Z4056,Z7599,Z267⟩,⟨(R u7 Z1132 7),Z5218,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6662,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4576,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1379,(R (R Z5379 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u108 (R u99 Z2223 99) 108),(R Z5849 u127 127),(R u108 (R u99 Z2223 99) 108),(R u108 (R u99 Z2223 99) 108)⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),(R Z4797 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z5481,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6128,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3524,(R (R Z7085 u28 28) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,Z7375,(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),(R Z4951 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1900,(R (R Z5647 u56 56) u120 120),Z1900,Z1900⟩,⟨(R u84 Z2712 84),Z6446,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z309 7),Z4116,Z7685,(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5267 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R (R Z5771 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6733,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z548,(R (R Z4640 u56 56) u120 120),Z548,Z548⟩,⟨Z1484,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1484,Z1484⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3375,(R (R Z6936 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z780,(R Z4829 u76 76),Z780,Z780⟩,⟨Z1749,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1749,Z1749⟩,⟨(R u57 Z2509 57),Z6192,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7139,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R (R Z7451 u28 28) u92 92),(R u1 Z45 1)⟩,⟨Z1062,(R Z5001 u127 127),Z1062,Z1062⟩,⟨Z1937,(R (R Z5677 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2770,Z6514,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z342 7),Z4313,(R (R Z7746 u28 28) u92 92),(R u7 Z342 7)⟩,⟨(R (R Z1232 u72 72) u120 120),(R Z5306 u127 127),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨(R u121 Z2112 121),(R Z5801 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),Z6787,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z635,(R (R (R Z4727 u56 56) u120 120) u127 127),Z635,Z635⟩,⟨Z1577,Z5433,Z1577,Z1577⟩,⟨(R u126 Z2377 126),Z6012,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R (R Z6998 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1794 99),Z5532,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2560,(R (R Z6256 u28 28) u92 92),Z2560,Z2560⟩,⟨Z3627,Z7196,Z3627,Z3627⟩⟩⟩,⟨⟨⟨Z163,(R Z3975 u76 76),Z7533,Z163⟩,⟨Z1103,(R (R Z5033 u56 56) u120 120),Z1103,Z1103⟩,⟨Z1971,(R Z5707 u127 127),Z1971,Z1971⟩,⟨Z2864,(R (R Z6562 u28 28) u92 92),Z2864,Z2864⟩⟩,⟨⟨Z436,Z4472,Z7815,Z436⟩,⟨Z1288,(R Z5351 u127 127),Z1288,Z1288⟩,⟨(R u108 Z2164 108),Z5823,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u64 Z3219 64),Z6858,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z679,(R Z4749 u76 76),Z679,Z679⟩,⟨(R u64 Z1626 64),Z5457,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2411,(R (R Z6064 u28 28) u92 92),Z2411,Z2411⟩,⟨Z3470,Z7048,Z3470,Z3470⟩⟩,⟨⟨(R u84 Z903 84),(R Z4876 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1837,(R (R Z5569 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2610,Z6326,Z2610,Z2610⟩,⟨Z3689,(R (R Z7256 u28 28) u92 92),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3738,Z7342,(R u1 Z10 1)⟩,⟨(R u84 Z997 84),Z4921,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1863,(R Z5624 u127 127),Z1863,Z1863⟩,⟨Z2674,Z6400,Z2674,Z2674⟩⟩,⟨⟨Z290,Z4076,(R (R Z7643 u28 28) u92 92),Z290⟩,⟨(R u7 Z1141 7),Z5227,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5750 u56 56) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2956 121),Z6672,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4591,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1388 u92 92),Z5390,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u108 Z2269 108),(R (R Z5854 u56 56) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3331,Z6909,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z719 7),(R Z4803 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z5490,Z1723,Z1723⟩,⟨(R u64 Z2464 64),Z6146,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3533,Z7101,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,Z7390,(R u65 Z33 65)⟩,⟨Z1023,(R (R Z4963 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1908,(R Z5652 u127 127),Z1908,Z1908⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6456 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4220,(R (R Z7695 u28 28) u92 92),(R u7 Z317 7)⟩,⟨Z1177,(R (R Z5282 u56 56) u120 120),Z1177,Z1177⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5783 u56 56) u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u57 Z3022 57),Z6743,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4663 u56 56) u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1496 u94 94),Z5421,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2295,Z5968,Z2295,Z2295⟩,⟨Z3382,Z6953,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z4837 u76 76) u127 127),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1755,Z5512,Z1755,Z1755⟩,⟨(R u57 Z2521 57),Z6202,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,Z7158,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,Z7474,(R u65 Z65 65)⟩,⟨Z1072,(R (R Z5009 u56 56) u120 120),Z1072,Z1072⟩,⟨Z1951,Z5685,Z1951,Z1951⟩,⟨(R u126 Z2807 126),Z6526,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R (R Z7760 u28 28) u92 92),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5310 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),(R Z5810 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3095 u28 28) u44 44) u58 58),Z6823,(R (R (R Z3095 u28 28) u44 44) u58 58),(R (R (R Z3095 u28 28) u44 44) u58 58)⟩⟩,⟨⟨(R Z649 u79 79),(R Z4737 u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1581,Z5438,Z1581,Z1581⟩,⟨(R u126 Z2386 126),Z6032,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3439,Z7010,Z3439,Z3439⟩⟩,⟨⟨Z864,(R Z4862 u76 76),Z864,Z864⟩,⟨(R u99 Z1803 99),Z5540,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6272,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3653,(R (R Z7217 u28 28) u92 92),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3988 u76 76),Z7556,(R u84 Z183 84)⟩,⟨Z1109,(R (R Z5044 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1975,(R Z5716 u127 127),Z1975,Z1975⟩,⟨(R (R Z2875 u120 120) u127 127),Z6572,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨Z456,(R (R Z4504 u56 56) u120 120),Z7846,Z456⟩,⟨(R (R Z1313 u30 30) u58 58),Z5361,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u108 Z2177 108),(R (R Z5829 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6871,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z685,(R Z4774 u76 76),Z685,Z685⟩,⟨(R (R Z1656 u94 94) u128 128),Z5462,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2418,Z6082,Z2418,Z2418⟩,⟨Z3488,(R (R Z7058 u28 28) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z908,(R (R Z4882 u76 76) u127 127),Z908,Z908⟩,⟨(R u108 (R u99 Z1846 99) 108),(R (R Z5581 u56 56) u120 120),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2620,Z6342,Z2620,Z2620⟩,⟨Z3694,Z7267,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R (R Z7356 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u84 Z1003 84),Z4937,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1885,Z5632,Z1885,Z1885⟩,⟨Z2695,(R (R Z6412 u28 28) u92 92),Z2695,Z2695⟩⟩,⟨⟨(R Z294 u72 72),Z4087,(R (R Z7650 u28 28) u92 92),(R Z294 u72 72)⟩,⟨(R u7 Z1148 7),Z5248,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,Z5757,Z2041,Z2041⟩,⟨(R u121 Z2960 121),Z6704,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z515,Z4608,Z515,Z515⟩,⟨(R Z1392 u92 92),(R (R Z5400 u56 56) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u108 Z2274 108),(R Z5862 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3351,Z6918,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4811 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1734,(R Z5498 u127 127),Z1734,Z1734⟩,⟨(R u108 Z2487 108),Z6160,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3547,Z7120,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,Z7417,(R u1 Z37 1)⟩,⟨Z1044,(R (R Z4976 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1920,Z5661,Z1920,Z1920⟩,⟨Z2749,Z6482,Z2749,Z2749⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79),(R (R Z4244 u56 56) u120 120),(R (R Z7735 u28 28) u92 92),(R (R (R u71 (R Z333 u67 67) 71) u72 72) u79 79)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5289 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2083,(R Z5788 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6758,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z611,(R (R Z4699 u56 56) u120 120),Z611,Z611⟩,⟨Z1554,Z5425,Z1554,Z1554⟩,⟨(R (R Z2319 u46 46) u61 61),Z5984,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩,⟨⟨Z811,(R Z4842 u76 76),Z811,Z811⟩,⟨Z1759,Z5517,Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z6226,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,Z7176,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z7506,(R u65 Z69 65)⟩,⟨Z1076,Z5017,Z1076,Z1076⟩,⟨Z1959,Z5693,Z1959,Z1959⟩,⟨(R Z2821 u120 120),(R (R Z6538 u28 28) u92 92),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4380,(R (R Z7767 u28 28) u92 92),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5320,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R (R Z5814 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6840 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,(R Z4741 u76 76),Z653,Z653⟩,⟨(R (R Z1602 u79 79) u127 127),Z5446,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u126 Z2393 126),Z6044,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7024,Z3446,Z3446⟩⟩,⟨⟨(R Z888 u20 20),(R Z4866 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5549,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2590,Z6292,Z2590,Z2590⟩,⟨Z3663,Z7235,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4011 u76 76),Z7582,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5053 u127 127),Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z5725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z6598,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z472,Z4528,Z472,Z472⟩,⟨(R (R Z1337 u92 92) u94 94),Z5367,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R Z2212 u44 44),(R (R Z5835 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6882,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z693,(R Z4784 u76 76),Z693,Z693⟩,⟨(R Z1680 u35 35),Z5469,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2428,Z6100,Z2428,Z2428⟩,⟨Z3500,Z7068,Z3500,Z3500⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1850 99),(R Z5586 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2646,Z6356,Z2646,Z2646⟩,⟨Z3710,Z7293,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z7364,(R u65 Z21 65)⟩,⟨(R u84 Z1012 84),Z4947,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1895,(R (R Z5640 u56 56) u120 120),Z1895,Z1895⟩,⟨(R u84 Z2702 84),Z6432,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z298,Z4100,Z7661,Z298⟩,⟨(R u71 Z1163 71),Z5260,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2054 u56 56),Z5761,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2964 121),Z6712,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z4623,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1464,(R (R Z5409 u56 56) u120 120),Z1464,Z1464⟩,⟨(R u108 Z2282 108),(R Z5868 u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3357,Z6923,Z3357,Z3357⟩⟩,⟨⟨Z771,(R (R (R Z4823 u56 56) u76 76) u120 120),Z771,Z771⟩,⟨Z1741,(R (R Z5503 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2495,Z6178,Z2495,Z2495⟩,⟨Z3564,(R (R Z7132 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R (R Z7445 u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z1051,Z4985,Z1051,Z1051⟩,⟨Z1924,(R Z5671 u127 127),Z1924,Z1924⟩,⟨Z2761,(R (R Z6494 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),Z4276,(R (R Z7740 u28 28) u92 92),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),(R Z5795 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),Z6773,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z623,(R Z4720 u127 127),Z623,Z623⟩,⟨Z1564,Z5429,Z1564,Z1564⟩,⟨Z2344,Z5996,Z2344,Z2344⟩,⟨Z3422,(R (R Z6992 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4848 u76 76) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z5521,Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z6244,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7182,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R (R Z7526 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5026 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1965,(R (R Z5699 u56 56) u120 120),Z1965,Z1965⟩,⟨(R Z2848 u56 56),(R (R Z6550 u28 28) u92 92),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4411 u56 56) u120 120),Z7785,(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5336,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5819,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R (R Z6846 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4745 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,(R Z5453 u127 127),Z1606,Z1606⟩,⟨Z2403,Z6052,Z2403,Z2403⟩,⟨Z3455,Z7037,Z3455,Z3455⟩⟩,⟨⟨Z897,(R Z4872 u76 76),Z897,Z897⟩,⟨Z1818,(R Z5558 u127 127),Z1818,Z1818⟩,⟨Z2602,Z6308,Z2602,Z2602⟩,⟨Z3671,(R (R Z7251 u28 28) u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4036 u76 76),(R (R Z7592 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),Z5198,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1997 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6622,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z484,Z4556,Z484,Z484⟩,⟨Z1358,Z5375,Z1358,Z1358⟩,⟨(R u108 Z2219 108),Z5841,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩,⟨⟨(R Z702 u94 94),(R Z4793 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z5474,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2449 u79 79),Z6116,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3517,Z7076,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z944 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u99 Z1854 99),Z5598,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u99 Z2655 99),Z6370,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3716,Z7298,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,Z7326,(R u1 Z5 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1860,(R Z5616 u127 127),Z1860,Z1860⟩,⟨Z2666,Z6392,Z2666,Z2666⟩⟩,⟨⟨Z268,Z4060,Z7618,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5219 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5746 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4579 u56 56) u120 120),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1384,Z5380,Z1384,Z1384⟩,⟨(R u108 (R u99 Z2224 99) 108),(R (R Z5850 u56 56) u120 120),(R u108 (R u99 Z2224 99) 108),(R u108 (R u99 Z2224 99) 108)⟩,⟨Z3325,Z6896,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4798 u76 76) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5483,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,(R (R Z6130 u28 28) u92 92),Z2454,Z2454⟩,⟨Z3527,Z7086,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,Z7383,(R u65 Z30 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4952,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1902,(R Z5649 u127 127),Z1902,Z1902⟩,⟨(R Z2713 u120 120),Z6448,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4120 u127 127),(R (R Z7691 u28 28) u92 92),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),Z5270,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,(R (R Z5776 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u57 Z3019 57),(R (R Z6738 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z551,(R Z4648 u127 127),Z551,Z551⟩,⟨Z1485,(R Z5417 u127 127),Z1485,Z1485⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5956,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3376,Z6937,Z3376,Z3376⟩⟩,⟨⟨Z782,(R Z4831 u76 76),Z782,Z782⟩,⟨Z1750,(R Z5508 u127 127),Z1750,Z1750⟩,⟨(R u57 Z2512 57),(R (R Z6194 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7146,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,Z7455,(R u65 Z62 65)⟩,⟨Z1064,Z5002,Z1064,Z1064⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5679 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2771,Z6516,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z343 7),Z4316,(R (R Z7747 u28 28) u92 92),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5307 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R (R Z5804 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3069 u127 127),Z6788,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z644,(R (R (R Z4728 u56 56) u120 120) u127 127),Z644,Z644⟩,⟨Z1578,Z5434,Z1578,Z1578⟩,⟨(R u126 Z2380 126),Z6020,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R (R Z6999 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),(R Z4857 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1797 99),Z5534,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2563,Z6260,Z2563,Z2563⟩,⟨Z3633,Z7197,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3976 u76 76),Z7540,(R Z164 u20 20)⟩,⟨Z1105,Z5036,Z1105,Z1105⟩,⟨Z1972,Z5710,Z1972,Z1972⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z6564 u28 28) u92 92),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z440,Z4480,Z7834,Z440⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5353,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z5824,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u64 Z3220 64),Z6860,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z680,(R (R Z4750 u76 76) u127 127),Z680,Z680⟩,⟨Z1640,Z5458,Z1640,Z1640⟩,⟨Z2412,Z6068,Z2412,Z2412⟩,⟨Z3471,Z7054,Z3471,Z3471⟩⟩,⟨⟨(R u84 Z904 84),(R Z4877 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1839 u35 35) u44 44),(R (R Z5574 u56 56) u120 120),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2611,Z6328,Z2611,Z2611⟩,⟨Z3690,Z7259,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7347,(R u1 Z12 1)⟩,⟨(R u84 Z999 84),Z4926,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1864 108),Z5625,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2680,Z6404,Z2680,Z2680⟩⟩,⟨⟨Z291,Z4079,(R (R Z7646 u28 28) u92 92),Z291⟩,⟨(R u7 Z1143 7),Z5231,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2957 121),Z6680,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4592,Z493,Z493⟩,⟨(R Z1389 u92 92),(R (R Z5394 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u108 Z2270 108),(R (R Z5857 u56 56) u120 120),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3333,Z6911,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R Z4805 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R (R Z5491 u56 56) u120 120),Z1724,Z1724⟩,⟨(R u64 Z2474 64),Z6148,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3534,(R (R Z7108 u28 28) u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3800,(R (R Z7401 u28 28) u92 92),(R (R u65 Z34 65) u67 67)⟩,⟨Z1032,(R Z4965 u127 127),Z1032,Z1032⟩,⟨Z1911,Z5654,Z1911,Z1911⟩,⟨(R (R Z2741 u54 54) u61 61),Z6460,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4224,(R (R Z7696 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1182,Z5283,Z1182,Z1182⟩,⟨(R (R Z2080 u72 72) u120 120),Z5784,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u57 Z3029 57),Z6746,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,(R Z4672 u127 127),Z599,Z599⟩,⟨(R Z1497 u94 94),Z5422,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2310,Z5972,Z2310,Z2310⟩,⟨Z3384,(R (R Z6961 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R Z4838 u76 76),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1756,Z5513,Z1756,Z1756⟩,⟨(R u57 Z2524 57),Z6212,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3589,Z7165,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,Z7476,(R u65 Z66 65)⟩,⟨Z1073,Z5013,Z1073,Z1073⟩,⟨Z1953,(R Z5686 u127 127),Z1953,Z1953⟩,⟨(R u126 Z2815 126),Z6532,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4356,(R (R Z7761 u28 28) u92 92),(R u1 Z392 1)⟩,⟨(R u57 Z1253 57),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2123 121),(R (R Z5811 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u108 Z3105 108),Z6827,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z650,(R Z4738 u76 76),Z650,Z650⟩,⟨Z1584,Z5439,Z1584,Z1584⟩,⟨(R u126 Z2388 126),Z6034,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,Z7011,Z3441,Z3441⟩⟩,⟨⟨Z882,(R Z4863 u76 76),Z882,Z882⟩,⟨(R u99 Z1805 99),Z5542,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6276,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3656,Z7221,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z3996 u76 76),(R (R Z7568 u28 28) u92 92),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1112,(R Z5046 u127 127),Z1112,Z1112⟩,⟨Z1976,Z5718,Z1976,Z1976⟩,⟨(R (R Z2876 u120 120) u127 127),Z6580,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z459,Z4519,Z7852,Z459⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5362 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2187,(R (R Z5832 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6872,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z687,(R Z4777 u76 76),Z687,Z687⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5463 u127 127),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2423,Z6084,Z2423,Z2423⟩,⟨Z3489,Z7059,Z3489,Z3489⟩⟩,⟨⟨Z909,(R Z4883 u76 76),Z909,Z909⟩,⟨(R u99 Z1847 99),(R Z5583 u127 127),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2634 u35 35),Z6348,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3696,Z7280,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R (R Z7357 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u84 Z1006 84),Z4939,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1888,Z5634,Z1888,Z1888⟩,⟨(R u84 Z2696 84),Z6416,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z295 u72 72),Z4088,(R (R Z7651 u28 28) u92 92),(R Z295 u72 72)⟩,⟨(R u7 Z1149 7),(R (R Z5255 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,(R (R Z5758 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u121 Z2961 121),Z6706,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,(R (R Z4611 u56 56) u120 120),Z519,Z519⟩,⟨Z1393,(R Z5402 u127 127),Z1393,Z1393⟩,⟨(R u108 Z2276 108),(R Z5865 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3352,Z6919,Z3352,Z3352⟩⟩,⟨⟨Z758,(R (R Z4812 u76 76) u127 127),Z758,Z758⟩,⟨Z1735,Z5499,Z1735,Z1735⟩,⟨Z2489,Z6168,Z2489,Z2489⟩,⟨Z3550,(R (R Z7128 u28 28) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,Z7428,(R u1 Z38 1)⟩,⟨Z1046,(R Z4978 u127 127),Z1046,Z1046⟩,⟨Z1921,(R Z5662 u127 127),Z1921,Z1921⟩,⟨Z2751,Z6484,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z335 7),Z4248,(R (R Z7736 u28 28) u92 92),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),Z5290,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2086 57),Z5789,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6759,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,(R (R Z4709 u56 56) u120 120),Z615,Z615⟩,⟨Z1557,Z5426,Z1557,Z1557⟩,⟨(R (R Z2320 u46 46) u61 61),Z5988,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3390,Z6979,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),(R Z4843 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R (R Z5518 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u121 Z2542 121),Z6232,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R (R Z7178 u28 28) u92 92),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,Z7509,(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5018 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1960,(R (R Z5695 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2825,(R (R Z6540 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),Z4383,(R (R Z7768 u28 28) u92 92),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5323,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2131,(R (R (R Z5815 u56 56) u120 120) u127 127),Z2131,Z2131⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6842 u28 28) u92 92),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z654,(R Z4742 u76 76),Z654,Z654⟩,⟨(R (R Z1603 u79 79) u127 127),Z5450,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R u126 Z2394 126),Z6046,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3447,Z7025,Z3447,Z3447⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4867 u76 76) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5550 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2596,Z6296,Z2596,Z2596⟩,⟨Z3665,Z7242,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4012 u76 76),(R (R Z7588 u28 28) u92 92),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,(R (R Z5054 u56 56) u120 120),Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z5730,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z6600,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,Z4540,Z473,Z473⟩,⟨(R Z1339 u94 94),(R (R Z5370 u56 56) u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2213 u35 35) u44 44),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6883,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z696,(R Z4785 u76 76),Z696,Z696⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5470 u56 56) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2429,Z6104,Z2429,Z2429⟩,⟨Z3501,Z7070,Z3501,Z3501⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4888 u76 76) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1851 99),Z5590,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u99 Z2647 99),Z6360,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3712,Z7294,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7367,(R u65 Z22 65)⟩,⟨(R u84 Z1015 84),Z4948,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1897,(R Z5642 u127 127),Z1897,Z1897⟩,⟨Z2706,Z6438,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z302 7),Z4108,Z7673,(R u7 Z302 7)⟩,⟨(R u71 Z1165 71),Z5261,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2055 u56 56),(R (R Z5765 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6725,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4624,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5411 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2285 108),(R (R Z5869 u56 56) u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3359,Z6926,Z3359,Z3359⟩⟩,⟨⟨Z774,(R Z4824 u76 76),Z774,Z774⟩,⟨Z1743,Z5504,Z1743,Z1743⟩,⟨(R u108 Z2498 108),Z6180,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3566,(R (R Z7134 u28 28) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R (R Z7447 u28 28) u92 92),(R u1 Z42 1)⟩,⟨Z1054,(R Z4990 u127 127),Z1054,Z1054⟩,⟨Z1925,Z5672,Z1925,Z1925⟩,⟨Z2766,(R (R Z6496 u28 28) u92 92),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z339 7),Z4279,(R (R Z7742 u28 28) u92 92),(R u7 Z339 7)⟩,⟨Z1210,(R Z5297 u127 127),Z1210,Z1210⟩,⟨(R u57 Z2097 57),Z5798,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6774,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,(R (R Z4723 u56 56) u120 120),Z625,Z625⟩,⟨Z1566,(R Z5430 u127 127),Z1566,Z1566⟩,⟨Z2345,Z6000,Z2345,Z2345⟩,⟨Z3424,(R (R Z6993 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R Z4849 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z5524,Z1764,Z1764⟩,⟨(R u121 Z2550 121),Z6248,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3612,Z7183,Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R (R Z7528 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5027,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1966,(R (R Z5702 u56 56) u120 120),Z1966,Z1966⟩,⟨(R Z2849 u56 56),(R (R Z6552 u28 28) u92 92),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4412 u56 56) u120 120),Z7803,(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R Z5337 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5820 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3205 126),(R (R Z6847 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4746 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,Z5454,Z1614,Z1614⟩,⟨Z2404,Z6056,Z2404,Z2404⟩,⟨Z3456,Z7038,Z3456,Z3456⟩⟩,⟨⟨Z899,(R (R (R Z4873 u56 56) u76 76) u120 120),Z899,Z899⟩,⟨Z1830,Z5562,Z1830,Z1830⟩,⟨Z2605,(R (R Z6310 u28 28) u92 92),Z2605,Z2605⟩,⟨Z3675,(R (R Z7252 u28 28) u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R Z7594 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5205 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2007 71),(R Z5737 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),Z6626,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z485,Z4560,Z485,Z485⟩,⟨(R Z1364 u28 28),Z5376,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u99 Z2220 99) 108),(R Z5842 u127 127),(R u108 (R u99 Z2220 99) 108),(R u108 (R u99 Z2220 99) 108)⟩,⟨Z3320,(R (R Z6891 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R Z703 u94 94),(R Z4794 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5475,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6120,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3519,Z7077,Z3519,Z3519⟩⟩,⟨⟨(R u84 Z945 84),(R Z4896 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1855 108),Z5599,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u99 Z2656 99),Z6380,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3718,Z7301,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R (R Z7333 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z961,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),Z961,Z961⟩,⟨(R u108 Z1861 108),Z5618,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2668,Z6394,Z2668,Z2668⟩⟩,⟨⟨Z269,Z4063,Z7620,Z269⟩,⟨(R u7 Z1137 7),(R Z5221 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R (R Z5747 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6666,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4580 u56 56) u120 120),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1385,(R Z5381 u127 127),Z1385,Z1385⟩,⟨(R u99 Z2230 99),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3326,Z6901,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4799 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5485 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u64 Z2462 64),(R (R Z6132 u28 28) u92 92),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3530,Z7087,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7385,(R u65 Z31 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4953,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1903,(R (R Z5650 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2719,Z6452,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),Z4216,(R (R Z7692 u28 28) u92 92),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R Z5778 u127 127),Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z6740,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,Z4651,Z557,Z557⟩,⟨Z1487,Z5419,Z1487,Z1487⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5960,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3378,Z6940,Z3378,Z3378⟩⟩,⟨⟨Z783,(R Z4832 u76 76),Z783,Z783⟩,⟨Z1752,Z5509,Z1752,Z1752⟩,⟨(R u57 Z2515 57),(R (R Z6196 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,Z7147,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,Z7463,(R u65 Z63 65)⟩,⟨Z1067,Z5006,Z1067,Z1067⟩,⟨(R (R Z1948 u46 46) u54 54),Z5680,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6522,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4328,(R (R Z7754 u28 28) u92 92),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z5308,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R (R Z5808 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R (R Z6808 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R Z646 u79 79),(R Z4734 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1579,Z5435,Z1579,Z1579⟩,⟨(R u126 Z2382 126),Z6024,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,(R (R Z7000 u28 28) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z856 65),(R Z4860 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1799 99),Z5535,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2576,Z6264,Z2576,Z2576⟩,⟨Z3635,(R (R Z7205 u28 28) u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z3983 u76 76),Z7552,(R Z165 u20 20)⟩,⟨Z1106,(R (R Z5039 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1973,(R (R Z5714 u56 56) u120 120),Z1973,Z1973⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z6566 u28 28) u92 92),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨Z452,Z4488,Z7835,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5357,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2173 108),(R (R Z5825 u56 56) u120 120),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u64 Z3221 64),Z6861,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z682,(R Z4768 u76 76),Z682,Z682⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5459,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2413,Z6078,Z2413,Z2413⟩,⟨Z3472,Z7055,Z3472,Z3472⟩⟩,⟨⟨(R u84 Z905 84),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z5576 u127 127),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,⟨Z2612,Z6332,Z2612,Z2612⟩,⟨Z3691,Z7262,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R (R Z7353 u28 28) u92 92),(R u1 Z13 1)⟩,⟨(R u84 Z1000 84),Z4927,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1871,(R (R Z5629 u56 56) u120 120),Z1871,Z1871⟩,⟨(R (R Z2691 u20 20) u56 56),Z6408,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z292,Z4083,(R (R Z7647 u28 28) u92 92),Z292⟩,⟨(R u7 Z1145 7),(R (R Z5232 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5752 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6686,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z503,Z4596,Z503,Z503⟩,⟨(R Z1390 u92 92),Z5395,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u108 Z2271 108),(R (R Z5860 u56 56) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3337,Z6912,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R Z4806 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5493 u127 127),Z1726,Z1726⟩,⟨(R (R Z2476 u44 44) u46 46),Z6150,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3545,Z7110,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3801,Z7405,Z35⟩,⟨Z1034,Z4966,Z1034,Z1034⟩,⟨Z1914,Z5655,Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),Z6472,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),Z4227,Z7699,(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),(R Z5284 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5786 u56 56) u120 120),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u57 Z3030 57),Z6748,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z602,(R (R Z4683 u56 56) u120 120),Z602,Z602⟩,⟨(R Z1498 u94 94),Z5423,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5976,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3385,Z6965,Z3385,Z3385⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z4839 u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1757,Z5515,Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z6216,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,Z7171,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R (R Z7491 u28 28) u92 92),(R u65 Z67 65)⟩,⟨Z1074,Z5015,Z1074,Z1074⟩,⟨Z1954,(R (R Z5690 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u126 Z2816 126),(R (R Z6534 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4359 u56 56) u120 120),(R (R Z7762 u28 28) u92 92),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z5312 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z5812,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6833,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4739 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1590,(R (R Z5440 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u126 Z2390 126),Z6036,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,Z7014,Z3443,Z3443⟩⟩,⟨⟨(R Z885 u20 20),(R Z4864 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1808 99),Z5543,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6284,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3658,(R (R Z7228 u28 28) u92 92),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4007 u76 76),Z7572,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5048 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1977,Z5723,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z6584,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z461,Z4520,Z461,Z461⟩,⟨Z1322,Z5363,Z1322,Z1322⟩,⟨Z2189,Z5833,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6875,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z689,(R Z4778 u76 76),Z689,Z689⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨Z2425,Z6090,Z2425,Z2425⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩,⟨⟨Z910,(R Z4884 u76 76),Z910,Z910⟩,⟨(R u99 Z1848 99),(R (R Z5584 u56 56) u120 120),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2642 99),Z6350,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3707,Z7281,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z7359 u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),Z4940,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,(R (R Z5635 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2700,Z6418,Z2700,Z2700⟩⟩,⟨⟨(R Z296 u72 72),Z4091,Z7654,(R Z296 u72 72)⟩,⟨(R u71 Z1158 71),(R Z5257 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z5759,Z2052,Z2052⟩,⟨(R u121 Z2962 121),Z6708,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z535,(R (R Z4612 u56 56) u120 120),Z535,Z535⟩,⟨Z1447,(R (R Z5405 u56 56) u120 120),Z1447,Z1447⟩,⟨(R u108 Z2279 108),(R (R Z5866 u56 56) u120 120),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3353,Z6920,Z3353,Z3353⟩⟩,⟨⟨Z765,(R Z4813 u76 76),Z765,Z765⟩,⟨Z1738,(R (R Z5500 u56 56) u120 120),Z1738,Z1738⟩,⟨(R u108 Z2491 108),Z6172,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3551,(R (R Z7129 u28 28) u92 92),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,Z7438,(R u1 Z39 1)⟩,⟨Z1047,Z4981,Z1047,Z1047⟩,⟨Z1922,Z5665,Z1922,Z1922⟩,⟨Z2752,Z6488,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z336 7),Z4272,(R (R Z7738 u28 28) u92 92),(R u7 Z336 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5292,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),(R (R Z5793 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R (R Z6769 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,(R (R Z4711 u56 56) u120 120),Z620,Z620⟩,⟨Z1558,Z5427,Z1558,Z1558⟩,⟨Z2336,(R (R Z5990 u28 28) u92 92),Z2336,Z2336⟩,⟨Z3413,(R (R Z6982 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),(R Z4845 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5519,Z1761,Z1761⟩,⟨(R u121 Z2544 121),Z6236,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,Z7179,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R (R Z7523 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨Z1962,Z5696,Z1962,Z1962⟩,⟨Z2836,(R (R Z6546 u28 28) u92 92),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z422 65),Z4392,Z7770,(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R (R Z5324 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R Z5816 u127 127),Z2136,Z2136⟩,⟨(R u126 Z3197 126),(R (R Z6843 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z657,(R Z4743 u76 76),Z657,Z657⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5451 u56 56) u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2401,Z6048,Z2401,Z2401⟩,⟨Z3449,Z7026,Z3449,Z3449⟩⟩,⟨⟨(R u84 Z892 84),(R Z4868 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5551,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2598,Z6300,Z2598,Z2598⟩,⟨Z3668,(R (R Z7248 u28 28) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4019 u76 76),(R (R Z7589 u28 28) u92 92),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5731 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2946 57),Z6610,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z476,(R (R Z4543 u56 56) u120 120),Z476,Z476⟩,⟨(R (R Z1340 u92 92) u94 94),Z5371,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u108 Z2216 108),(R Z5837 u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3317,Z6884,Z3317,Z3317⟩⟩,⟨⟨(R Z699 u94 94),(R Z4787 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z5471,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z6112,Z2432,Z2432⟩,⟨Z3503,(R (R Z7072 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R (R Z5595 u56 56) u120 120),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,⟨(R u99 Z2649 99),(R (R Z6362 u28 28) u92 92),(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3713,Z7295,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,Z7371,(R u65 Z23 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4949 u56 56) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1898,(R (R Z5644 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u84 Z2707 84),Z6440,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4111 u56 56) u120 120),Z7675,(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z5265 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2056 u56 56),Z5766,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6728,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z4636,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5412 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2289 108),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3372,Z6932,Z3372,Z3372⟩⟩,⟨⟨Z777,(R (R Z4825 u76 76) u127 127),Z777,Z777⟩,⟨Z1744,(R Z5505 u127 127),Z1744,Z1744⟩,⟨(R Z2504 u128 128),Z6184,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3568,(R (R Z7135 u28 28) u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R (R Z7448 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z1058,Z4992,Z1058,Z1058⟩,⟨Z1928,Z5673,Z1928,Z1928⟩,⟨Z2767,Z6500,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4303 u56 56) u120 120),(R (R Z7743 u28 28) u92 92),(R u7 Z340 7)⟩,⟨(R u84 Z1213 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2099 57),(R (R Z5799 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),Z6777,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z631,(R (R Z4724 u56 56) u120 120),Z631,Z631⟩,⟨Z1569,Z5431,Z1569,Z1569⟩,⟨Z2346,Z6008,Z2346,Z2346⟩,⟨Z3425,(R (R Z6995 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z845 65),(R Z4852 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1792 99),(R (R Z5529 u56 56) u120 120),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u121 Z2551 121),Z6252,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3613,Z7185,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R (R Z7529 u28 28) u92 92),Z141⟩,⟨(R (R Z1101 u30 30) u54 54),Z5029,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1968,(R (R Z5705 u56 56) u120 120),Z1968,Z1968⟩,⟨(R Z2850 u56 56),(R (R Z6558 u28 28) u92 92),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4453,Z7806,(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5345,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5821,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6850,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4747 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u64 Z1615 64),Z5455,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2405,Z6060,Z2405,Z2405⟩,⟨Z3458,(R (R Z7043 u28 28) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u84 Z901 84),(R Z4874 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R (R Z5563 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2607,(R (R Z6312 u28 28) u92 92),Z2607,Z2607⟩,⟨Z3677,(R (R Z7254 u28 28) u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4048 u76 76) u127 127),(R (R Z7595 u28 28) u92 92),Z247⟩,⟨(R Z1128 u94 94),Z5206,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z5740 u56 56) u120 120),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2950 121),Z6628,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z486,Z4563,Z486,Z486⟩,⟨(R Z1365 u28 28),Z5377,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2221 108),(R (R Z5844 u56 56) u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨(R Z704 u94 94),(R Z4795 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5479,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6124,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3521,Z7083,Z3521,Z3521⟩⟩,⟨⟨(R u84 Z947 84),(R (R Z4897 u76 76) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1857,Z5602,Z1857,Z1857⟩,⟨(R u99 Z2658 99),Z6382,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3719,Z7308,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,Z7337,(R u1 Z7 1)⟩,⟨(R Z969 u67 67),(R (R Z4903 u76 76) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u108 Z1862 108),(R (R Z5622 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2669,Z6398,Z2669,Z2669⟩⟩,⟨⟨Z270,Z4067,Z7637,Z270⟩,⟨(R u7 Z1139 7),Z5224,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z5748,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6668,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z491,(R Z4588 u127 127),Z491,Z491⟩,⟨Z1386,(R (R Z5387 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u99 Z2233 99),(R Z5852 u127 127),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3328,(R (R Z6907 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R Z4800 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,(R Z5487 u127 127),Z1717,Z1717⟩,⟨Z2463,Z6136,Z2463,Z2463⟩,⟨Z3531,(R (R Z7097 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,Z7386,(R u65 Z32 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4956,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1905,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1905,Z1905⟩,⟨Z2735,(R (R Z6454 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z316 7),Z4219,(R (R Z7694 u28 28) u92 92),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2078 u72 72),(R (R Z5780 u56 56) u120 120),(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z3021 57),Z6742,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4659,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1495 u94 94),Z5420,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5964,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3380,(R (R Z6949 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z800,(R (R (R Z4835 u56 56) u76 76) u120 120),Z800,Z800⟩,⟨Z1754,Z5511,Z1754,Z1754⟩,⟨(R u57 Z2518 57),Z6200,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3578,Z7150,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3839,Z7466,(R u65 Z64 65)⟩,⟨Z1070,Z5008,Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5684 u56 56) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6524,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z387,Z4331,(R (R Z7756 u28 28) u92 92),Z387⟩,⟨(R u57 Z1242 57),(R Z5309 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z5809,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3076 64),Z6812,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4736 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1580,Z5437,Z1580,Z1580⟩,⟨(R u126 Z2384 126),Z6028,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3437,Z7003,Z3437,Z3437⟩⟩,⟨⟨Z859,(R Z4861 u76 76),Z859,Z859⟩,⟨(R u99 Z1802 99),(R (R Z5539 u56 56) u120 120),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6270,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3641,Z7209,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z3984 u76 76),Z7554,(R Z166 u20 20)⟩,⟨Z1108,(R Z5041 u127 127),Z1108,Z1108⟩,⟨Z1974,Z5715,Z1974,Z1974⟩,⟨(R Z2874 u120 120),(R (R Z6568 u28 28) u92 92),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z453,(R (R Z4503 u56 56) u120 120),Z7840,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5360 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2175 108),(R Z5827 u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3231,Z6869,Z3231,Z3231⟩⟩,⟨⟨Z683,(R Z4773 u76 76),Z683,Z683⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5461 u56 56) u120 120),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2415,Z6080,Z2415,Z2415⟩,⟨Z3475,Z7056,Z3475,Z3475⟩⟩,⟨⟨(R u84 Z906 84),(R Z4881 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1845 99),(R Z5580 u127 127),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2613,Z6340,Z2613,Z2613⟩,⟨Z3692,Z7266,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R (R Z7354 u28 28) u92 92),(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),(R (R Z4934 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1879,(R Z5631 u127 127),Z1879,Z1879⟩,⟨Z2694,(R (R Z6410 u28 28) u92 92),Z2694,Z2694⟩⟩,⟨⟨Z293,Z4084,(R (R Z7649 u28 28) u92 92),Z293⟩,⟨(R u7 Z1146 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z5753,Z2030,Z2030⟩,⟨(R u121 Z2959 121),Z6688,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z514,Z4599,Z514,Z514⟩,⟨(R Z1391 u92 92),Z5399,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u108 Z2273 108),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3339,Z6914,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,(R (R Z5496 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u108 Z2485 108),Z6152,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3546,(R (R Z7118 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R (R Z7413 u28 28) u92 92),(R u1 Z36 1)⟩,⟨Z1038,Z4969,Z1038,Z1038⟩,⟨Z1919,(R (R Z5660 u56 56) u120 120),Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),Z6476,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4243 u56 56) u120 120),(R (R Z7733 u28 28) u92 92),(R u71 Z332 71)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5285,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R (R Z5787 u56 56) u120 120) u127 127),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u57 Z3031 57),(R (R Z6754 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z609,Z4688,Z609,Z609⟩,⟨Z1553,Z5424,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z5980,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3386,(R (R Z6972 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z4841 u76 76),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1758,Z5516,Z1758,Z1758⟩,⟨(R u121 Z2538 121),Z6224,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3594,Z7173,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R (R Z7502 u28 28) u92 92),(R u65 Z68 65)⟩,⟨Z1075,Z5016,Z1075,Z1075⟩,⟨Z1957,(R Z5692 u127 127),Z1957,Z1957⟩,⟨(R u126 Z2818 126),(R (R Z6536 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4360 u56 56) u120 120),(R (R Z7766 u28 28) u92 92),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5317,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2126 121),(R Z5813 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6839 u28 28) u92 92),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z652,(R Z4740 u76 76),Z652,Z652⟩,⟨(R Z1600 u79 79),Z5441,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u126 Z2391 126),Z6040,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,Z7022,Z3445,Z3445⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5548 u56 56) u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2589,Z6288,Z2589,Z2589⟩,⟨Z3661,Z7232,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4008 u76 76),(R (R Z7578 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R (R Z5051 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u7 Z1981 7),(R Z5724 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z462,Z4524,Z462,Z462⟩,⟨(R (R Z1336 u92 92) u94 94),Z5366,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5834 u127 127),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6881,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z691,(R (R (R Z4781 u56 56) u76 76) u120 120),Z691,Z691⟩,⟨(R u1 Z1666 1),Z5466,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2427,Z6092,Z2427,Z2427⟩,⟨Z3498,Z7067,Z3498,Z3498⟩⟩,⟨⟨Z915,(R Z4885 u76 76),Z915,Z915⟩,⟨(R u108 (R u99 Z1849 99) 108),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨(R u99 Z2645 99),Z6352,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3708,Z7291,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R (R Z7360 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R u84 Z1009 84),Z4946,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1894,(R Z5637 u127 127),Z1894,Z1894⟩,⟨(R u84 Z2701 84),Z6428,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z297 u72 72),Z4092,Z7659,(R Z297 u72 72)⟩,⟨(R u71 Z1161 71),Z5258,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),(R Z5760 u127 127),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2963 121),Z6710,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4620 u127 127),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1461,(R Z5407 u127 127),Z1461,Z1461⟩,⟨(R u108 Z2280 108),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3355,(R (R Z6922 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z770,(R Z4816 u76 76),Z770,Z770⟩,⟨Z1739,(R Z5502 u127 127),Z1739,Z1739⟩,⟨(R u108 Z2493 108),Z6176,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3563,(R (R Z7131 u28 28) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R (R Z7444 u28 28) u92 92),(R u1 Z40 1)⟩,⟨Z1049,Z4982,Z1049,Z1049⟩,⟨Z1923,(R (R Z5669 u56 56) u120 120),Z1923,Z1923⟩,⟨Z2755,Z6492,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z337 7),Z4275,(R (R Z7739 u28 28) u92 92),(R u7 Z337 7)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5294,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u57 Z2091 57),Z5794,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z6771,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R (R Z4712 u56 56) u120 120),Z621,Z621⟩,⟨Z1560,(R (R Z5428 u56 56) u120 120),Z1560,Z1560⟩,⟨Z2342,(R (R Z5992 u28 28) u92 92),Z2342,Z2342⟩,⟨Z3415,Z6986,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z5520 u127 127),Z1762,Z1762⟩,⟨(R u121 Z2547 121),Z6240,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z7180,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R (R Z7525 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5020 u127 127),Z1082,Z1082⟩,⟨Z1963,(R Z5697 u127 127),Z1963,Z1963⟩,⟨Z2839,(R (R Z6548 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z424 65),Z4408,Z7782,(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5330,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5817,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R (R Z6845 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z663,(R Z4744 u76 76),Z663,Z663⟩,⟨(R (R Z1605 u79 79) u127 127),Z5452,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2402,Z6050,Z2402,Z2402⟩,⟨Z3454,Z7028,Z3454,Z3454⟩⟩,⟨⟨(R u84 Z894 84),(R Z4869 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5557,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2599,Z6304,Z2599,Z2599⟩,⟨Z3670,(R (R Z7249 u28 28) u92 92),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4020 u76 76),(R (R Z7591 u28 28) u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5056 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),Z5734,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2947 57),Z6618,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z483,(R (R Z4544 u56 56) u120 120),Z483,Z483⟩,⟨Z1341,(R Z5372 u127 127),Z1341,Z1341⟩,⟨(R u108 (R u99 Z2217 99) 108),(R (R Z5840 u56 56) u120 120),(R u108 (R u99 Z2217 99) 108),(R u108 (R u99 Z2217 99) 108)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R Z701 u94 94),(R Z4788 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),(R Z5472 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z6114,Z2438,Z2438⟩,⟨Z3505,Z7073,Z3505,Z3505⟩⟩,⟨⟨Z943,(R Z4892 u76 76),Z943,Z943⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z5597 u127 127),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R u99 Z2651 99),(R (R Z6364 u28 28) u92 92),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3715,(R (R Z7297 u28 28) u92 92),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3782,Z7372,(R u65 Z28 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4950,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1899,(R Z5646 u127 127),Z1899,Z1899⟩,⟨(R u84 Z2708 84),Z6442,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4112 u56 56) u120 120),Z7676,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5266,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,Z5770,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6732,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z547,(R (R Z4639 u56 56) u120 120),Z547,Z547⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5415 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5871 u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3373,Z6934,Z3373,Z3373⟩⟩,⟨⟨Z779,(R Z4828 u76 76),Z779,Z779⟩,⟨Z1746,(R (R Z5506 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2507,Z6188,Z2507,Z2507⟩,⟨Z3569,(R (R Z7136 u28 28) u92 92),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R (R Z7450 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z1060,(R (R Z4999 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1931,Z5676,Z1931,Z1931⟩,⟨Z2769,Z6512,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z341 7),Z4308,(R (R Z7745 u28 28) u92 92),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2100 57),Z5800,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3059 121),(R (R Z6783 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z632,(R (R (R Z4725 u56 56) u120 120) u127 127),Z632,Z632⟩,⟨Z1574,Z5432,Z1574,Z1574⟩,⟨Z2347,Z6010,Z2347,Z2347⟩,⟨Z3427,(R (R Z6996 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z847 65),(R Z4853 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1793 99),(R Z5531 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2556,(R (R Z6254 u28 28) u92 92),Z2556,Z2556⟩,⟨Z3620,(R (R Z7192 u28 28) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,(R (R Z7530 u28 28) u92 92),(R Z162 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5032,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1969,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1969,Z1969⟩,⟨Z2863,(R (R Z6560 u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4459 u56 56) u120 120),Z7809,(R u65 Z431 65)⟩,⟨Z1282,(R (R Z5349 u56 56) u120 120),Z1282,Z1282⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5822 u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6857,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u64 Z1616 64),Z5456,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2407,(R (R Z6062 u28 28) u92 92),Z2407,Z2407⟩,⟨Z3469,Z7047,Z3469,Z3469⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4875 u76 76) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1834,(R Z5565 u127 127),Z1834,Z1834⟩,⟨Z2608,Z6316,Z2608,Z2608⟩,⟨Z3679,(R (R Z7255 u28 28) u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z259,Z4055,(R (R Z7596 u28 28) u92 92),Z259⟩,⟨Z1129,Z5215,Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z5742 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4564,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1378,Z5378,Z1378,Z1378⟩,⟨(R u108 Z2222 108),(R (R Z5847 u56 56) u120 120),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3322,Z6893,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5480 u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6126,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3522,Z7084,Z3522,Z3522⟩⟩,⟨⟨(R u84 Z948 84),(R (R (R Z4898 u56 56) u76 76) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 Z1858 108),(R Z5607 u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u99 Z2659 99),Z6384,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3721,Z7314,Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35670 ok35670)
