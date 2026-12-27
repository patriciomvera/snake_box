import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s40887 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227941) (lf 828755799856988180) (lf 90117)) (node (lf 1008911880453079184) (lf 1053952273296474184) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738356162593) (lf 837768493582991412) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066907) (lf 8855464088253328293964) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 221195) (lf 3391835) (lf 7010510430214329516058) (lf 221195)) (node (lf 10994520702000933650442) (lf 810742501396086812) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 43435608825923) (lf 7527109351664846848054) (lf 43435608825923) (lf 43435608825923)) (node (lf 125909249589412) (lf 1117021358502264934) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14026940553) (lf 3539327) (lf 882806693175001126) (lf 14026940553)) (node (lf 1466419) (lf 8043735265026314502172) (lf 1466419) (lf 1466419)) (node (lf 8634058124478159274122) (lf 8412580091001303466042) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485231) (lf 720650714149552136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6862900449933387776138) (lf 1053941277911760948) (lf 7453367415764194721854) (lf 6862900449933387776138)) (node (lf 1116998273120780468) (lf 1116998272247857216) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123709085524113) (lf 8412724209487914467392) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563640414) (lf 7010456379322219577356) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335431) (lf 3326257) (lf 8191237155624174780436) (lf 1335431)) (node (lf 1351717) (lf 1026937272601968724) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 7822320306140008218676) (lf 4765294659) (lf 4765294659)) (node (lf 15101321435) (lf 9150593983432754987092) (lf 15101321435) (lf 15101321435))) (node (node (lf 112711552966797) (lf 3506533) (lf 909811794104107034) (lf 112711552966797)) (node (lf 95119232770189) (lf 7822230220953321111580) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 9150449851752004452406) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 104465953628222) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 98967589650443) (lf 891813892698193962) (lf 14161240211)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 112713499443340) (lf 9150503897146556252218) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175186128) (lf 8191120055436793167880) (lf 16175186128) (lf 16175186128))) (node (node (lf 10805813403) (lf 1008906378532012043) (lf 891820485338775620) (lf 10805813403)) (node (lf 105015911276699) (lf 1053954474534322252) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794259) (lf 9150666030031676768320) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 747674510937079820) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630618117) (lf 3211583) (lf 8781370837496880168982) (lf 4630618117)) (node (lf 15369281669) (lf 1026943867054456843) (lf 15369281669) (lf 15369281669)) (node (lf 55530505150531) (lf 954862083894837300) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338129) (lf 1008926170144309338) (lf 6510338129) (lf 6510338129))) (node (node (lf 1187979) (lf 3342703) (lf 909828290536620064) (lf 1187979)) (node (lf 7449600047) (lf 9150404801462079504412) (lf 7449600047) (lf 7449600047)) (node (lf 57729796874249) (lf 8265096208204882935862) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545428901930) (lf 828743704423596040) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 954862087049461892) (lf 125355869429860) (lf 999900284157935664) (lf 954862087049461892)) (node (lf 34638307680295) (lf 954862088592457780) (lf 34638307680295) (lf 34638307680295)) (node (lf 16040730831) (lf 9150611983537613340730) (lf 16040730831) (lf 16040730831)) (node (lf 2023603) (lf 7305793433487435923464) (lf 2023603) (lf 2023603))) (node (node (lf 6375858207) (lf 1026922978950807610) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 1117015864433901664) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967005383) (lf 981894676775387208) (lf 14967005383) (lf 14967005383)) (node (lf 3178765) (lf 8781541968785162420236) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3260743) (lf 7453340372176197894166) (lf 188423)) (node (lf 12416589991) (lf 1144039658134208523) (lf 12416589991) (lf 12416589991)) (node (lf 117111747322053) (lf 1026919677932896308) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772459235) (lf 1080987063388258400) (lf 15772459235) (lf 15772459235))) (node (node (lf 1140957193) (lf 3473785) (lf 7453232293481722200100) (lf 1140957193)) (node (lf 1369155863667154960) (lf 864776897207730204) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 99739700883462732043010058) (lf 8634103147273783115830) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897071) (lf 6125012661583527231496) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214764553) (lf 864790093830291508) (lf 909834889216999492) (lf 2214764553)) (node (lf 135802505322663) (lf 1080963977670688822) (lf 135802505322663) (lf 135802505322663)) (node (lf 101553901283135817486237712) (lf 9371846814931498893376) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114800375) (lf 6051198665889813790732) (lf 17114800375) (lf 17114800375))) (node (node (lf 6509830173) (lf 105562445234240) (lf 6509830173) (lf 6509830173)) (node (lf 140200686117039) (lf 6863008549512073887796) (lf 140200686117039) (lf 140200686117039)) (node (lf 8120868937) (lf 1053952271081848904) (lf 8120868937) (lf 8120868937)) (node (lf 3162395) (lf 8781343814799604269076) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 155659) (lf 3260711) (lf 7453277320681902964756) (lf 155659)) (node (lf 2885984291) (lf 1117002667811340360) (lf 2885984291) (lf 2885984291)) (node (lf 175926222913568) (lf 7379562419573154644020) (lf 175926222913568) (lf 175926222913568)) (node (lf 122060489179290) (lf 1144026463994691660) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 1269899) (lf 3162463) (lf 7453277323980437848090) (lf 1269899)) (node (lf 129205167038635) (lf 954857689472204828) (lf 129205167038635) (lf 129205167038635)) (node (lf 12027628456416746422278) (lf 8412553067204515938358) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273482279) (lf 1144050653250650214) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 7674638256168252833928) (lf 837755296490422283) (lf 999900283486847014) (lf 7674638256168252833928)) (node (lf 3557187603) (lf 8855392004271011168284) (lf 3557187603) (lf 3557187603)) (node (lf 42336231399437) (lf 9150449853951027707962) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762365821102) (lf 6272640657369000624136) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618172539877081226) (lf 1116991672695062580) (lf 7453376422963449479230) (lf 8043618172539877081226)) (node (lf 32439015923739) (lf 981894681473007688) (lf 32439015923739) (lf 32439015923739)) (node (lf 8265082710607389065360) (lf 9150593972437638709312) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 14093884494345342271550) (lf 6272613637970259607564) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597579) (lf 3473717) (lf 909808495569223700) (lf 1597579)) (node (lf 1315106069256880132) (lf 1053958870366240852) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5570650179) (lf 900818888366293044) (lf 5570650179) (lf 5570650179)) (node (lf 17114603743) (lf 8855464092651374805076) (lf 17114603743) (lf 17114603743))) (node (node (lf 7527046286980976582794) (lf 3457383) (lf 7453223284083444187168) (lf 7527046286980976582794)) (node (lf 11611185293) (lf 810733701679185948) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453641) (lf 8412616117599299239990) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 111058526994506) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 29139004465171) (lf 102266124582923) (lf 101166479114282) (lf 29139004465171)) (node (lf 11363716796102272647188) (lf 9150611967044938924060) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 16174940336) (lf 7453277314084833198088) (lf 16174940336) (lf 16174940336))) (node (node (lf 10805813389) (lf 1080963975456096310) (lf 999907975907491910) (lf 10805813389)) (node (lf 1581243) (lf 1008922876307046484) (lf 1581243) (lf 1581243)) (node (lf 14698569875) (lf 8633995070778330677320) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 7453250294686092181516) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 828753600967917590) (lf 9463472261)) (node (lf 1368103) (lf 1080987064931844192) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 9371900851529957670964) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457250336) (lf 9150612001129799385178) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695889) (lf 3457393) (lf 7305766425083811184672) (lf 1695889)) (node (lf 16040468655) (lf 7822257242551085383708) (lf 16040468655) (lf 16040468655)) (node (lf 114912455614601) (lf 8855392018564662329398) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411765419) (lf 5682272789415183171592) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10256632915856606773254) (lf 131952939196528) (lf 7453376415266868084784) (lf 10256632915856606773254)) (node (lf 11437512784544503578662) (lf 1053941280394788916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14966972615) (lf 1144016568390041658) (lf 14966972615) (lf 14966972615)) (node (lf 135255098540210) (lf 7453376393276635529224) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14966595743) (lf 1080966174479351866) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956087) (lf 1080989266438127716) (lf 69823350956087) (lf 69823350956087)) (node (lf 14966907031) (lf 9371927884122838220872) (lf 14966907031) (lf 14966907031)) (node (lf 3293453) (lf 5903633724897170210836) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3342667) (lf 7674755344256643710998) (lf 1237127)) (node (lf 11879620745) (lf 131950724382822) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 9371972909123995729972) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 9150666047623862812768) (lf 15772442787) (lf 15772442787))) (node (node (lf 2214731785) (lf 3375485) (lf 101166076461092) (lf 2214731785)) (node (lf 16174686383) (lf 9371810766343270563868) (lf 16174686383) (lf 16174686383)) (node (lf 113813212455107) (lf 1053942375477198902) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 7305604282303086018568) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269787) (lf 900818890849321012) (lf 909835988728627270) (lf 1269787)) (node (lf 9076653869361651925142) (lf 900822191598796858) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709085573325) (lf 8043735284817523802176) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783927) (lf 828743704692031500) (lf 17114783927) (lf 17114783927))) (node (node (lf 6510092321) (lf 1116998268757737483) (lf 6510092321) (lf 6510092321)) (node (lf 140200551866551) (lf 8043600170231632674868) (lf 140200551866551) (lf 140200551866551)) (node (lf 794697) (lf 8855491107652069310536) (lf 794697) (lf 794697)) (node (lf 3293467) (lf 828750302298767380) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548899) (lf 3195179) (lf 909828289731313684) (lf 548899)) (node (lf 12013838499) (lf 1144024265844047944) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 8265006135112823734324) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825498701915) (lf 8412697198885266473044) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 42333143932933) (lf 3318163) (lf 936849887898239002) (lf 42333143932933)) (node (lf 129205167022243) (lf 1080958479038808092) (lf 129205167022243) (lf 129205167022243)) (node (lf 12027736546106338197510) (lf 9371783759039157452854) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427989127239) (lf 909801899371872264) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10134659219) (lf 954848892238331932) (lf 7453340380972290916390) (lf 10134659219)) (node (lf 12148170915) (lf 981870487519576092) (lf 12148170915) (lf 12148170915)) (node (lf 1495239061920055308) (lf 8265042167208377647162) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856913489) (lf 7305658325498614562824) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15944730714125) (lf 837769590141796359) (lf 7674755366246876266558) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 1053952275511066696) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8855446076609772716176) (lf 8855464081656258527296) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773386943) (lf 7305631306099873546252) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 6051252714582900473878) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 1117009264881107028) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 9371846808334429126708) (lf 15235326147) (lf 15235326147)) (node (lf 14967070927) (lf 1080980466318491732) (lf 14967070927) (lf 14967070927))) (node (node (lf 647185) (lf 3359083) (lf 7231889376796291186720) (lf 647185)) (node (lf 3288719399) (lf 6863008536317934354460) (lf 3288719399) (lf 3288719399)) (node (lf 5436416069) (lf 9150485880549023481910) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 6124949611188743929864) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801187861) (lf 109962706608200) (lf 7674755355251759988778) (lf 46732801187861)) (node (lf 12148170901) (lf 1144000075715624988) (lf 12148170901) (lf 12148170901)) (node (lf 6375989323) (lf 8412724206189379584058) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 936849886690279432) (lf 974931) (lf 974931))) (node (node (lf 2214846491) (lf 900822189115768890) (lf 2214846491) (lf 2214846491)) (node (lf 1581237) (lf 1080980470345105492) (lf 1581237) (lf 1581237)) (node (lf 5704818709) (lf 8412670170690432434248) (lf 5704818709) (lf 5704818709)) (node (lf 3482023) (lf 882806691430170636) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 7010528442413815775254) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 125353386098788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 9150566944242804670516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709957996704) (lf 9150639022727563657306) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1302663) (lf 3424627) (lf 7453367399271520305184) (lf 1302663)) (node (lf 12819226791) (lf 8855274910680699322396) (lf 12819226791) (lf 12819226791)) (node (lf 936859236700815496) (lf 9150566945342316298294) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857655943338) (lf 6272568599774962565128) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 12282224791) (lf 136350985707640) (lf 8781560002974881234992) (lf 12282224791)) (node (lf 101717107957911) (lf 864791195556511798) (lf 101717107957911) (lf 101717107957911)) (node (lf 44535523156041) (lf 9372062984415078187066) (lf 44535523156041) (lf 44535523156041)) (node (lf 958517) (lf 8781541966586139164680) (lf 958517) (lf 958517))) (node (node (lf 12819095703) (lf 1116994971498381370) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 136350985551974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122059885166742) (lf 8855446071655795523656) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244303) (lf 5903651739295679725588) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1140924421) (lf 3211601) (lf 6493974574551758274586) (lf 1140924421)) (node (lf 101166882275492) (lf 139647037456486) (lf 101166882275492) (lf 101166882275492)) (node (lf 125908377182341) (lf 1144013269855158324) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731139018789) (lf 1117018059967348836) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436088337) (lf 3473789) (lf 7674755351953225105444) (lf 5436088337)) (node (lf 106114751766673) (lf 900805694226759708) (lf 106114751766673) (lf 106114751766673)) (node (lf 129206375243971) (lf 9150639002936354357302) (lf 129206375243971) (lf 129206375243971)) (node (lf 110621361578709332299202606) (lf 6272613635771236352008) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590957989897477251082) (lf 1008905279020367879) (lf 1071965575314260038) (lf 85232590957989897477251082)) (node (lf 106115288719541) (lf 1116994973712973882) (lf 106115288719541) (lf 106115288719541)) (node (lf 132506252353743) (lf 8634031095177303195712) (lf 132506252353743) (lf 132506252353743)) (node (lf 1693419988264583272) (lf 7453151215494289850380) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 123708011454623) (lf 1008916274136809479) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551833759) (lf 8633895980591412068404) (lf 140200551833759) (lf 140200551833759)) (node (lf 1794139) (lf 9372062992111659581512) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 7453205263087864905748) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 7305766418486741418004) (lf 1204357)) (node (lf 15235080355) (lf 1008922871206674439) (lf 15235080355) (lf 15235080355)) (node (lf 12953460897) (lf 8855301945472603127860) (lf 12953460897) (lf 12953460897)) (node (lf 12913153249393756454942) (lf 9371927890719907987540) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 9887797112474236461066) (lf 3375461) (lf 7453367395972985421850) (lf 9887797112474236461066)) (node (lf 8633913990596238000266) (lf 6862999529118679597084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 927851487757353094) (lf 8265006136212335362102) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 108203214782563847118798918) (lf 909815093511405600) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403111059) (lf 1080949681804935196) (lf 8191264187117543702566) (lf 10403111059)) (node (lf 12282388627) (lf 8412724189696705167388) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 8855337977568157040698) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792662138960) (lf 828755799051681800) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1279038238836817932) (lf 900819985864507403) (lf 936853183077679166) (lf 1279038238836817932)) (node (lf 12550824107) (lf 954875282731991116) (lf 12550824107) (lf 12550824107)) (node (lf 1745107) (lf 1116998268758048832) (lf 1745107) (lf 1745107)) (node (lf 140203706269886) (lf 828753600296828940) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 828750302432985110) (lf 2483101701)) (node (lf 11611185285) (lf 1026940571136852058) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 9371864822732938641460) (lf 14161633475) (lf 14161633475)) (node (lf 17114587343) (lf 9150639019429028773972) (lf 17114587343) (lf 17114587343))) (node (node (lf 385055) (lf 3162479) (lf 7453277327278972731424) (lf 385055)) (node (lf 4228243499) (lf 7822239228152575868956) (lf 4228243499) (lf 4228243499)) (node (lf 4899512329) (lf 918834386387435574) (lf 4899512329) (lf 4899512329)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283269) (lf 116559776374868) (lf 882806693846089776) (lf 117110136283269)) (node (lf 101716973625493) (lf 9150666010240467468316) (lf 101716973625493) (lf 101716973625493)) (node (lf 7449862223) (lf 9150593969139103825978) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 7305766411889671651336) (lf 679987) (lf 679987))) (node (node (lf 4228112411) (lf 954865381221548043) (lf 4228112411) (lf 4228112411)) (node (lf 1482909) (lf 1117012565899018330) (lf 1482909) (lf 1482909)) (node (lf 14295908500) (lf 9150539933640156676168) (lf 14295908500) (lf 14295908500)) (node (lf 3211529) (lf 7453340366678639755276) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 7453277321781414592534) (lf 13221666949)) (node (lf 819750800901554310) (lf 1080989264223535204) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125907571876035) (lf 8634085131775761973300) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 8634103170363527299168) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695903) (lf 3375481) (lf 8191264183819008819232) (lf 1695903)) (node (lf 62126769446959) (lf 7822284264148849655836) (lf 62126769446959) (lf 62126769446959)) (node (lf 1663051) (lf 8855446061760190873654) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 7305586267904576503816) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 188437) (lf 819754097556504628) (lf 936853188446388286) (lf 188437)) (node (lf 135802102669463) (lf 1008906383632629814) (lf 135802102669463) (lf 135802102669463)) (node (lf 62127843418185) (lf 8412616123096857378880) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147447) (lf 936823496263729160) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 900825487919087680) (lf 1318945) (lf 1318945)) (node (lf 140200686117051) (lf 1144042959756312682) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108007568218308758) (lf 8634103157169387765832) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227927) (lf 7010456383720266088468) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13490069641) (lf 3424597) (lf 7305631313796454940698) (lf 13490069641)) (node (lf 101166882259080) (lf 1117024658043895920) (lf 101166882259080) (lf 101166882259080)) (node (lf 8412670170696942895236) (lf 9150666023434607001652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604255219358924836) (lf 9150666049822886068324) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 11879456909) (lf 3383707) (lf 7453250308979743342630) (lf 11879456909)) (node (lf 16174817457) (lf 7822338307344378200092) (lf 16174817457) (lf 16174817457)) (node (lf 8043708269824413548682) (lf 7379562422871689527354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192090799) (lf 7231844327605877866504) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120409073885339) (lf 1026919680415924276) (lf 1071967774337515594) (lf 120409073885339)) (node (lf 16711622839) (lf 1026926279700283456) (lf 16711622839) (lf 16711622839)) (node (lf 132506252353741) (lf 8412697187890150195264) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039992) (lf 8781316788803793485836) (lf 2039992) (lf 2039992))) (node (node (lf 864779649745649808) (lf 1026930675532202056) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9371810785588751483038) (lf 7379535397975390371892) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 7453250299084138692628) (lf 155653)) (node (lf 1008911880453062800) (lf 1080973870792310856) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 175926223028272) (lf 8855274923874838855732) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245001371) (lf 9150611993433217990732) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 352267) (lf 3440987) (lf 7453232287984164061210) (lf 352267)) (node (lf 10994736874783047434250) (lf 864785696924631068) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 56629748359235) (lf 7822257256844736544822) (lf 56629748359235) (lf 56629748359235)) (node (lf 125909249589412) (lf 1144042956669141094) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 11879587985) (lf 136348770959367) (lf 891813892429758502) (lf 11879587985)) (node (lf 3691421747) (lf 8265096193911231774748) (lf 3691421747) (lf 3691421747)) (node (lf 1679437) (lf 864793389882146874) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374734) (lf 8781370829800298774536) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 8043492070650799079562) (lf 1053941278180196404) (lf 7674728344649111994430) (lf 8043492070650799079562)) (node (lf 1531963) (lf 1144019870012129344) (lf 1531963) (lf 1531963)) (node (lf 132505178546321) (lf 1008911876493148224) (lf 132505178546321) (lf 132505178546321)) (node (lf 1720444884563640382) (lf 7231817308207136849932) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597575) (lf 3375413) (lf 7453376399873705295892) (lf 1597575)) (node (lf 55528894275619) (lf 116557293076564) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 8043681235024925491252) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 9371954912317672259668) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 6346382602072256233604) (lf 3539301) (lf 1071941381092343834) (lf 6346382602072256233604)) (node (lf 11611234445) (lf 8043591149838238384156) (lf 11611234445) (lf 11611234445)) (node (lf 40136939708425) (lf 9371810780636921724982) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 111063023394890) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7748434236364146507923) (lf 98967590363188) (lf 909828291207708714) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 9371954881531346681884) (lf 29140480991253) (lf 29140480991253)) (node (lf 114362968211596) (lf 8265096210403906191418) (lf 114362968211596) (lf 114362968211596)) (node (lf 16175186096) (lf 8781415865796572561416) (lf 16175186096) (lf 16175186096))) (node (node (lf 10537361557) (lf 1026920777309929483) (lf 1071964470836527172) (lf 10537361557)) (node (lf 105015911211163) (lf 1080976072298594380) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728707) (lf 9372062987713613070400) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 8781397853597086302220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 3244351) (lf 6493992586751244533782) (lf 2483200005)) (node (lf 125905692565637) (lf 1026943869671735392) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042021443) (lf 8634031088580233429044) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338081) (lf 9150593986731289870426) (lf 6510338081) (lf 6510338081))) (node (node (lf 1187975) (lf 3375473) (lf 999900283084193824) (lf 1187975)) (node (lf 11879702699) (lf 9371765730346996776988) (lf 11879702699) (lf 11879702699)) (node (lf 7047028745) (lf 8412670160794827784246) (lf 7047028745) (lf 7047028745)) (node (lf 1630361895557480490) (lf 7010429355525432049672) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7822230220957683957892) (lf 11543863398) (lf 101166881767472) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 1008905284121002036) (lf 34638307581975) (lf 34638307581975)) (node (lf 13893198023) (lf 9371972912422530613306) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 7453367386077380771848) (lf 1859795) (lf 1859795))) (node (node (lf 10805829787) (lf 102261426962443) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244511) (lf 1144037462198173792) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967005335) (lf 8634058121173113978952) (lf 14967005335) (lf 14967005335)) (node (lf 3195149) (lf 7674755338759085572108) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3293511) (lf 7453367393773962166294) (lf 319495)) (node (lf 11879637129) (lf 1144039659006836836) (lf 11879637129) (lf 11879637129)) (node (lf 125907840344261) (lf 8634103146174271488052) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 1117015860944093280) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731789) (lf 3539321) (lf 7453250307880231714852) (lf 2214731789)) (node (lf 11879702701) (lf 8633941003393546321948) (lf 11879702701) (lf 11879702701)) (node (lf 99740291179273090748661770) (lf 8855464076158700388406) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574767) (lf 828747002958528520) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 270357) (lf 900818886352863239) (lf 936856486981271620) (lf 270357)) (node (lf 135802505322647) (lf 1116992774689718326) (lf 135802505322647) (lf 135802505322647)) (node (lf 101553901350691461298454544) (lf 7822338327135587500096) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2040055) (lf 6124985642184786214924) (lf 2040055) (lf 2040055))) (node (node (lf 35736342732817) (lf 1053947875249963072) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200686117023) (lf 7084369478396991160372) (lf 140200686117023) (lf 140200686117023)) (node (lf 696393) (lf 1080973869248725064) (lf 696393) (lf 696393)) (node (lf 3195163) (lf 6125039689778361270292) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3309863) (lf 855785094202769428) (lf 286731)) (node (lf 2886000675) (lf 1117002666804314123) (lf 2886000675) (lf 2886000675)) (node (lf 12953575601) (lf 7527136372163099492404) (lf 12953575601) (lf 12953575601)) (node (lf 120410617757850) (lf 9150639015030982262860) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 1400971) (lf 3211615) (lf 855785094605422618) (lf 1400971)) (node (lf 102816082649251) (lf 1008900885000749084) (lf 102816082649251) (lf 102816082649251)) (node (lf 98531217785703672605851654) (lf 837769593094619190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391796839) (lf 9150666053121420951658) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1204243) (lf 837755301926486044) (lf 101166210678822) (lf 1204243)) (node (lf 3959873587) (lf 9150539909450900865052) (lf 3959873587) (lf 3959873587)) (node (lf 44535388872717) (lf 9371810782835944980538) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788145326) (lf 828753600028393480) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1286173) (lf 1116991671687872523) (lf 7674737351848366751806) (lf 1286173)) (node (lf 1414164371814629418) (lf 1008916279237279816) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8855378520966094717072) (lf 9371954901322555981888) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204310388959) (lf 828750301761896460) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335443) (lf 3506485) (lf 8781559987581718446100) (lf 1335443)) (node (lf 10773348927598900822020) (lf 1080980467862077524) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13356277955) (lf 8633977045384704884788) (lf 13356277955) (lf 13356277955)) (node (lf 15101321375) (lf 9150611997831264501844) (lf 15101321375) (lf 15101321375))) (node (node (lf 7527046286980775231620) (lf 3228009) (lf 828753601639006240) (lf 7527046286980775231620)) (node (lf 792728653582860428) (lf 8855247889082935050268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7047028807) (lf 900819987877920822) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 5460866824533992112136) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3557007381) (lf 102266125246522) (lf 7453340383171314171946) (lf 3557007381)) (node (lf 1387172460461588500) (lf 9371972895929856196636) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6376005711) (lf 9371900854828492554298) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 855785093397463048) (lf 958547) (lf 958547))) (node (node (lf 10537312397) (lf 1116992772206690358) (lf 8781650089261079969866) (lf 10537312397)) (node (lf 1532085) (lf 1026937274816561236) (lf 1532085) (lf 1532085)) (node (lf 1744981) (lf 9150503904843137646664) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 765688909446594572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 7010510428015306260502) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 1117015861950873696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 8265123228703135580212) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025113761) (lf 1080983764853375066) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302667) (lf 3482023) (lf 7453340377673756033056) (lf 1302667)) (node (lf 11745452199) (lf 8264979100320919928860) (lf 11745452199) (lf 11745452199)) (node (lf 114912455598217) (lf 9150539923744552026166) (lf 114912455598217) (lf 114912455598217)) (node (lf 129207851638955) (lf 5903633718300100444168) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 100615985488019) (lf 136350985551879) (lf 7674755358550294872112) (lf 100615985488019)) (node (lf 11437512784544503578646) (lf 1080962878159061044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16040714439) (lf 9150639005135377612858) (lf 16040714439) (lf 16040714439)) (node (lf 991349) (lf 7674737322161552801800) (lf 991349) (lf 991349))) (node (node (lf 10671579287) (lf 1116994970222804999) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956079) (lf 1117018063457157220) (lf 69823350956079) (lf 69823350956079)) (node (lf 16577716375) (lf 8412724213885960978504) (lf 16577716375) (lf 16577716375)) (node (lf 3326221) (lf 828744804740546580) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1368199) (lf 3457357) (lf 8191264178321450680342) (lf 1368199)) (node (lf 12416491657) (lf 136348502524006) (lf 12416491657) (lf 12416491657)) (node (lf 125907571875973) (lf 1053941275965571124) (lf 125907571875973) (lf 125907571875973)) (node (lf 1053967672365564066) (lf 9372063005305799114848) (lf 1053967672365564066) (lf 1053967672365564066))) (node (node (lf 3288473609) (lf 3391869) (lf 7453340379872779288612) (lf 3288473609)) (node (lf 132504104607919) (lf 7822320292945868685340) (lf 132504104607919) (lf 132504104607919)) (node (lf 120410416455883) (lf 1080963973644075062) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291503) (lf 7453178234893030866952) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 50031738724379) (lf 918833289358835764) (lf 936857586492899398) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 1008908582655885370) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132505178595533) (lf 8265096213702441074752) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023607) (lf 7010429357724455305228) (lf 2023607) (lf 2023607))) (node (node (lf 53330676293649) (lf 1116998270033264704) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551866543) (lf 8264961099116549947444) (lf 140200551866543) (lf 140200551866543)) (node (lf 991329) (lf 9150639012831959007304) (lf 991329) (lf 991329)) (node (lf 3326235) (lf 7010483405318030360596) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 936849887495585812) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 112159515000908) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 8412580087702768582708) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825498701855) (lf 981901273845153876) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 9887580933094851559428) (lf 3342687) (lf 101165405372442) (lf 9887580933094851559428)) (node (lf 6862972516324592599178) (lf 1116987276057837596) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512067) (lf 7379562420672666271798) (lf 13490512067) (lf 13490512067)) (node (lf 65427989127207) (lf 666609718516678668) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10403094675) (lf 1026906486276390940) (lf 7453367402570055188518) (lf 10403094675)) (node (lf 12148170899) (lf 8634058096983858167836) (lf 12148170899) (lf 12148170899)) (node (lf 114912724082885) (lf 8412616119798322495546) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856913457) (lf 7453232278088559411208) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143888187405) (lf 837769590141796363) (lf 8191264200311683235902) (lf 18143888187405)) (node (lf 12819325107) (lf 1080973873275338824) (lf 12819325107) (lf 12819325107)) (node (lf 1728595) (lf 9150611986836148224064) (lf 1728595) (lf 1728595)) (node (lf 140204243271902) (lf 7453205258689818394636) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1089541) (lf 3424567) (lf 6125039690877872898070) (lf 1089541)) (node (lf 125905692565667) (lf 1117009265149542484) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 8265060178308352278580) (lf 13624729795) (lf 13624729795)) (node (lf 17114587355) (lf 1117009263874326612) (lf 17114587355) (lf 17114587355))) (node (node (lf 385035) (lf 3391851) (lf 7453250305681208459296) (lf 385035)) (node (lf 4228259887) (lf 7084369465202851627036) (lf 4228259887) (lf 4228259887)) (node (lf 57729796874309) (lf 9371846809433940754486) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 828739306377019400) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117108525670547) (lf 109962706092043) (lf 8191264189316566958122) (lf 117108525670547)) (node (lf 99517816152213) (lf 8855491083462813499420) (lf 99517816152213) (lf 99517816152213)) (node (lf 7449731147) (lf 1008908577958264890) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 999900281473581064) (lf 974899) (lf 974899))) (node (node (lf 4228128799) (lf 900822184887795723) (lf 4228128799) (lf 4228128799)) (node (lf 1581229) (lf 1117009267364134996) (lf 1581229) (lf 1581229)) (node (lf 12544308434414017740820) (lf 954873079011115080) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3547567) (lf 909828289194442764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3522881) (lf 7231889371298733047830) (lf 11074117765)) (node (lf 11745419427) (lf 125353654534244) (lf 11745419427) (lf 11745419427)) (node (lf 97926681115943860034904068) (lf 9371927873127721943092) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709957996704) (lf 9372026973210245202010) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1433735) (lf 3473779) (lf 7453376406470775062560) (lf 1433735)) (node (lf 16040452263) (lf 9150422815860589019164) (lf 16040452263) (lf 16040452263)) (node (lf 110514207752328) (lf 8412724203990356328502) (lf 110514207752328) (lf 110514207752328)) (node (lf 129207784521898) (lf 6493929528659879837704) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 819742003734659206) (lf 139649520484363) (lf 882809992917844030) (lf 819742003734659206)) (node (lf 105015777091751) (lf 900819992575541302) (lf 105015777091751) (lf 105015777091751)) (node (lf 62127843434573) (lf 7822320312737077985344) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 7674755336560062316552) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 1144016568389681163) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608856825886) (lf 139649520484454) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 135254830104726) (lf 9150593976835685220424) (lf 135254830104726) (lf 135254830104726)) (node (lf 3260687) (lf 6125012668180596998164) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 828750302701420570) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 139647305891942) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412670172896167502018) (lf 8855491096656953032756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604255219359170628) (lf 1144039658134224996) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 5436219409) (lf 3506557) (lf 909817291662245924) (lf 5436219409)) (node (lf 132504104607917) (lf 8855337961075482624028) (lf 132504104607917) (lf 132504104607917)) (node (lf 129207314784459) (lf 9150666024534118629430) (lf 129207314784459) (lf 129207314784459)) (node (lf 110621361574202983892762670) (lf 6493974564656153624584) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85232590957989897410068490) (lf 1008905281637974068) (lf 936859785516154954) (lf 85232590957989897410068490)) (node (lf 12416639157) (lf 1144016571477246010) (lf 12416639157) (lf 12416639157)) (node (lf 123709085556937) (lf 8855392024062220468288) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040054) (lf 7674512144379207122956) (lf 2040054) (lf 2040054))) (node (node (lf 123705863938193) (lf 1008916276754251848) (lf 123705863938193) (lf 123705863938193)) (node (lf 7084410014100092207262) (lf 9150404814656219037748) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 52232909840411) (lf 954875278034370636) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 8781370836397368541204) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 7453340371076686266388) (lf 1335429)) (node (lf 12013887651) (lf 1008922873824018516) (lf 12013887651) (lf 12013887651)) (node (lf 106115288670369) (lf 9150449850652492824628) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424664121374) (lf 8412724220483030745172) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 9887797112474035109892) (lf 3391845) (lf 7453376403172240179226) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 7084360458003596869660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 8412580088802280210486) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 87968782811168) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013723795) (lf 1116978478555529244) (lf 909818391173873702) (lf 12013723795)) (node (lf 12550824099) (lf 1008892085283848220) (lf 12550824099) (lf 12550824099)) (node (lf 114362968260804) (lf 9150485882748046737466) (lf 114362968260804) (lf 114362968260804)) (node (lf 1657386792662138928) (lf 7010528434717234380808) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1279039888305586188) (lf 954863182198259723) (lf 8781587032269226901566) (lf 1279039888305586188)) (node (lf 12550824091) (lf 1008918478260535372) (lf 12550824091) (lf 12550824091)) (node (lf 14698586323) (lf 1144019866924924992) (lf 14698586323) (lf 14698586323)) (node (lf 1148553160883421374) (lf 7010510422517748121612) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 7010483406417541988374) (lf 4630585349)) (node (lf 15369347237) (lf 119856096395354) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 8043735278220454035508) (lf 15235375299) (lf 15235375299)) (node (lf 17114587295) (lf 9150666041026793046100) (lf 17114587295) (lf 17114587295))) (node (node (lf 647199) (lf 3244399) (lf 855785095008075808) (lf 647199)) (node (lf 7449468971) (lf 8412535038512355262492) (lf 7449468971) (lf 7449468971)) (node (lf 57729259970569) (lf 9150503894947532996662) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 5682263782215928414216) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 810733704834072708) (lf 116559776407636) (lf 891813893100847152) (lf 810733704834072708)) (node (lf 12148056213) (lf 9372026939125384740892) (lf 12148056213) (lf 12148056213)) (node (lf 14027448523) (lf 9371954898024021098554) (lf 14027448523) (lf 14027448523)) (node (lf 13651122103079349665842) (lf 7453340364479616499720) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6375596059) (lf 954865384912748602) (lf 6375596059) (lf 6375596059)) (node (lf 1417373) (lf 1026943871886327904) (lf 1417373) (lf 1417373)) (node (lf 117112082825364) (lf 9371900862525073948744) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227913) (lf 7453367388276404027404) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 855785094336987158) (lf 13221798021)) (node (lf 11879637157) (lf 1117018060974129252) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289283) (lf 8855446060660679245876) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 8855464099248444571744) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695919) (lf 3408249) (lf 909815092638990368) (lf 1695919)) (node (lf 1369129474381430800) (lf 8043645193033766928412) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 50033081294923) (lf 9150593966940080570422) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574827) (lf 7453160220494521352200) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2214780937) (lf 837768490630152203) (lf 999903583229689918) (lf 2214780937)) (node (lf 105015642841239) (lf 1026920782142144566) (lf 105015642841239) (lf 105015642841239)) (node (lf 62128917192781) (lf 900825485436059712) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679))) (node (node (lf 35736342749213) (lf 981890281211904064) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691372719) (lf 1117024660526923888) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510256201) (lf 8855464086054305038408) (lf 6510256201) (lf 6510256201)) (node (lf 3277079) (lf 7231817312605183361044) (lf 3277079) (lf 3277079)))) (node (node (node (lf 900799099506311300) (lf 3490133) (lf 7453205266386399789082) (lf 900799099506311300)) (node (lf 1400875) (lf 1117024658312331376) (lf 1400875) (lf 1400875)) (node (lf 8412670172895966150788) (lf 9372062981116543303732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 125909316706469) (lf 9372026978707803340900) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14026940557) (lf 3408255) (lf 828759099599880230) (lf 14026940557)) (node (lf 16174686353) (lf 8855355975473992138780) (lf 16174686353) (lf 16174686353)) (node (lf 8634004080183119200394) (lf 7822284280641524072506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735759) (lf 7305631303900850290696) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120407194820755) (lf 98962892029959) (lf 114361558171728) (lf 120407194820755)) (node (lf 12953526453) (lf 105564659826752) (lf 12953526453) (lf 12953526453)) (node (lf 123709085556881) (lf 981890278728876096) (lf 123709085556881) (lf 123709085556881)) (node (lf 3113076) (lf 7453160222693544607756) (lf 3113076) (lf 3113076))) (node (node (lf 1008894837821505680) (lf 109960223309896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9371810785588483047582) (lf 7822257255745224917044) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1558297154224209946) (lf 9150566957436944203852) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326241) (lf 7010510426915794632724) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3211559) (lf 828759098391920660) (lf 286725)) (node (lf 1335331) (lf 1080973871060746312) (lf 1335331) (lf 1335331)) (node (lf 175926223028256) (lf 9150422829054728552500) (lf 175926223028256) (lf 175926223028256)) (node (lf 122060489244874) (lf 1080976068271980620) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 614411) (lf 3473755) (lf 7453250302382673575962) (lf 614411)) (node (lf 10994736881380318601226) (lf 900814493943660572) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 56630151028807) (lf 8043618185729653817398) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369535652) (lf 1117024657037197414) (lf 15369535652) (lf 15369535652))) (node (node (lf 14027071633) (lf 94568470110236) (lf 909828290939273254) (lf 14027071633)) (node (lf 3959857203) (lf 8412670146501176623132) (lf 3959857203) (lf 3959857203)) (node (lf 44535388921925) (lf 8633941019886220738618) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788374702) (lf 828752500516749320) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 8043618172539944263818) (lf 1080962874132037643) (lf 882809987549134910) (lf 8043618172539944263818)) (node (lf 34638576115739) (lf 918844286689706056) (lf 34638576115739) (lf 34638576115739)) (node (lf 132506252353681) (lf 8634085138372831739968) (lf 132506252353681) (lf 132506252353681)) (node (lf 1720444884563509310) (lf 7305604284502109274124) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1204363) (lf 3391797) (lf 7674755343157132083220) (lf 1204363)) (node (lf 55528894275589) (lf 116555078336523) (lf 55528894275589) (lf 55528894275589)) (node (lf 5570601027) (lf 8265042163909842763828) (lf 5570601027) (lf 5570601027)) (node (lf 140202833862875) (lf 1026937270118940756) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 7526974222789667537028) (lf 3359079) (lf 6272631663363885400096) (lf 7526974222789667537028)) (node (lf 97318390243469) (lf 8264952078723155656732) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 7822320307239519846454) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642343) (lf 1071961172771455038) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1220629) (lf 100067101294603) (lf 936849888971980842) (lf 1220629)) (node (lf 1387172460461703204) (lf 1026906483793362972) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1695823) (lf 954865382429720634) (lf 1695823) (lf 1695823)) (node (lf 132507124760752) (lf 7010555456314998652936) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 88521223348365) (lf 100064887095350) (lf 8781560015069509140550) (lf 88521223348365)) (node (lf 102816351084699) (lf 1117004869317623884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728659) (lf 8043699260418551283784) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 828755799320117260) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3277119) (lf 7010501420816051503126) (lf 4630683653)) (node (lf 125906229436549) (lf 123152148201479) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 8855392017465150701620) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 1026940568653824090) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1302673) (lf 3408241) (lf 101165808025632) (lf 1302673)) (node (lf 11879702695) (lf 7084387479601361141788) (lf 11879702695) (lf 11879702695)) (node (lf 114912455614661) (lf 954863183406465078) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962059) (lf 7305577260705321746440) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 954862087519248516) (lf 128654404313194) (lf 7453340386469849055280) (lf 954862087519248516)) (node (lf 65425170161703) (lf 1026919682630516788) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966972619) (lf 1080966172667330618) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7674728314962298044424) (lf 1859763) (lf 1859763))) (node (node (lf 10805829783) (lf 102263910350906) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956091) (lf 125355869126756) (lf 69823350956091) (lf 69823350956091)) (node (lf 14161600663) (lf 8855419050058031251528) (lf 14161600663) (lf 14161600663)) (node (lf 3244301) (lf 909804097522712588) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3342663) (lf 7453376400973216923670) (lf 581639)) (node (lf 12416508041) (lf 128652189450342) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342661) (lf 8855464075059188760628) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789603) (lf 1144037459110969440) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473613) (lf 3187075) (lf 7453277329477995986980) (lf 3288473613)) (node (lf 132503030849709) (lf 8855301932278463594524) (lf 132503030849709) (lf 132503030849709)) (node (lf 99740291233317385855918090) (lf 9150611981338590085174) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324327) (lf 7010456377123196321800) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 172041) (lf 900818890580885556) (lf 999906881764573252) (lf 172041)) (node (lf 7010591510958326464662) (lf 1144014372453990454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 101553901350691461164236816) (lf 918839883945574464) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 53330676293661) (lf 1080969471201902603) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911309487) (lf 7379517383576880857140) (lf 105015911309487) (lf 105015911309487)) (node (lf 991317) (lf 1117002666804559944) (lf 991317) (lf 991317)) (node (lf 3244315) (lf 6272613642368306118676) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548875) (lf 3326247) (lf 882806691967041556) (lf 548875)) (node (lf 11208532131) (lf 1117002668079775816) (lf 11208532131) (lf 11208532131)) (node (lf 12953575585) (lf 7822284277342989189172) (lf 12953575585) (lf 12953575585)) (node (lf 999919527894007962) (lf 9150666036628746534988) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 1663115) (lf 3244383) (lf 891813891624452122) (lf 1663115)) (node (lf 129204361715875) (lf 1026915283510263836) (lf 129204361715875) (lf 129204361715875)) (node (lf 12027736542807803314182) (lf 8855274924974350483510) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029942616135) (lf 9372063010803357253738) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 864776899690758172) (lf 1071957877524906022) (lf 1812111379)) (node (lf 12282405043) (lf 9371900838335818137628) (lf 12282405043) (lf 12282405043)) (node (lf 1495239061920104516) (lf 7822320309438543102010) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1144045712696787118) (lf 7010510420318724866056) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 18143888236565) (lf 1116991672963498036) (lf 891817186803892286) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 1026930677746794568) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8855446076609906966672) (lf 1026926275002662976) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140204310388927) (lf 7010483400919983849484) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3522869) (lf 828747003898052630) (lf 1597587)) (node (lf 11611185315) (lf 1080980466318344203) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 8855337974269622157364) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 9371972926716181774420) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 253969) (lf 3309929) (lf 7453232291282698944544) (lf 253969)) (node (lf 1433647) (lf 9150395794262824747036) (lf 1433647) (lf 1433647)) (node (lf 4899528713) (lf 8633977046484216512566) (lf 4899528713) (lf 4899528713)) (node (lf 62129454227529) (lf 5682227753418909384712) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5704491029) (lf 105564659515403) (lf 7453367404769078444074) (lf 5704491029)) (node (lf 101716973740181) (lf 1080949679992913948) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449747535) (lf 981886980193992762) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 891813890416492552) (lf 958515) (lf 958515))) (node (node (lf 720662262378037388) (lf 1116992772475125814) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1532077) (lf 116559776104532) (lf 1532077) (lf 1532077)) (node (lf 5704933445) (lf 8043735289215570313288) (lf 5704933445) (lf 5704933445)) (node (lf 3416479) (lf 828759097855049740) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 7453232285785140805654) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 1117015862219309152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926090784102505085681668) (lf 8412697181293080428596) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101313232) (lf 1117012562409209946) (lf 15101313232) (lf 15101313232))) (node (node (lf 1433739) (lf 3359091) (lf 8191210140623480274976) (lf 1433739)) (node (lf 12819226795) (lf 837755299443458076) (lf 12819226795) (lf 12819226795)) (node (lf 114362699792580) (lf 9371900852629469298742) (lf 114362699792580) (lf 114362699792580)) (node (lf 130857656139978) (lf 6051207670890045292552) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10671546515) (lf 136350985674872) (lf 8191264192615101841456) (lf 10671546515)) (node (lf 11437512784544503480342) (lf 1116991675178090548) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16040845519) (lf 9150666026733141884986) (lf 16040845519) (lf 16040845519)) (node (lf 958565) (lf 8191246156226359771144) (lf 958565) (lf 958565))) (node (node (lf 12819095707) (lf 1116994971229945914) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956063) (lf 1144039661221429348) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577519767) (lf 1008916274539659336) (lf 16577519767) (lf 16577519767)) (node (lf 3162383) (lf 7010438369321756573716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3490125) (lf 909809595080851478) (lf 1630343)) (node (lf 12416589961) (lf 136347495743499) (lf 12416589961) (lf 12416589961)) (node (lf 125908377247941) (lf 1080962874132447284) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1053967664244637796) (lf 1876069) (lf 1876069))) (node (node (lf 5435957257) (lf 3416479) (lf 7453367401470543560740) (lf 5435957257)) (node (lf 12953460909) (lf 8265042150715703230492) (lf 12953460909) (lf 12953460909)) (node (lf 129206509478091) (lf 1116992771199909942) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 6051252706886319079432) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85231410240267290920763402) (lf 954862086377865268) (lf 999907981276201030) (lf 85231410240267290920763402)) (node (lf 9076653869361651826838) (lf 1026922981165400122) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573321) (lf 8412670166292385923136) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 87046201075363972919820304) (lf 1144019867797536832) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551866527) (lf 8412535051706494795828) (lf 140200551866527) (lf 140200551866527)) (node (lf 991305) (lf 9150666034429723279432) (lf 991305) (lf 991305)) (node (lf 3375389) (lf 7231844334202947633172) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 101165002719252) (lf 1106053)) (node (lf 11476983971) (lf 1080976070084001868) (lf 11476983971) (lf 11476983971)) (node (lf 12953526449) (lf 864790091347263540) (lf 12953526449) (lf 12953526449)) (node (lf 69825364451407) (lf 8855419056655101018196) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 7305766421785276301338) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 1144008873822109724) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893181639) (lf 7527136373262611120182) (lf 13893181639) (lf 13893181639)) (node (lf 57731273252903) (lf 909804098395127820) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12013707411) (lf 85768752300043) (lf 7453376409769309945894) (lf 12013707411)) (node (lf 12550856883) (lf 8855419025868775440412) (lf 12550856883) (lf 12550856883)) (node (lf 114912724082829) (lf 900822186901176378) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856716849) (lf 8191102041038283653128) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1279039888305635348) (lf 837769595577647158) (lf 909831585313407038) (lf 1279039888305635348)) (node (lf 12819325099) (lf 1117002670294368328) (lf 12819325099) (lf 12819325099)) (node (lf 6107603027) (lf 9371972915721065496640) (lf 6107603027) (lf 6107603027)) (node (lf 140204243271870) (lf 7453223273088327909388) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 872488965) (lf 3522871) (lf 6272613643467817746454) (lf 872488965)) (node (lf 125906229436579) (lf 1144030862645379156) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 918833286875807796) (lf 14161600707) (lf 14161600707)) (node (lf 14967070879) (lf 1144030862041202772) (lf 14967070879) (lf 14967070879))) (node (node (lf 647179) (lf 3441003) (lf 828759099197227040) (lf 647179)) (node (lf 7449485359) (lf 7379517370382741323804) (lf 7449485359) (lf 7449485359)) (node (lf 44535120437257) (lf 7822338321638029361206) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860044872) (lf 7010393326728413020168) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 117110136283283) (lf 109962706640968) (lf 909820590197129258) (lf 117110136283283)) (node (lf 12416622757) (lf 9150638988642703196188) (lf 12416622757) (lf 12416622757)) (node (lf 6375989319) (lf 8634085135074296856634) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 101164197412872) (lf 811091) (lf 811091))) (node (node (lf 6375612447) (lf 900822189384204346) (lf 6375612447) (lf 6375612447)) (node (lf 1581213) (lf 1144030865128407124) (lf 1581213) (lf 1581213)) (node (lf 117112149942421) (lf 8634031099575349706824) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 936849886958714892) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 7453250300183650320406) (lf 13221601413)) (node (lf 12282290339) (lf 1080989263955099748) (lf 12282290339) (lf 12282290339)) (node (lf 112713432342723) (lf 8412724202890844700724) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101198496) (lf 9372063002007264231514) (lf 15101198496) (lf 15101198496))) (node (node (lf 1695879) (lf 3539315) (lf 891800694129475616) (lf 1695879)) (node (lf 16040583343) (lf 9371783744745506291740) (lf 16040583343) (lf 16040583343)) (node (lf 114362699792520) (lf 1008906378935009334) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071985919098699946) (lf 828744803935240200) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214780949) (lf 139649520590974) (lf 891817192172601406) (lf 2214780949)) (node (lf 105015777091735) (lf 918834391085056054) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843434569) (lf 8043681241621995257920) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523817079) (lf 8191264170624869285896) (lf 8523817079) (lf 8523817079))) (node (node (lf 14966841503) (lf 1144016569262653498) (lf 14966841503) (lf 14966841503)) (node (lf 96114251527134608588390430) (lf 1080992564973011050) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135254024700054) (lf 9371954905720602493000) (lf 135254024700054) (lf 135254024700054)) (node (lf 3293455) (lf 6272586620770541846548) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9731907717) (lf 3293521) (lf 7010483408616565243930) (lf 9731907717)) (node (lf 101166211170440) (lf 1080992562758418538) (lf 101166211170440) (lf 101166211170440)) (node (lf 7822338331541218279556) (lf 9150639001836842729524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604255219359170596) (lf 8855491123045232099428) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 9731940489) (lf 3539325) (lf 828755801064947750) (lf 9731940489)) (node (lf 132503030833297) (lf 9150485866255372320796) (lf 132503030833297) (lf 132503030833297)) (node (lf 129207314800843) (lf 9372026953419035902006) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735787) (lf 828750301493461000) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 120407194837147) (lf 1008905279020367883) (lf 999910180299456586) (lf 120407194837147)) (node (lf 12953526455) (lf 900825490133680192) (lf 12953526455) (lf 12953526455)) (node (lf 132505178579145) (lf 9150539929242110165056) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712122552) (lf 8191020978444014092300) (lf 16712122552) (lf 16712122552))) (node (node (lf 123708011454621) (lf 1008916277022687304) (lf 123708011454621) (lf 123708011454621)) (node (lf 9371810785588751548590) (lf 9371765743541136310324) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 50033349713947) (lf 8634031101774372962380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 828752501322055700) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 7674701299961603538964) (lf 1597573)) (node (lf 15235113123) (lf 1026937272333533268) (lf 15235113123) (lf 15235113123)) (node (lf 869299194036617376) (lf 9371810779537410097204) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12913288357932668928030) (lf 1008922871609426004) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 112709673787525) (lf 3424613) (lf 7674755346455666966554) (lf 112709673787525)) (node (lf 97318390292645) (lf 7379508363183486566428) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 864791190858891318) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 909817292534661156) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161207443) (lf 1116978477548142603) (lf 8781559997477323096102) (lf 14161207443)) (node (lf 12550824083) (lf 8634085118581622439964) (lf 12550824083) (lf 12550824083)) (node (lf 936861435992506508) (lf 9371846811632964010042) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792259289136) (lf 7305676339897124077576) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 88521223397525) (lf 954863185889493046) (lf 1071961172301643838) (lf 88521223397525)) (node (lf 12550758555) (lf 1026932876770050124) (lf 12550758555) (lf 12550758555)) (node (lf 14295916739) (lf 9150639008433912496192) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 7305658327697637818380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 7453205264187376533526) (lf 1409392645)) (node (lf 12148056197) (lf 1080983766665396314) (lf 12148056197) (lf 12148056197)) (node (lf 1613893) (lf 8265096207105371308084) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 9372026969911710318676) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 647215) (lf 3285391) (lf 882806692772347936) (lf 647215)) (node (lf 4228243495) (lf 819740900933943324) (lf 4228243495) (lf 4228243495)) (node (lf 7047094345) (lf 9371864823832450269238) (lf 7047094345) (lf 7047094345)) (node (lf 1630363545429098570) (lf 5903624711100845686792) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 954848892909928580) (lf 119858311290970) (lf 909828291610361904) (lf 954848892909928580)) (node (lf 828761849185206420) (lf 9372062967922403770396) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14027448519) (lf 1026922976467779642) (lf 14027448519) (lf 14027448519)) (node (lf 2023651) (lf 855758702970912776) (lf 2023651) (lf 2023651))) (node (node (lf 4228112407) (lf 1008908580441292858) (lf 4228112407) (lf 4228112407)) (node (lf 864793395117523100) (lf 123156845871200) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 117112082825364) (lf 8265123239698251857992) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293449) (lf 7453376395475658784780) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7231862348606289805445) (lf 3211591) (lf 909828289865531414) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 1117018061242564708) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311491) (lf 9150593965840568942644) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 9150612004428334268512) (lf 7181492323) (lf 7181492323))) (node (node (lf 7600842271574581133446) (lf 3424633) (lf 828753601907441700) (lf 7600842271574581133446)) (node (lf 1369155862660497424) (lf 8265006121918684200988) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 50032947060803) (lf 9371954895824997842998) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929871) (lf 675614717875765256) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 270359) (lf 837768496066019380) (lf 104465953521726) (lf 270359)) (node (lf 100617327796375) (lf 100067101687862) (lf 100617327796375) (lf 100617327796375)) (node (lf 62128917192777) (lf 8633977051981774651456) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 5682263784414951669772) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214830097) (lf 1008911878707740736) (lf 2214830097) (lf 2214830097)) (node (lf 106115691372703) (lf 1144046258291196016) (lf 106115691372703) (lf 106115691372703)) (node (lf 8120967253) (lf 9150611991234194735176) (lf 8120967253) (lf 8120967253)) (node (lf 3293463) (lf 7305604288900155785236) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138699) (lf 3277145) (lf 7453223280784909303834) (lf 1138699)) (node (lf 58827831894059) (lf 1144050653854679160) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412670172896167501956) (lf 7084387493895012302902) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15369781444) (lf 9372063007504822370404) (lf 15369781444) (lf 15369781444))) (node (node (lf 10805715081) (lf 3441023) (lf 7453277330577507614758) (lf 10805715081)) (node (lf 132504104607889) (lf 9150503880653881835548) (lf 132504104607889) (lf 132504104607889)) (node (lf 8634058124478226456714) (lf 8043645209526441345082) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203907735727) (lf 7453205256490795139080) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120409073901723) (lf 98962892029963) (lf 122058139566174) (lf 120409073901723)) (node (lf 16711622837) (lf 1053947877464555584) (lf 16711622837) (lf 16711622837)) (node (lf 132505178579089) (lf 8634058116775067467840) (lf 132505178579089) (lf 132505178579089)) (node (lf 2089087) (lf 6272586616372495335436) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453079196) (lf 109960491745352) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9371806279240076607646) (lf 8264979113515059462196) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1558295504352788506) (lf 9150593979034708475980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178789) (lf 7453232284685629177876) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 7010555462912068419604) (lf 548869)) (node (lf 2617548835) (lf 1117002666804314119) (lf 2617548835) (lf 2617548835)) (node (lf 1441187619047604256) (lf 9371783757939645825076) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122060489244826) (lf 1117004865827815500) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 1155211) (lf 3490139) (lf 828759098794573850) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 918828892453175324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630151012419) (lf 8264979114614571089974) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273482311) (lf 1144046255204073574) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14027202705) (lf 810733704162213916) (lf 936849888703545382) (lf 14027202705)) (node (lf 3557187619) (lf 954848889755303964) (lf 3557187619) (lf 3557187619)) (node (lf 44535388921869) (lf 8855301948771138011194) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913600174) (lf 7453223270889304653832) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 8043618171440365453450) (lf 1080962875944468532) (lf 8781532989073698357310) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 954873083708735560) (lf 34638576050203) (lf 34638576050203)) (node (lf 8855446076609906966728) (lf 8855446067257749012544) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1720444884026638398) (lf 7453178237092054122508) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1335435) (lf 3424565) (lf 8191264177221939052564) (lf 1335435)) (node (lf 1315079680977813508) (lf 116557561512020) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 5033746499) (lf 8412616116499787612212) (lf 5033746499) (lf 5033746499)) (node (lf 15101321423) (lf 8634103163766457532500) (lf 15101321423) (lf 15101321423))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7231862355198526914592) (lf 7527046280383705464964)) (node (lf 11879686285) (lf 8412526031313100505116) (lf 11879686285) (lf 11879686285)) (node (lf 57729796874311) (lf 8265042165009354391606) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243913) (lf 936859781019861066) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1946329107) (lf 100067101990966) (lf 999900283755282474) (lf 1946329107)) (node (lf 1387172460461703188) (lf 8855464061865049227292) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5436465227) (lf 8855392020763685584954) (lf 5436465227) (lf 5436465227)) (node (lf 132507124760752) (lf 7231916385199915925512) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805813397) (lf 1080963973643681803) (lf 936857581124190278) (lf 10805813397)) (node (lf 855786745484361882) (lf 1144026467081896012) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14698569923) (lf 918844281992085576) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 7305676342096147333132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3309887) (lf 7453223278585886048278) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 123154362843232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55530505183301) (lf 9150539922645040398388) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510223393) (lf 8855464095949909688410) (lf 6510223393) (lf 6510223393))) (node (node (lf 1433745) (lf 3441009) (lf 1071957877122252832) (lf 1433745)) (node (lf 12819243183) (lf 7379535384781250838556) (lf 12819243183) (lf 12819243183)) (node (lf 110514274869385) (lf 8634031089679745056822) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962027) (lf 7453151213295266594824) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1237015) (lf 131952938975243) (lf 7453367408067613327408) (lf 1237015)) (node (lf 11437260579116744491030) (lf 98967590060084) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16040714443) (lf 1116994970223165498) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 882780300735184904) (lf 1728691) (lf 1728691))) (node (node (lf 12819112095) (lf 1080966172666970123) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211743) (lf 1053967668673855588) (lf 35738356211743) (lf 35738356211743)) (node (lf 16577716423) (lf 9150566955237920948296) (lf 16577716423) (lf 16577716423)) (node (lf 3260685) (lf 1071933684510949388) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122439) (lf 3195211) (lf 891795196571336726) (lf 1122439)) (node (lf 12416589989) (lf 131950455947366) (lf 12416589989) (lf 12416589989)) (node (lf 125908377215173) (lf 9150611980239078457396) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442819) (lf 9150639026026098540640) (lf 15772442819) (lf 15772442819))) (node (node (lf 5435957261) (lf 3219847) (lf 909828290805055524) (lf 5435957261)) (node (lf 12953460911) (lf 9150449837458353291292) (lf 12953460911) (lf 12953460911)) (node (lf 99740291233317385788735498) (lf 9371972910223507357750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 7231817306008113594376) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 270345) (lf 900818886352863243) (lf 107764488405060) (lf 270345)) (node (lf 9076653869361651925158) (lf 864793394579767354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 114912858317001) (lf 9150503900445091135552) (lf 114912858317001) (lf 114912858317001)) (node (lf 2089207) (lf 6493920523659648335884) (lf 2089207) (lf 2089207))) (node (node (lf 4362346513) (lf 1116998269764829248) (lf 4362346513) (lf 4362346513)) (node (lf 105015911309471) (lf 7822239241346715402292) (lf 105015911309471) (lf 105015911309471)) (node (lf 8120967241) (lf 1144024264971436104) (lf 8120967241) (lf 8120967241)) (node (lf 3277083) (lf 6493974571253223391252) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286739) (lf 3162411) (lf 891813891221798932) (lf 286739)) (node (lf 11476967587) (lf 1144024265575612488) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 8043645206227906461748) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 9372062994310682837068) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3277151) (lf 909828290133966874) (lf 1155085)) (node (lf 129205167055019) (lf 1053936881274535964) (lf 129205167055019) (lf 129205167055019)) (node (lf 12027736546106405347334) (lf 9150422830154240180278) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029942616103) (lf 9372063014101892137072) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812127763) (lf 900805696709787676) (lf 7305766428382346068006) (lf 1812127763)) (node (lf 12550840499) (lf 8412697168098940895260) (lf 12550840499) (lf 12550840499)) (node (lf 1495237412451287052) (lf 8043681238323460374586) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974385) (lf 7231871349203642138632) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 1144013269854748683) (lf 8781541996272953114686) (lf 18143888236557)) (node (lf 1414164371814563866) (lf 109962706337864) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8855446076609906933904) (lf 8634103152771341254720) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 140204310257855) (lf 7231844329804901122060) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3359031) (lf 7453178242589612261398) (lf 1597603)) (node (lf 12148056227) (lf 1080980468130512980) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 9150485879449511854132) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862815) (lf 1053958868151615572) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 385041) (lf 3342697) (lf 828755800662294560) (lf 385041)) (node (lf 3288719403) (lf 9371756723147742019612) (lf 3288719403) (lf 3288719403)) (node (lf 57729259986953) (lf 8855337975369133785142) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 5903588682303826657288) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5704687637) (lf 105564660129856) (lf 7453376411968333201450) (lf 5704687637)) (node (lf 12148170917) (lf 1116978477548748828) (lf 12148170917) (lf 12148170917)) (node (lf 5302214727) (lf 9150566947541339553850) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 909828288926007304) (lf 974947) (lf 974947))) (node (node (lf 1302559) (lf 864793392365174842) (lf 1302559) (lf 1302559)) (node (lf 1532061) (lf 1053958872580833364) (lf 1532061) (lf 1532061)) (node (lf 5704933397) (lf 8265096218100487585864) (lf 5704933397) (lf 5704933397)) (node (lf 3449251) (lf 7453277316283856453644) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 6494019608349008805910) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 1144037459715145824) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681079912863791333380) (lf 981883681659109428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101313184) (lf 1144034160576086106) (lf 15101313184) (lf 15101313184))) (node (node (lf 1695883) (lf 3391859) (lf 855771897110446112) (lf 1695883)) (node (lf 16040452267) (lf 8633913981795782049820) (lf 16040452267) (lf 16040452267)) (node (lf 936859236700815496) (lf 981884781170737206) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857656139946) (lf 6124994647185017716744) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 12282159251) (lf 136350985551883) (lf 909823888732012592) (lf 12282159251)) (node (lf 105015777091763) (lf 837769597792239670) (lf 105015777091763) (lf 105015777091763)) (node (lf 1712209) (lf 9372026955618059157562) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 891787499989942280) (lf 958549) (lf 958549))) (node (node (lf 14966579355) (lf 1116994970222805003) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 131952938975334) (lf 69823216705591) (lf 69823216705591)) (node (lf 135254830104774) (lf 8634085142770878251080) (lf 135254830104774) (lf 135254830104774)) (node (lf 3211535) (lf 7453160227091591118868) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3178833) (lf 6272613645666841002010) (lf 1122313)) (node (lf 828759099600830600) (lf 136348770959462) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125907840311429) (lf 1116991671688282164) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139264549) (lf 1080989262411513956) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 3288604689) (lf 3441021) (lf 7453376408669798318116) (lf 3288604689)) (node (lf 16174686381) (lf 8412616103305648078876) (lf 16174686381) (lf 16174686381)) (node (lf 120410282221763) (lf 1144014369366786102) (lf 120410282221763) (lf 120410282221763)) (node (lf 110621361578709332567638062) (lf 6125039683181291503624) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85232590831888008332066826) (lf 981883684142137396) (lf 108864000032838) (lf 85232590831888008332066826)) (node (lf 9076653868811560468630) (lf 1080966176693944378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178595529) (lf 954868680964603968) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147497) (lf 7305577262904345001996) (lf 8121147497) (lf 8121147497))) (node (node (lf 123705863954589) (lf 954873081225707592) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200551833775) (lf 819754095073476660) (lf 140200551833775) (lf 140200551833775)) (node (lf 1549304248956256328) (lf 9372026963314640552008) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3391773) (lf 7305631310497920057364) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1071957876316946452) (lf 1138821)) (node (lf 12013854883) (lf 1117004867103031372) (lf 12013854883) (lf 12013854883)) (node (lf 12953526433) (lf 8633941016587685855284) (lf 12953526433) (lf 12953526433)) (node (lf 69825364451359) (lf 9150566961834990714964) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 7453340374375221149722) (lf 9887797105876965343236)) (node (lf 8633913991695816810634) (lf 6715425576528734748700) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13893165251) (lf 7822284278442500816950) (lf 13893165251) (lf 13893165251)) (node (lf 61029808136231) (lf 855771897982861344) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161191059) (lf 85771235934236) (lf 7674755353052736733222) (lf 14161191059)) (node (lf 12282388643) (lf 9371927859933582409756) (lf 12282388643) (lf 12282388643)) (node (lf 112713566560397) (lf 8633977048683239768122) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 8781397851398063046664) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1279039888305635340) (lf 900819990092513334) (lf 8781560010671462629438) (lf 1279039888305635340)) (node (lf 12819325083) (lf 1144024268058640456) (lf 12819325083) (lf 12819325083)) (node (lf 6107586627) (lf 1080969471202213952) (lf 6107586627) (lf 6107586627)) (node (lf 140204243140798) (lf 6272640659568023879692) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 6493974572352735019030) (lf 1409359877)) (node (lf 12148121765) (lf 1026940568519524363) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 9150503893848021368884) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612319) (lf 8855491114249139077204) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 385031) (lf 3457387) (lf 7231916398394055458848) (lf 385031)) (node (lf 3154468903) (lf 7527091322972686172188) (lf 3154468903) (lf 3154468903)) (node (lf 7047028805) (lf 8265060179407863906358) (lf 7047028805) (lf 7047028805)) (node (lf 13282196226605860028488) (lf 7305541231908302716936) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 117110136348821) (lf 112161729896524) (lf 855785096081817648) (lf 117110136348821)) (node (lf 12416622741) (lf 9371999917527620468764) (lf 12416622741) (lf 12416622741)) (node (lf 7449731143) (lf 8855446063959214129210) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7231979435594699227144) (lf 811059) (lf 811059))) (node (node (lf 2080595991) (lf 954865384644313146) (lf 2080595991) (lf 2080595991)) (node (lf 1482925) (lf 1080983768879988826) (lf 1482925) (lf 1482925)) (node (lf 14295908548) (lf 8855392028460266979400) (lf 14295908548) (lf 14295908548)) (node (lf 3178761) (lf 101164465848332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 7231916392896497319958) (lf 11074183301)) (node (lf 12282355879) (lf 1080989262411497483) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853827) (lf 1008905279423381556) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1026943867188707424) (lf 1859683) (lf 1859683))) (node (node (lf 1433759) (lf 3252619) (lf 7674755349754201849888) (lf 1433759)) (node (lf 1450033) (lf 7379562406379015110684) (lf 1450033) (lf 1450033)) (node (lf 114362699776136) (lf 8634085132875273601078) (lf 114362699776136) (lf 114362699776136)) (node (lf 1957999) (lf 7010438362724686807048) (lf 1957999) (lf 1957999))) (node (node (lf 1543675913) (lf 819754091852234763) (lf 909831590682116158) (lf 1543675913)) (node (lf 101717107859607) (lf 954863188104085558) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 8781559980984648679432) (lf 8121147495) (lf 8121147495))) (node (node (lf 8191210140627843104918) (lf 900825487650652224) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251522628260181950494) (lf 1117021361992040554) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135254830006422) (lf 1026930673049174088) (lf 135254830006422) (lf 135254830006422)) (node (lf 3326223) (lf 828747003763834900) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13490004101) (lf 3342673) (lf 7231844337501482516506) (lf 13490004101)) (node (lf 101166882275464) (lf 1117021359777448042) (lf 101166882275464) (lf 101166882275464)) (node (lf 8412634141899923931268) (lf 9371999930721760002100) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604253569890156580) (lf 9150639028225121796196) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 10805715085) (lf 3359103) (lf 7010528451209908797478) (lf 10805715085)) (node (lf 12953460881) (lf 9371846795140289593372) (lf 12953460881) (lf 12953460881)) (node (lf 129207314768067) (lf 9372062982216054931510) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090831) (lf 7010483398720960593928) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 120407060603027) (lf 1026919677798285323) (lf 111063023288394) (lf 120407060603027)) (node (lf 136902151184567) (lf 954868685662224448) (lf 136902151184567) (lf 136902151184567)) (node (lf 114912724066449) (lf 9371900858127027437632) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712122552) (lf 666609717644263436) (lf 16712122552) (lf 16712122552))) (node (node (lf 123708011454609) (lf 1026930675263766600) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751548574) (lf 7084387492795500675124) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1558297154224275530) (lf 8855392030659290234956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 7453223277486374420500) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 8781505944386189901844) (lf 1204359)) (node (lf 8338730055520019054755) (lf 1026937269984591883) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 7527172400960118521908) (lf 1597507) (lf 1597507)) (node (lf 12913288357382577569822) (lf 8855446078252865290324) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 112711552868493) (lf 3457381) (lf 8191264180520473935898) (lf 112711552868493)) (node (lf 11611234469) (lf 7527082315773431414812) (lf 11611234469) (lf 11611234469)) (node (lf 4899528773) (lf 8855301946572114755638) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 909818392046288934) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013756563) (lf 1116978478823964700) (lf 7453277332776530870314) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 8855446047466539712540) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114362968260748) (lf 7822338323837052616762) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507191877809) (lf 7453250292487068925960) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88521223397517) (lf 1008906381149601846) (lf 7674737355146901635140) (lf 88521223397517)) (node (lf 105015911276715) (lf 112161729593420) (lf 105015911276715) (lf 105015911276715)) (node (lf 14295916691) (lf 9371999937318829768768) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 7453232280287582666764) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 720658410730946582) (lf 2483134469)) (node (lf 15369412773) (lf 1117012563684425818) (lf 15369412773) (lf 15369412773)) (node (lf 42336097181763) (lf 8412670159695316156468) (lf 42336097181763) (lf 42336097181763)) (node (lf 1843297) (lf 9372062998708729348180) (lf 1843297) (lf 1843297))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 891813892027105312) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8633895967397272535068) (lf 7449468967) (lf 7449468967)) (node (lf 5436416009) (lf 8043735279319965663286) (lf 5436416009) (lf 5436416009)) (node (lf 1630363545429098538) (lf 6124985639985762959368) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 954862087519248530) (lf 123156846174304) (lf 936849889374634032) (lf 954862087519248530)) (node (lf 1499191) (lf 900818893063913524) (lf 1499191) (lf 1499191)) (node (lf 14966989007) (lf 8855464078357723643962) (lf 14966989007) (lf 14966989007)) (node (lf 2023635) (lf 8781505937789120135176) (lf 2023635) (lf 2023635))) (node (node (lf 6375596055) (lf 1026922976333217803) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1053965469650600032) (lf 1564735) (lf 1564735)) (node (lf 14295793812) (lf 8412697192288196706376) (lf 14295793812) (lf 14295793812)) (node (lf 3326217) (lf 891789699013197836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73735) (lf 3227975) (lf 7305766419586253045782) (lf 73735)) (node (lf 11208532105) (lf 1144039658738401380) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182403) (lf 9371954894725486215220) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 9371972933313251541088) (lf 6913024067) (lf 6913024067))) (node (node (lf 1187857) (lf 3449251) (lf 7010510435711887654948) (lf 1187857)) (node (lf 11216124835161333678096) (lf 8412580074508629049372) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 58829979623499) (lf 1026920777444524086) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 5903651732698609958920) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 188425) (lf 864790093561856052) (lf 1071961177267748926) (lf 188425)) (node (lf 105015642742935) (lf 1053942379906416694) (lf 105015642742935) (lf 105015642742935)) (node (lf 101553310987325458780586000) (lf 9150485886046581620800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 5903624713299868942348) (lf 7986798647) (lf 7986798647))) (node (node (lf 4362346525) (lf 1026926277485690944) (lf 4362346525) (lf 4362346525)) (node (lf 140200686117047) (lf 1144050656337707128) (lf 140200686117047) (lf 140200686117047)) (node (lf 794709) (lf 9371972920119112007752) (lf 794709) (lf 794709)) (node (lf 3326231) (lf 7453178241490100633620) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106507) (lf 3359067) (lf 828753601236353050) (lf 106507)) (node (lf 58827831861283) (lf 1144050654123114616) (lf 58827831861283) (lf 58827831861283)) (node (lf 1630279) (lf 7379535399074901999670) (lf 1630279) (lf 1630279)) (node (lf 15369781412) (lf 1080992560946430054) (lf 15369781412) (lf 15369781412))) (node (node (lf 11879456905) (lf 3473791) (lf 855785095410728998) (lf 11879456905)) (node (lf 8855301943827497320592) (lf 9371864809538799108124) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8634058123378647646346) (lf 8265006138411358617658) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485263) (lf 7674566185375712411656) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120409073868947) (lf 98965375467572) (lf 7305793463174249873470) (lf 120409073868947)) (node (lf 16711688377) (lf 1080969475228827712) (lf 16711688377) (lf 16711688377)) (node (lf 132506252353737) (lf 9150566950839874437184) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438225983) (lf 828747003226963980) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8265006124671624773776) (lf 1053952273028038728) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 8412553066105004310580) (lf 1581121) (lf 1581121)) (node (lf 122610245066955) (lf 1026932872072429644) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 8781397857995132813332) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p40887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cb602f932b8952122a994c86f0ac14a1e94380be8faf1f5c05f53278efe187a992c77f07ad4c8e05f87cd11ca1edc0395315818a032c98a53218c8a478295ac4af00be4ad298fc38911994c763e680bea4e749cc16f527da4fa0932467c8ed119e1cea405c80b11221f740a4531b80ae0ce409d5319870e0f4298bd2c910394c5628c80a4a627100416f53118c8a158a950d2a1049d211645e8844a523004c05f92910f3d4c3e4488816a61b07441b3530b85921c32983c1b901024c1a42cc8d710b14c2608892d490cb2124432530787a205b442388910fd1200e40180bea60b1f3c05f5293870e02fc949816ca3c302fc2b191e10f994c0e1648720a6034b243e24281870e0a0297fc1cd25fb0b1c1fc52fb9c8a137c6ff52f981060a02926c74b24994bde1e28402a5eb06fc0de9261071a4bce47d883991da20e2978c8bd10294bbe43b88490f954bb614192eb81264afe40b88910f910a9604380f9054a4afa974c8dd109d4b9e3b888eb8ef6236c47688eaa58f1d44963524d8eaa1dc2440c8ed110120de926883691bb237c46e47d58faa02fa972c75102aa0c9a906c305064d203e407920d05b54b8e10592bba57649e292ac40324aa20da970c305064b1d4419252df8d42470296ec30b079e0e32464c0f7119123de47c88f724c14b6e3a58305071a20dc47c88d90ee14b662a080dca5af03d43d552d580d207441aa8152a5a7104407e81f8a58f0c1496352d185064b3e05f929110214b36472880ea597235c40352c991ae1eea3e8c0610fa14b1e192924307191f6647c88368fa302fc3e887a38f461f640a4527590224a9c16e5209809648223e1c8e70f85471e93a82dc919b1cec3bd91c711994b1692d8784a4cb1d2c93247b58f6a23dc3c252c3a36a2262944c73b25122262960d1ff0ce94afe02980a2a57b020c031820b255a4aee14188052573239c40852a1a542201a94fc0632559200e3e688e50f811eae043804901451e9e43280bf0f561f5a3cec80310161e743d387b710c64a7a95bc7d1017d4ad605f87cd0fa21e743d187b710be4a7e94f8072a567235c42f52b188424ab424592af9016224443152ad84160932955c09305b64aa63e192a791ce206a952c08d0a760372951c8d70fb14a8646b87d0903f1e9c40f529f800e122a464c087034a232294ec8bd0fcd483e90782daa5174a2c401529b85a20daa94cc8e510051f8e47387e290b7239442d5297817e1f443d1885f09114a5605f92938fc64a4647387cea51f104c1fc5287a50e1f520c2c08903094a360888152a51723943db528991f2233293dc08b24f547ee04691faa50f092c942c7a710154a0e32d92818d7a496692c88b0a4ff23ec459c8ed116549f640580bf0f4e1f5293dc2cd052d06260448188a4f3082c12541898232062293bc2db24eb02fc939c81911ca1f32464c05101451ec63d888c8a4e31d6c937d25b0f0549b62a7851aa36f02240c443f78eaa46da1fac3f701ae0fd2935c7290a821c3241ac4610b6d1ece3d98834a487490c41b5269842e08643a45267871a1ce42fc5265a4b64982931c16b032949863aa8784a39f236c3d6c7ad11d6473a92fc8db104b23b441248ef91de473a413c77b0c92209c475525d8eca1dca92dc8f724b31ed4474c8e90ef5495e1098030a4ab1ed4425485190a21012929c5950bf149463ae8784a49f04dc2dc524d8f6a212c202524b880a0d2c924c84b105f23e4417524791de1dea413c8ed11291ebe41384050f5e213a922c8f7248723e44115241864e47f63bd91fd104d48fe0f2923d880a48ee42692398f5a23ac3bd52378a9e1c8291ac15d069548ce1bf877691a3234439d52318afa1c9a43cc8df10f121fe47c887ea45f1ebc419834aa45b48943a4522b8fe248a646f8826a44f0bf417580dca44b00ac016866aa44708741678294a4430b34149521f88da146a2c8c4f30a35161e2c380c90b2148763ae83c90691486e00c802d08e94866107829f0525485e2e485c10245485619981150275175e21985d6a42702342a184330a01482e088813a9c033804905869f0d56381a905ce0d0d423812700ce031c021a946ff4f59a4163d642558f4aa4230b74907c803241b239440c520b897a12947a75205a40a1752904c06701fa01ea903c8610fb722f43ed520583921d9c31e5203819e035401852018e9a19e48ffc77b113a47f646f88ee842708441098748a3f7151428051f98ec61dca8fbcbdb075a35328fac0fd038a07e28f9c7210e520b248f8c54d01b947be39e87430ba547b607e81c503f5222647288888407044409e41fd840603140fe51eb97020eb468451e98ec21dda8f3c41923cb040c17f51e38abe216c8f0c8e510dd477e164870a8baf02342a184f88ba3175c39f85d0a3bb08fc34251dba3b217428e8c08d085a47428ecc53d00da13142158498a3af0724325853f0c794756033853d099212628e9c0670202132c03d51d18a2614ec27c42458ef6100c47588ed109908d612282350061473e3a5877aa39b137c8e5c5f723931dec43f91c791f223a28e2c2cf052d470e10a82928d83137c36051c18e961dc433a91bf91b6226e476889aa37b14cc3c051bb89be17f28dcc56d0b0203728dbc7710f0623648dac8f911ed46ce2ce859f006146c618583c1071546be10a82cb04b146b62ac855d1bf9) (q (ReplayFast.packedGroup 6 0xe1c143881111ce206c40988d710024e447c980e5277206449db804b1fe14ee60418387050e205c44887c9270e000c049539185664e429dbc18b1f2606447f8811102760c8419c90a9007e089a9d8c20b01060acc9d88282a76b43040c69010a72303bc9c853b19022239c40d881311ae201c02480f500c60acc034807b049a4ec407980ef21ae4ece86d84c90d2a434a9d8c2b305b60b7420090db0d2a1c5c86984c921ad427e1058083056601a407e81c502a6042c088909f27623e1c7ef80e5007a4d0e1418811102e239c448881b0f920b6c04983ff26854ec610582b3270e062c8fa84171f660644808509f80d207140a980190216082c15993af03164e1c9d881c1213e172484d90a10d2a4af29d8c2b300d203f403d820b0106018c85092bd05061a54408909b11ce172426487cf213e4d8484e5387810606e41c3938702d94ebe07e92baa7530acc87c9083070e4ea485693ad880203bc1c382b3220a020c13590e104124eae4078286a54f4a9c40853a9810601a40e2815302223ff49d18f9f01ca00f40c892eba5d60a129d1c0fd03524aee8fa83b30f5510fe21f92bb222245148959061212e4e8c9d2c15d21954e869d09194a74702049d18fb9274a4e9e875826b22ad4e96158808104160a0c40888e71036204c46b880101ca00fc95e82dd04521a7c8ca53a381fa0ac40338049273e01ec8ca80f323224af426493a18d2a46229cfc04901fa082c158806700f6465495e86950506462440884c911ce464440d93938e2e0b7295dd2bb211243f488f9059271b02040dc8387021e018c15e820b06864e3295dc2b3108e4e6c95d9392a73b438c1359122a5770acc041820b257640bc7bd8387050e204c40888d711ce2004403881b20ba0394105806304d6411c01f92ad05ba08a434f906ca5770d0c105808300c60acc95d539b856643e4841904d1f3e020c0dc838700c2043c07282851022205c47388910f9e206c3f480bf02da062c0c78191215a3ff407e920905b60ffc0fc81c922324d8429a9395a22e132488a484785661f9c4239393a10a41540dc83432246043c405c06310164d4e031826b26a6438a423c2b3108e40bc1a193498416217e04180632575211e105808300c60acc1c382871026204440b88d711ce2244403881b0fd2211c07993490416018c02480f50566019c834807b20da1324126869520c9211e1c381b900c60acc93c834327264c6407a87ab0092021c052806700f641b41d982dd03fa1c5c2b990688fcf012407a806721f2420c82680610fce02c40799117108e204c46b885f00f6474c24d84c9222644542108488908f0e1c42347e7a09a043c0dc90f9070e020c1599395031605b43f388bd102a0a1c1049399a1c24e5e1359104a72b012403380f500f6021c15980a50f462044473881b05b60b741ff8401215a07f488d85730e2e445a21fc43f1e764e260af9060a5c702049c4443f887e4e3a423c2b30f47020c14244818fa2052430a87dd108e0f5a21fc43f00c60af42408343205e416476d9055010206e4075838704160a1c4098811102e235c47388910f761f3c40d87e90f4641ac9719393a07a4e4620082daa5c706e407b81c925c60ffc0fc93198102062c0d2816d021a3f3a971c0eb057a0b6a3d1c0eb017e4d8429a906920ca4764831803b00e612ec8364481857a018c240908501064b8a21fc43f0f464c649c7cf132717057c826531986864c6481747a3887e4e2c21f80810372120487e90f91e264134159838700be043c3d18284a71b0a1c3d1c7a31025120615e8063010212041c3820b050e204c46b880724f112069c29054887f44448a2909722563cec8308fb900c60ac4040820b01d606dc08780350506204c408881711ae239c44887a10f761f3c40d87c9002601cc05f82dd012e10fc2408555230246248ec9190a717420c7c3908500c60af403f92e2a71305cc9c3d2f1050d4e160af8f1ea70718f49c0c5a10c154dfe37a8798a5e34bc43f353198372020403182bd0686416476d90551ef603ac1c3820b006a0a1c4098811102e235c47388910f761f3c40d87c900e602fc16e82db0126025c0ef849b0a4a1c3c2aa8503207a41a4082858a908f22444234843857a018c0dc9319108649e29bec2bd03720e1c93c83d71087201c46b8842a6f744141a1905c90d3212443453798aea146a3f0c8e50fc1483e9079278a6ef01fc072803f01254dd646b88e71002201c40d8229049a4dce34f82dca6e300b423d536f8112073c9ad536d838a03729b5c02f08f54b3e9678286a38b022c8e251d3809e474a939c0bf0e2a49ca9b4c5f511994d9e0729276a6cb18fc07a804900ce07b40c580a50ae601ea9b1c06304994d86079852b017d1f4e3e980bea6bf018c1a192a0a6bb041c29e80dca6b7041c9acc53f01b94d5e4018096a6ab2ac41e48ac4a6a7081c125535185ce03729a7c2e901b94d3638a8560a69715fc3945349868649e29a3c427252d4d1642d87b6a687062c0fc52a1a54202fa9a0c2b724f14cfe083933aa67b2174433c8e710cd4cee04582c301b913f604684fca673017c05f87cd11ca1edc039800524f90bd617a80dc8a030234280533780d60b1406e53358af21ca2998c1b901024cc2999c1030ca94cc608783430fa14cbe01a8096a56b03ac29792b4a657149c02f84272655) (ReplayFast.packedGroup 6 0xae41e850d980c64d0284bc1b127b5205e3a8920c9023071c969480f8ec61dda403c08b24451f3e04592208f77015c90a45518116486227cc08d09f102ae04380aa814f021c05344fb811a13ea27fc08d09fd096603582588537022c14d429381160a4a14ac08b05290a5e04582968933022c8e1429981160a62243c06d0931054e034815280f7019c03d40a5810e0292051c087014502a604380a8830702240c14181811206020c3c089030d120e03591ae887f0124142c1a52781049e16a92d8817f019c29280dd05aa44742968537272900de21f80372222451484b912b056202041058127219603bc05f8fb9031e0a0c40b88910f92024c01a803f274e3cea05fd145024e432c84b81b1225602041428f3b02c202fc80d43c7901e0a0a05fc11101de01a40a981d32326082c15880630506204c40888d711ce1eec3e780bf26c214d48c8918923b24f5c8c04285809203d48a28127219603bc84b81b12256082c04082b100c601a403d83c7024e120c024806901ea01ec0a9811b219644ac8a2909701de06c410580810562018c14192bd1022239c3e782852326485c9d04483809201a407a807b228a432c0779097036244ac10580810562018c0888153078f074c8c9828521b21f3a142c0bf26c214d48c884c92311049e895820b212e02048a282b127be406c0938fb901ca00f40c892ec824f4f7c80d9097024e059479d424d8ebe2332093c0f7010244ac8a28069009201ec9cf849b0562018c05880f32322474c2649181232a462434a92b0806f10fc1268483006e422479490fd223e3ebc04081b9057a0e1c1058287102e22443f4936727524f7201bc2b3006e049c8418f87210a41ec03f820b2789049e093828527b23c7a142c063037202041598069070e082c9df828702a6204c4088817018a036446b88e711221eec3e7881b0f920a1407580bf090e4ee41e3448781d6018c04083c7006a063c039932f05ba126c28185510e1e162c86b43c782ce3e4a142c2b31dfa4f0c75c412781020acc87c8f13215a3e7c1c380eb031e00d49754037806e4f4c78f4037a7be0714159806901060a147ef90831dd63e1c01b8063041603ac14188131022205c46b88e71122201c40d87c924f20b6c0498127078e054c01693ca850b4f7c0e282b300d206e41c3828502a60acc041838704160a1c40888e70f9e204c46b88070f761e8403181b9005a042c9c393e101d602fc956852527c6064401b801300e6121c24d84991f794f8e2928f71006a004c03984870936126481153e19d8e064475c428581063e7c7fe810d03220a14978816ca7bf0714946c0692519120e126843f0906422479490fd223e0af410593c927bb059c85c53db810204340c6816ca79301a40e281530032042c9e44483849a10fc2418f1f27a64f660b390b2a7ab199c01853d3838a01a40a98111279b05948014483849a10fc9e693d309063bac98ac16720f5436647388110505427e02883370275120e105806301060acc03481b9070e0a1c4098811102e235c47388910f761f3c40d88410fd2120c84f811102a6074c98a80eb017e4f5420090d926c214d486b90d323b243449ebc03b097201ca9eac2b305b54c560e9811100a206e41598efd1eaa03bc2009361017e0f4c7a985350c2a3d240b885c5031604f498a85b689070acc041820b070e0a1c40888e70f9e204c46b88070f761e840dc8063021a4e1c0c68efd01d600dc05f92ad002601cc292841f0906126c24c90d2a13f082c7638ff101d6100484f53d39e264f460b390aca79f239c40887a2a79b10fc0e2806902a600640e281a927814f2e10580630106204c40888d711ce1e843dd88070f9e004c03992ad017e120c24d85250932426a9e0c0f7010e4f029e4c0f7010e4e1c0c593c181464ec61d981f8a75703dc04382a90145427e1c3808305664eaa126c43f049a422487e911f010206e41c382bd04160a1c40b88910fd2427c7d79367275242e407193c0a75301a40e28152a6cf0204085811102da0644804509fa23e0af4040820b070e0a1c40888e70f9e204c46b88070372427c85c804901ea018c034807b255a453c34a91490992452c07880bf0a5617248a6509f80d207149d781530316042c9c3424d887e0acc9d4909f210a02040dc93b1216603bc200824d1f52063c9b3803325554d9e7d490850102018c03493c90222054c06281d300f644cc9e39366a7933ea4801803d216642140c780ef01024aaa3e6c26b21c509368598401210a06e41599123009203d485980ef210a0204031806900f60934088815303a644cc3d5818b278e02fc3e688e50fee190c0f653c78a5614d489884c9225d1eae02480f50f560edc09d424d809201a413590e3040e44d407a807b216603bc842808120060434021824ca76306e404082b300d203f40e281530032042c088807b27463ea49d89122a76f475c89853b1a00600f407280fd04d6438c89a8207049a0ffc0fc83b92761093603182db24ee207446b87a11002201c0098229049a121c338912f098e44b29d8d1f907014dd6031881326ea204284fc2b30106082c84f93b1276e41ec9e2c2831022239c40d9390a76f082c15993b71f6643049e1c0e52783063c9dc53bf821604449c393bda77a063c0c68f70a77b3e4c0c88ff0a76f082c9db53bb84d63e529dbc2b30106))) (q (ReplayFast.packedGroup 6 0x3a7e1058e9f01060f1a3d5c7ab262706ac96b47ab83560edc07a8051014a01ec3d581452623045c41a52f58aea1ca293ac2af24ea0a0a879d37521b543c69588f2ea1df21bc2af50ad85aa0372826d0f30e2e1a5487884c921dd40a681487170d2a409426490229d3f1014751923a8f6721fc2fb40bf9d3e42b401b80bf1e2644140b08ffd2612056c826473b8f661cea976c0fb0a32029a95ac051028a04ec05180ab005603ec90f8246a23748e441840bf9d3e42b407782af006e02fc7cf818f2732446601f820907a3024c95f8282817f42b402480f501de06c403d83d11ffa02fc8825117810608241e340bf81ea021c157808304d64c24870911b209a082403082832572206c98282dd017e1c5c0ea91172232132429a911487a303bc88282af04d6438488d820900860a0c40992b91002206c11482dd0ce20f4274fc037256a3e7c1df8e9f21c24bb47fe939702ca3c4a976d2ed22090f4638b83d0a5db0efc7cf8e9f21c24c24135938e9d3f03940ec8e9f01060824975d23d078d4b6e4298404a5a710c42178748a57b06ec44b52b5a20a00dc958c41101ee071c956c1a903f148661f983f505aa45163b386290f25444e1a4880b905e208a1eac80110250f4688991d3222d00de01b83d107aa422488f914504160ae43f3c3870f9b0cfc1b6448583224aaa1eac3d507a212143f3912b224642cc3e681671e3d1f367d490b3080242140c787cd05621556072803f2431121601b83d10fce42141ea8fa9101644ac19f92ad1e3e448c01a80e5090a4a143de855490bf143443688d4890b00d407281b901020ac4031833f0496093c10390e310be059480181110672015c0a08485256e4b242aac073098644d2242c599006a039404987c50f924b2440f807305ba12142aa85b7225e4764898485f8316064442f9002a55b4e7407282b1007e081c125880525321f0c40c809305b6062c1ff91f4901744ac1b29055067e06e4087880b27094a869518148a42b092c84fc8090fb60522405c2b11015217e088931a87ab0f4401b833f25420f5401b87e71e3e4f6484f885ea267014c0d493aaa13f07149e6828580a20a1242fc36520aa055c80181a5213e0c643b5836e90830a1c95c8840908f1dac1b3443f8352028a1eac3d1006e0cfc950843f07a200dc19f884710be42cc895912301ea012403d9085010203bc0d884010562018c13590e3226a081c1258809250a4a643fc88450faa20641ea8525278e237c3be91330e2e074c898921527054aae08688ec90bf082c158885e908f10fc42393a520c110fe1e88037067e10fc950d1452112447c15c838704160db614388132596092a1b2c3650e820db221fc04901ea0f440318037067e0ac43f39085225602040dc8847038a4ebc0c5807b254210fc1ff912304024d4c9429299226a1f5440c93c72266192c9c99130a543126c15880b101e644c48e984c9225a44d489784210d2a49f61279279a55e122a21fc1c5087e400c08680f5009201ec89181b901020ac40319353100a20249429299226a1f8c42287d5103205bc1ea93c705be17c43be91330e2e4eda3f3c3d1056200dc19f934887a300dc19f9083222243e487e8387057206e41e88f9f01ca1e8c409881525724c3c96492a3108a206c3e491af07fe100485691050fce3c4c01a88bf0126062c911904d038a07e4082911705ba15640395223821e05223f3cf9f01ca43e4841939b04d647d4870818b041248821e8d083222206e487c82b9070e43f401b833f0fce3c4c91190ad08020f449e78840a447420c0af904d038a06e41c3922302ca06947fe522381ee0ae40fc87a307fe205442283d08fcf420c88890f921fa1f9c9d693a3215912060e08480a41f018c90743c7855e0f1a910c2b92771486603f92aaa42b021c9b2520d80fe4d5a8e1c06324f923e603192a091eb1d6496d48f3810a4ad2478c1b725e91e76032879c91db0ae49c348e780c64df2140c08305012396295931091bf0acc98948d78a724c9a468c2bd2661232e036935c918314a499648bf80fe4cba45ec2b7257901ce02f80728cef1d3433b416d810205b2125c0630495025e03f8096813701fc04d428381060a0a0b7c08102dd05ce0408172891b0194246448b80ca122a049c07f0125138e04284e289130194244449180ca1242247c065091d05c6040817084a3018c128424f80c6093a0a4c0610291138604284e089cb0214272409580fe025204cc07f01310ca63a88328864f1d44193432b8ea20caa2d9c74f0b650a1e041828689cf021427347718e961dc233cc74d0cf119ce3a686728ceb1d3433a48b991be2342453c8df114d20ce46f8832913b237c44e47ef91da1fba3d0c8d70f4122ae46b88aa9003235c400489791ca4c7242ac8e51171214e42a8852907f215441f482d90aa20b23fac8550fe9221e44b888690f7225c43d486d912e21b23f9c8970fe522de46588b69153232c454486b919621aa44fc8cb113d22c647c88b0914b23e4452484990922302457c849115d224e424889290ef212443b4891912222fa456c8911159223e45e888e90fb22f443e47f9917a1fe23cfc8e70f3d215e47388568fff239c3ff477b91ea1dea46ac8f30ef5234e478877a8e77235439d47a991a61cea009c7a900251e963d280128f431e84009479f8f3e004a8d7c3870372) (q (ReplayFast.packedGroup 6 0x4024984815f20b10f4601a80e107a1026e88f820b056e018c7d7826b10224394155818b007e0a0c88c8813261e039c3e4914b0136474c220912d241111068a39089010240242df810d0b621e845d786d3088219845d5486b850a00dc05f82b1205221ac8428f8704163a747ef9309205e400c0ad8eeaa00703bc842820b05623e1c141826b20fa00fc9ba90a09d3b03bc0c9803d07a121ae4358e9d02c2056c801930920a93ea6182838a9d3b0ac41058e9d006a420a74ec1611ee24c240ad8f7a90d703bc4358fa91e3e063c1358e9d007e438a826c50b01293a76158826b226a438c10380930f8a1f2440092cb103e08a49b9936290d706c404080ef0562018c105932f0066000c0ae9151209a063c020828325724c14077820b05620a0c98787c90132446493a85530a1a21ac469826b1d394cbe10582b121063ae49978f7b2612058c7b8532f8562082c84181551ee2012c087904da776082c0d880ef0562088488b828307fe077c40992b5209a4b2c1c180c7018a436419f83f2a2a33ae476d803d26123b1a7decfbd0d2a3f12841c0ef031e0f42814c0bf05620a1401b9029210a3e1c83d820b01ca071c1418813261e4b243e490831dd600d403988bf24ea156499881052139420e135881120fa062c88c5029817e0a1401b80b11f5242cc8148f1f02be415498493cca0530394158826b1022438c0c58207007e024c3e287c910024b2c40f822926c60b7434f9134817f420c05f90f8850b00dc81482851e524ac485690b8a29f0c94412884d080542b60b0815b20124c2482c42a98a7a1622142d029006e0aa478f90ad20064c2482a828502b642ca142c1c7050942b6958816121650aa685680f7205200dc8a782a922a14cb61c692eb8fb223a2154d0ad01ee0aa48a75211805e11da8a7c0b120f542b68148037215a453c8a8ceeb02c23f7c984815b205d453e85682a982ce0aa28a4c007091142b601b80b126ba41ea814d0ad205243f488f804901ea01ec896c4c9229e45348a45029a15a012407a902921f20ac4896512f85621a3c389921126c544b603d91d304d6126c264912d226a438c89782070d2a10849b19131901a21942465029a15a012407a9131205201ec26490a12136453634a88bca26302fc84150ad806e42b487e914b010e019c07a90890102447c8a7932f217206c407882b70416018c14188bd257244c498281d50a564532898c68f0d2a454498e9148a15b42b487c913101e6012407a807b04d644d4871871725d54ca644b9328a5d7081c15882dd103a200496593630d2a44bc263912d008e19c411450ada052420c84e820b01e6428438b9274a05301bc1544e95809201ec10590f11d293f0e16a870a9d5300ac1234e9581de49d474a91728f570ff41d483fa8b2f3aa496842a9806e02fc0588597035600dc05f80b10b2e1eac15482729d53149429585290a5a3d547a48f5703aa01b48564ea78a560574834473b8b923b6a2cbc59701ea1cea2cbc20b055e165c141465f8cbe0fca2cbc5970e77058c7634597877e012403d826b0b2e058c7fb4597855e204c965929f0416092c3af8815253a200407781b100c6020c88b927503be40a40868155212e010c0b7838926ea08a43d0834b1d5219642cb873a8f8347f419243c7834a07e2058c0bf0416020c01b83bf016203ac9968fc3016202fc01b9343018e0414075820b055e0f1c8b98fb3006a0a0c93a8813261e4b243e480730ab222fa1e3d2eb038e03ac10582af01060efc208930926ca1f043db9349006a22fc1e3927500e615642028ea724754bae10582af270a3ecc9759366a70b071c10582af08224d949b3937d82ca3dc29b3c7b70f8203ac01a88bf012649d403981910ab240929b2c20b25324b349b0c24b050e0cfc1c183f2a6873f0c05880bf006e4d0c0e3820b26623ecc984934982be3dea9a1c037038e3f0c05880bf04164cc47b893431f66055c1aa8f7aa68702fc10580b1006e071c9988fc325e23eca998c0eb055e020c01a9342a5e3071c20881f9075e0ee41fa838121e71d843b94fc39f8643047e180bf016205947f881ab01d6082c15782a921520a0c01c90f2a56b05b4978828685530ce415492b4a5d74b341414fc3816200dc958806f04ed3eee10982469d3f4a2c86c4e99a59201ca748c54b044f10ac24340b1817e082c0418037077e02c41138e991f2603949754227844e03cc0728eb91f86474c7dd8fb304160abc1358f950506011c4098801045219c47e242278416020c1df82271d224baa113c3bf044e3a7a878c4c9084a22f274ac71722ed089e07e820b055e0efc135881103160a0c98787c9209a00cc02580931ee23a547ca810d044d4136826807a816302fc15790f11dfa03d4024807b09364cc405880f321ae474c26490d121b6434c210869524f24a7a998c0f50416436c45e927526921c5c86b50f1806e4cc4878535d838e1044956465f85aa1e4a212d1770d2a45a2113c20b00c60abc0419117008622f414193751026200496587a10452089c125865f06061d7c202884d1136233c2128672a6af40440ac905ca6a71084245534980924ecc03d5331806e44cc99853418ece1e4a998c271265f06a4408532d9d324baa993c1d1251941361059275055e0a0c45e904d22323f149ba8717008e3f0c8e98fbaa63b0b5498dc54b01b9) (ReplayFast.packedGroup 6 0x3a9c1438edb1026205496588452132082c15b81110e7601a42928107010e03740e98f550a723d5c38f870b0efa0f4c1ff936c8e77035c16481531eae0cfc12886e907ad165e7978f530e763cec15b859701f242622cbc2b70362165c84cd3871d71165e15b820b00c6020c04385968e7706c41058063259e14ac2948f551e921cec753c20b056e0e1c1438815108a043c1a188ed03be46ba751cefd03623b1c9d38155271e4aaa220c09b006e3a8c8f8826901fe0adc84c804b04da01ec26484250882021c75350d3a1b64534869444181fe09b42204425856e082c2129157253e0e1c9ed8804a13309a415b826d213203fc02490f100f5452e808816321813a8e01b826d211e00dc751809a8883012c03d82b7218206c422050e7a2ae45cc8b48529259d3a8e751826d04d24c4c15b8ea6a13744648234ea79f664304873818f22313a8e8f8826901fe0adc1368ea3058e3a9c84cd3bd22f13a9e75182b70416018c0418283257243040d8815d26864c140e881d51d4e41aa751d3b5229522f604d82b7041600dc08188bd1d4642e477590992302426a8c4c2c705fd460615b820b00c6020c0d781c7038a072479d8edb1eaa44f61c3810f0686120624092e2a173026c01b826923a644f2751c103056e082c7518eeb1d8e42e40c592ab0826071c100864b1eaa05640dd938ea1733cbc0818f9527c53a8e8f881031d46062c136914b058e104c0e393670402192c1dd83af23ce0fcc38f90a18ed21e4a751c10304da3a8c0fc81fd038e4eb402480a50ae601ea751c413225a4eb245ec0370206026c15b820b00c63a8c45e8eeb1ea64f8484c909b83f2062c0d28eb922323c1c1338f2ea133104c79d8841870e210485c48bd81360adc01b82692412460483e90a126263e1c01f83d5117a19c434a9099098e426a8c0c03704da09a404d82b71086062c0d291799f66446487351518c52193287ec2b722f1210e904826d04d2040c989884321fa43aa421c2b704160e1c421828707fe204c8fa92cb22a143ae15b8fb921d6465401f83d5117a19c434a9181098e4622421d39726f6210a751c03701364f94797803701364f94847803704d2019c04d93e502060adc10582d727d2062c9f693ad090a0b1c20981c726ce0eec8f387210df61bd406e8ea313c54fb601b809b27ca4fa40c58103010e4d5c0e293eb058e104c9b3939f04021494316935d26c14fae8a5809aa7d3040c9f490fd27594fa689691f526ad4f969f293e784da3baa9f2c41b1ffa040c15b820b00c609b476393e103f2062c955909727c7056476d53e1835e071c0e48f3b27c23d529e8c48521073ee488c90ea890b23b4242810d22323dc27fecf5304da45ca04dc09b1e263ff49e84435886e10d43a44ffd81363c4c01b908301c23e7c0b293d71ff9420e8419104a71721942445083806e026c78981651ffa4f5c7cf93e30316420c88893092715420e15c911921054f8e0818f9527154f8629592cea7bb0ebc9ba529381060ae494952cf81060ae41c392cea7b74ae4143528ba5164d8a9ebc2a711914f4e9bd9156a79f4b4c23a53c983523e523e6c20b070e1f349e453cb8a7a121a9e3c67107a94f1620993c3838e4f060d381f8a77f16642db53bb838e0f1a989c2a726254ede0718fb2815f02bc9db53b9a18203c48b953b790260a0a9d9d1f30c9945e61058387050e204c9659179275f436419f93dea75b455c1058ff6a75709b4955cf3b25563b1a9d3cec7031a3bf29d2c6fb0f254e8e39e8774a74309b48914ea39d4609129cfc06903a203729ccc64b04014e563b386290f2d3fde9ca8fb29f2b07149cc44859f2a12147fb539d9ef612147e7539b83a6054a9ccc41b03f14e5e1058843067e3ecc9ef9395890a40429c9c6ff0f254e3e76d8f2f26124dd47638383021a4ad284bc1d1081e4c249ba8ec707060a1c40a929d212e3bf41d781f8a70f063c88c82671e0d4e16330867ca6eb0744163840f06aa0fca9b9c6f50da14db615382fea6cf0ebc1fc5361856e082c0418063256e1f54965930f26c14d760dd9174a687019c041808701ba14949685331a3e23baa997c41b211d47c6136908ea2f309b48a8d37b21b121ae965886aa297455c105914791da0434808513d856e09b4873917722c219c402383d4a25b0bb496b511f80d24db287ec413038e07e2872c5f102e5438632581fea1730ffc20d91af067e4f7c9bd50ad83aa0fca844c2a70145420e13390e08137026c8825029858e07549ad40bf83aa02fa1eac20905060f5411450098b3220d2801c6470abd3f0e21084889f5f1bdc06e409b84da00de01b809b22793a76424880c9d2b016c23a412783a201a4093486b867e436204dc0370136448a408d2d308f11f269b1801109150a162a682848aa70cfc12743d185621a3c38986ec817f0b548f840b18cc21b4a04dc037211e02fc10582b101360a0c98787c901ca020c0318037016206c40c790830faa0f4404c80411e5e45848e991730aa649d204dc037211e00dc7d980b1006e026c0b38f2e88830574033808300c641740e8811102a60cfc86c92850faa149406e82d522f214b429b9173099245a2142c7911f85026e05880bf006e03d474a4037806e0a1443590fd223e026c85c8441215a3ca2220cfaf21fa0adc84490b9031e038c88c826b21c9026e04d8f2902ca)))) (q (q (ReplayFast.packedGroup 6 0x3ee63ec839093870ebc4e14f958dea1c827c9c30507213dee10782949d7302140418eb89eaf237445a4f55810201fc7a9c1e5032d3cbe29f858501b93ae632d86c28bfb16542fe4ea78ece1e6a751c06310c64acc94292b700164d8a476c0850a66225a45ec08701ee0372435c05501490f5e1c383d6908713f4280842d0a45210608290e0902b1f0c42e47e7884e12bc3e6c48b0e774d1403946e9839204149ac44bb807603ac25d80728b2f0124052448182324ea2220c6310837168430243d5839604640c0436d8e221a3437643598ece1e520d5c749042600c4331824682e316843108604815f044c0e1819d030101c61049274806f00dc03890f927423c7c9ec9123015e040c0b89055034e3e520b8d085015e106c08181b7021e06ac0b893c3225505c615e81708357081c13390e282e30d0c90a40afa7424f3478f409b8102018c15e81b9250d01c601b809b02e2037c05780e901da01c4070835921ae3e4c860836d00a20adc13390db215206ac052851907aa19c4868436d82ca3fc21acc35906da4f5c7d94425838a104c100436d86b20594808435986b23e1c9eb81651fbd0d6615b820b06b24f5c0af8f7b26124f7c3f38fb886b33f3c9be82b725621f340b2901a815f00dc99880af02e2026c01b835906da1094797817101be026c025807b099211049db90d288834c4c01b442581be09b477e80e31d7201440d5908886db0adc1058ea304da452a1acc0af02e200dc9dc844104da03c47a940af82e200dc1ac80af1dd64c4c85c8f8701ce4272057c0af06da42e4797436d82e2037c01b809b06b202bc39d4359815e423c057817101be026c01b835926ae071445e8f2f275a012403d84c908490d660578171006e12041ac80df102a071420992ac86b305c40578815006e02bc797848106b2062c9f54359a25a47d2057c09b056e082c01b93e7015e0d649ef930904da0cfc1b68f3a86b300dc0b880df01360adc10580af038a0d641369096815f12040b880ad01be026c15b820b006e106c85c8edb021e165c16381c703f2062c95a8383015e21ac1f94597821e165a240c171006e12040788ffc8b2f0adc1058f3b070e0d0c2cb8286890305c404d803709021ba422090c08dd3037c374873b8e76104c0e381f9034a20568b980e71f651cee7978269108648240d290fd21d51ba605680df056e082c136841b1db63d4c08780e71d724eec79d82830686165e950881289034d5c240815904da3b6a240c26d1d8d11061368efc86b3037c105841b03f2062c9d54171888205c498a817108820d642408037013611040b88167056e082c8658387050e430440992c921b6099c26190a9007201ca242c66927a91206240930902ce4302240c16709010db61c3836c8903057c81e435982ca059c7f841718882026c15b803702e205947ef932f06b207140af902e86b3423c08181f9031606941338f87223241f20b8c0370206110404d84850b2e4f0c01b809b088212142cb873b02e20d640d781c50392455c15b820b00c6020c1c3937b22ea120482e43598206082c0fc818b034a455c9108fb282e305c40d781c503924e2415b820b00c64b3c9c6906b20da14d483291d904ce418c823803b278d05c608182b70416018c0fc820103160694325815f1eaa4f7c19f83590f2e3d5c0dc92cf02e21494164871f0e1505c615b820b00c60e1c0dc92cf050e204c40a92cb253a2114128817107ae185437491aa8b2f0adc10584130b2d1cee01b809b0882121408193c50206210475388ed035e07140e4873b22ad23b60fc818b22ae082c03181b9259e23b4087917321ce417429585c922e93a9e15b820b00c6020c7fb81af038a072439d9191232614ac968473b856e082c0318387259e0a1c40992cb0e763a9a7fbc103056e07e40c581a51eae0adc105838711da0a1c087881325964ebc7aacf7b2232099c8234841856e082c2cbc41b1082455a242c103090a408c83081c50b2e22f6163841303f208049b3864b07760ebc8f383f30e3e0d8c3c94597a04641840e28597090a040c15b820b00c6455c1c381b9259e0a1c2928815253a10647aa88bd1fed408e24281030836408c0e381f927ba3f3e0b2815f1f9d408e20d8103056e082c031902703f2408c0c5808704ce4f42813c1af038a07240b282b70416018c041901b1f9e44f48134481821e1202811cf5502060804465864b02ca406c8139023037214d49674f558206035c16482010c96059480d902b204e06e429c92ce890b040c15b84851eaa0b1c20981c703f208049b390691f6600d49b287b700e645cc2609176a0d341841638087273e1494316935d058e4d82830c59720b93d56242820b22ae3fdc24291570206106483080d71ea9418624291570832082c08181f90316451a2cbc1572021121608182b7083612140e381f90316165c1d7937504ce4d240af909a8b2f4ac4242c2b70416165c242901b1f7206447abc26721051216081815f273a3e540c582670909165e20d81030b2e3d5480d8157279241827aac2b70416018c1c381b9259e0a1c2928813102a4b2c94e873b117a07140e48ea7a0d214ac83548bd810e07e406e806926311cee1a190d88b2f040c06b92ac8883026c15b820b006e22f42208eeb1dfa3a8c7978eeb0b2e3cec984815d1db5165e2cb82b70362082c0318387259e) (q (ReplayFast.packedGroup 6 0xb543148757014229a45338e7f0dfe4cb49408b2ca65b4e543ab932d1c960efc39993e2a503411c32740a18eae1d640508cea9c0b07dc2bd865081434e541f883df0e964cb48a286d70c521d5ca2380c90a82151c3288bcf1c964a040fc8e050142147aa23d3950d7240be8179144a88b04143275443a472077c956532da72a0efc31487330e9641a40b4932ca883151c362843b09f550fe314864d0b32173c8ec85b6a87b411c32852818e5e137c9405439a87220f2442c8b7110950ee4588822960b50ec095812f160950ee553812d187d226e46d889b0ce550e644385f8a86f1664a1ac76b0e9150ce22494318cb619caa17c76907be1e5aa16c5a10c0a29b42ec542b8b36192c30380af229950a60e392b4a84f13cc29048a18d461964339850d10da22828bcc67f0cfa016c8bc54258ed6173a8a3d229113a451c19351918cb6464435e54238c2217daa10c6d90cba1af2a0fc45908d600c29b8c01926e150761e48404a837015405551578ea24fea463c89d118d228e8ab88a2a81f24dc043808b05da08dc1554937926e503c4e8941b139226543ac91cf0ee21a944e2528ba51601caa0dc937281e2744a0d85ed1369506e49b8ee3281e27442bf85eb137924de49b940f12a150663af865d1199505e32c874d119950563a185d8a82702340448608a81f501c3bc53cd8d564b9a848c5730ca9423e8da8782a05b023404580b1010e00a400b940e9dc70be439449558c1e499249fc3b1048d24de4938937076a241449d85dd127e25540b593cc926f501c9f893f3127a02340438089076a24140b58f7f211e40b42cc85b70bda057c49a8ee3106a132c49b85072121501e1bf906f0766501c2f2893aa80f0ed4a0390d292ab0c2c3a5877b107e4b741c6895528230efc9ca540f8a42147c2b984789053227c414540d84760aaaa05c30302560c9aa04c303064d501e012801706f604eaa02c53328071bc4a00c8910fa913763a5877a89b7136c26e9290a7ff1d2c1e783f6a7fb1d643ab89a4a7f747f497053f9811a021c2bc851e9fcb196c33a4f89811a022431286089efb022c7be8f89031e06447f24f899efa021c0458f65031a3e229fbc4df0bed4fce046808927e525b69fb812d025625b29fbc907025e24429fad3d9147d4fce2cd860aa7e3032c0128152a7df0aac4a853ed8a9e4fae46987b10e3141be1d989509fab234c44f86729efb021c04580891efa41bc0c98fd48fcf14bc3f35259a4b21afa9f0c30b27c14fa604680890b4218cc30653cd811a24f40b8893e9fd7023404593729f033e047c6d3cd1fd606447c6522fa45e23f27c0cf8120e94f9e2ca93e5a39217e2471c82d11c54f8e3a593e182d64cb29eec58f0a3d4f6e1829240a7b30234044938086971d64185832710160d2a9ebc60f078a4992925c75906160f0492553d5878248f29e8c6290c9d3f6637a872691c7238c3b84f819fb2064c7c053cd831a063c7b553c98bea195c46653c780aa029a9e2c751247149c637292708437086c10e8748a787020c15787d4a77746041dd80a4a77314cc213869709214ede34b848ea76b41a428053af810a14c444b53ad857a070495b53ab8c8218729d3c75b0f054e86081939d838e03729cbc103271f072406e538985860a749c3c20f05254df6026807aa6f71abc3558de2a6db1a9435486a11bb54d9647b88d8a37f1aac33c91bf0ee14d762d185c7086e1d229acc3b903f14d5e2498030a62b01a498a524f8b32493a9a4c65b0ced4d1628385051ed94d0e38d93318f622382997c75b25894c660af8f5aa62b01b42e853138a961e4a39dc10501ee3dca1a6c52909521cec2474347868e1ccc1a64fff85620ad47ff53098d7601c2971c093257e4be2968c6bb0ddd4ad604582cd01b94ac63cf87b8a55b213420252ab80b600c2954c20925f14a9e15782db254e4be2950c2af04120a0a943c5370d1a122a93ad2a905b9488638a82de94db150c5365215839a0e8c16683f2a3e348a442751df8a9a477a8f3c6590ce946be1bf8778828b044c0c0413f828a006409f51ab8db61e0a8cac4630cf9464e2cd85b694db10cc2434391872229b43b183910ee629b28c8c673113a22d223ec75111a511ce239801d08f9460607d80a6a2f310b423a51758e7a19fa8b4c30322af20b41924a2583b2193a1c8c3910bca434c512514d8b3616e28a5c4f302e1451e39b8672a27b166c2de512b878a0e3a891c46d0b7944663b585d8a1fb1dac1b450f985f21c8a878c5990b7543ae23385bea1cf15fc32a50e386060f241a550e191a622dc36150db8e8619fc33e805b085e11d286bc2310061434e2cc85b8a1970c3419e50c188da1a0a4e1c83b122b48a440b4391824a1d2c46a87f30e96020403f88e903321f6448a8391138525f633086cc872302040418391060a25f285cc4f30c094276331867ca13710f42db509988ce19f284bc6650061422616683f8a10b1cbc3395083887a19ca83ec6650cc600c2836c59b0c0941ae0bc90698b42181a17ac6290ca10b9617282f4a0cb1bf437d80dd208e418e2c28650a0c31bf406e505da5d21012823c1f303de037281ec10303f140be16a8706a05704c40cc5027887a146a811c3bf0809406e3ec87ec9ffb0a243674ff78fea1dea7f8c6610cfd25f61dc897c9f9f1d447e74fb99f7223a27e7c8e9060a) (ReplayFast.packedGroup 6 0x17742f08dd0aaa71d0c39e85ceaaa30f245f8554f828e1742aa6c7af2811552e216867ca93348e492388db245252643b855498a8e551e9408500aa8b118ca8a55439fee066aaa0c6590d3e3f528e4d1c9284554fe3ad86df0f0154f612c8274aa771b6c3728e30a8471654a11553980620c74994c5a50e9140862d2814f2231367e73386111ca135f607993289abb4ba43b84ae395c636146c78d9f1ae235f46ae81310c22112481055378af2210aa9ac5470e4d54ce91d84069f273e4c92192e0aa630f146a0552f81a600c2a96c4630d0554ae0988f90aa4f15d4a93552991ba4932a93c46309a1549639b8326aa471d2c3a78c46aa431b7c9d3551f83860372a8ed23911b64932a8dc6d70e4554663a781312a2d4b1e1e292c692cb3b644b25517a3fa0caaa8ac23b0d09544e2ed85dd1bb9544611d867e93df3b644f7550f83ca0652a86c2cf0e45542e10a82cb053554263b08796aa0f044c0a1550583ca3682a81c2ef0e5154069798782a9fb1d34a7e54ff8e720c9aa7ec65b21c153ee1678708a9f31d543ac8bf4a9ef176c2ee8c2e9d3303b474c52e385664b8a949c1b925254b3e0dc92cea97f151ca5f47a78a6a1e9a44dc6a111351a663ad86989143111c450522181e648829d6c06327594eae29593aa869b03b41a643d785720f5a1b6c53706d9201e3a28806884b040c21254f5807e025a3cfc0630f3d3d3e2568f4ea7c706ec9f153b78a6e4eda9bdc6a126f54136073904ca7430b1c9d0428185720a02472c0f111c9237e07788de91af070446b43f78e960fdaa60c527298153ce0e794aaa95300f4a54543f8ece50faa78c69f23cd53be1698258a9db0f2492853bb81f64eea420c1c9108122fe07088be8243073c0904551859a154224cc2cb093153ae21685bca9d353944df54e78d2e1e72a72c08101063e4aa71c2cf01b9538632e90e082f305e4a6254df8ea21deaa6ec6210c99536ea1293dea9b30f7ca004807874e0eb4403443f81ee10faa6bc74706d55356210848ca9a703ec05447cd8a8e0b3c36487068f3b1f343ce54d18a9a07543c8863ca99f1d9c2d086330b9d533631990689a7b1aac3528d3ca9971aac3528e6ca34f1ab435386b11ce13d667ac84ad234d5326719844b1c0d531e34f86ad0d563792300cddd26da375a090c1210c01165e07a85968407012c10154c58b36181aa61c1cf02895306211850509c152fe36493b4a97b189c82343c7838a03dc1e354bb808e12cc338844ea1430fe485083f2a973046496a54b78cce13c436654b582220d440a94705841a0962381c70301b61c127fad0051d8209a47fa51e1856603cc38b91e0a9670154051444d8962142c02080e70a521084a2a885d2566215c439844d0bbe157a3d3c08100ca06ec3d3945491371d5c32c889b0ee1514634b9450a9631f144008228a95f049487854ad824a434aa55c603030515461ca8550a953064ca54479f8106082c3cf54a981c60252a53c7430b79516634a82b101de3a8c248800d00225162a52d3310e31528e1d783f28fbf224c3ef54a18fae224c30c549f840e092a34cc6df0d31525e03680690e861cf42ec5365875e060a76cced90c1e4c5294fc77124be0c9a8d4c4ab096e3d028d0c4170c9d45ae25f916a9e9f12e426191a09db33b642568f4ea1ab007c00a83b7293d20a610591c28cf320a433c4f4f9db201b47a791a6a0cf0adc94f4f4f9db2130ca4b8f4f0c9601b486a806900da056c8334f4f80da130c8d44ed99db201b40338f589df74d949264ed9a92e4c54325806d00d2019c7a784ab1db2057477d481b8ffe206a7a7c64b00d2019c76e815d1e013d1e7a7849f1e8d527e1dd813aa93b0ebc09d4eed9d9a0574776549b8eb2238ca04545b8ed2516aa4cc733064d525e2f491f90bda292aa4ac8252811469e25f84c3234d524e00f801529230ec4a47c3b5027541e63a1873d0ba93e468fe94089f0b3e1483c81911f213e160c9818d1f09448e2cc9122a91b1d543c0548b8cae19caa44c4f30d99521e1039458a90b0f149305483884e1382a40c76728e951fe41283249d5f51fc75781911dbd51fe0c9818d1d5951f63d788168f9b004400287cca8d701a4033946aa8f71edc42d8488902b205404a43778eca0ddc3ba547980da019c26a514f8606453aa3bc76328e94c5e98b82dca8e30354068806d00d251c431e547580da01a4a39c5990ba951c62d085d4a8df057476a546ba8d251ac760806900ce51b60aa8ed4a8d701a4a3480671de951a6a34815b02c23f2aa34cfe902ae40e284fd09f04a1519e10083b503f551961e4925128c7100ca30c8531201517e16b8272a8bb06b41d791b6a8b701ac03483e9062a0dbaa2cc2b123851e763ce9362a8af0a6c1d68294a8ab108424f8488a8a7081ca28c2bf26c5513e2db81409d33157c74c8872a89b012407a807aa897480c24354498a96121aa23c42d09f150063b487948c0318048db52e3870e50040b68003001e4b8aa00c7e9253a4c3c3e38281000a024a9f1c5f302e54c960e082c126494b8e15792e2a44706dc911532d80c206fc3ea52818b4610ec3a449a9a8021bb2050c7590ea64e548a2862905aa0284a1f89a91392323469383f11cfe178468c49a98ea61d649ca91450c5250fc1f48cc905aa26a41f68e7f0bc232ba73fc64d262a46e2050d395228a))) (q (ReplayFast.packedGroup 6 0x4a0c5e3506b8eae2fba543c5dd18ad0e6e1d6839b150e41ac5444e678e6e1af2543d303073602341d68a8702fe399c4f784ef212e435c289867d0e861d1439e82410355435e4f7909703161ca415290d70a45425e342867f08de425a981c39b075a13645da9497260550b63a8942d17554c0e6218c3f0e9a4c0aa4bc75117562ebca16d2830dca2eb2981d2830dca31021cdca87075e0ea4a4b839a95074c0c394439b950650b41cd530ba6161ca2a16ca87075a02340bf8e6728590e6e1d68a8715060ebc046817f1cce0e6cad895f90bc2177457655f98e9e136459a88d3116e576459755b19646176c57b54978af2525c3284e67875e399a1cdca87073615e432883a90316525ea4b906902fa07e2a4bc1030e513616110867e873702341d68a8702fe2a0c0c58e6707521d3c26c95b12bfe0e6c6c288d3116e57646c1439b875a2a1c54183a9011a05fc0c58e672bf257f4ad8960102621d3c0bf84ef011a16843b1906907361d243329497006211bc34296038442545ab00c5db1abd57fe6c585db1ac156c6afe83ad2bf256c48fc8bc0ab6304c43a795b0abfb0eb4543808d02fe2a0c0c58e670e9e1364afe95ff18b2234c45b95d918ad57fea7b85a10ec629b42e7542da4ba1d8c834817d02a650b2afecc5f0bb630c2afdc5dd0bc2355aafcc08d075a2a1c0bf8a830316399ca93c5dd0bc22e2a733c4630aea148c33e92d70e8a549c0368e66a1af11bc86b55f78b425092733c4630a4619f434287430e7a014c0d54a83950e55945414a8f81ae07e2541ce67075a2a3c1d783a915052a3e73383ad2bee41ac54755f78bca399c54383ad2bee0ebc26c94338e9e2a2c94186d70bb650caafbd06b0e9e2c645948b2b0ef6214c92e8abb03d25072af1c2f925e950ceaf48a849ccf2a1c1d694332bc6179473395f702622f645af954d03b20794af88bbe9ccf399cafbc3a916f9399eab2813124ba1d3cad88e66abc70eb454394330e9e13642f295e3248e234c91488b72beb04c4a048b652bb22d72af8c5790ca1578e26c95e30e9e4a0c36b95eba4ba57a45ca85db0e4215e45e055e3a4ba2f2aad8c77b0fea56c4a8755cfa48e48a446e88792b8f0cac19387390e6616cc3388770a8671d3ca198c77247223ecae38bf10752305caa895cf2ac5575e16b8244ab8f1d3c3bd88532b8e497463a55c78bc230ac2ba92f505ae571c1d48c16ab8f177462c865103b21022a19c4d92bc6575caf5874f09b24a0c923889d0dae57a41d495c7286557ae26c95eb2baf575c3a792830dae5794af7c74f0ef6214c36b872305ae102412281e52bdd50ce6388c310d4650caaebc3ff0e9e31a45f683c9247223ecab186d72bca575a9a7c2fb269d57be5f583c918bd578e26c95e32bd657bcaf855f3ab8e3072af8c74f2bce4a0aaf7c4d90e9e4a0c92386d7113a0ea4af48c092bdb1abca1955eb8752304aaf1c4d92bc61d3c941877b0dae214c39182d703be1022af3d5e70dca497463755e98aea1c82af3d25d18f557962bc8720abc71d3c26c95e198d2234c45b95d918c1577e3b08792ab731d7cad5c74d299f1a849734a87950e568ca675237a4520ca28fed1f918e92f1e6308c670cba234c3b088b70f261b5c35e4ba18eae56aa543c3ad150e2ebc54383ad17412e9e02980aa97432d045da875109b2234c45b95d917592a1e1d783ad17422a3cadc83ad174213645434a8d86060c92543c3af150e48dc5464ba1ab720eb45d38b492b4604c43a78ba1178e112c8fe88d5281221ec5af85b30b2650925d3d5b9174d577646988b72bb12e9e1d6874f11a622dc26c8ba7246e2f34aec8bc4a46f1d3c91b4ba791a622dc26c8ba72bb22e7aaedc5dd1cbd56e6aa595b8abb3197437286bca46f112c46a928310da1b5c91b55d7982648fc62a5237a46e1432aeac57f0e41574e8b4877aaa1b543414a55d180a60292adac3032b69573e12295cd8dae0b5c39155cb83ca57261e4923c9167236c45986bd0dae4d02ae3c6e5182955361e4954cab8b23548fe832710f6570e39c85b2ab830b5c20355bf8dca4a0aadec43b0cd556ee2a7864cab7313ecadbc53b0a8e1c82adac221064956ceaa584fa9fe73f847f9818f1ef156c60b49068aa6b1b943c148a18a7654d20bfc5a902fe181a2abc557114156be7fb8194ab5b14ec27d55ab8d421dc2ad4c3e92b4f1da43cb55a5a9fe16caaa8d55118ed568e219854309f556862a3870cab3f4b6c480559d997e0f2470c559b8c220f2493255999db227caacbc65b2581565616a8726a9b7536c2e855938ece1d22ac8c817064e0c0c644558f82d62bbaac6c08d236616dc2dc842d026600c2ac5c6ab0d5e30b2ac4c5010a76148aa75c08d006204eca75558783c22b7aac2c5eb0bda372aac1c0d907f556063988784aaff1aac3568deaaafb0dd41b2557b8e961d346335579815e193aabbced9141d55d676c8a0893af3b644eb49ff9db227faab9c0d902a555c60e683f8aadf049440b556d805a00740a0556b8aee0372ab0c0232ac155a60ec8404aacf168c01855658af21932ab1c75d07921e0aab0c0d50a01557e21d8500aabb1d8c2e7524382624f6a7d4d2431f514f6e3a893daa4bf205c92f924caab3151c1679558aa9710ecaa5550d85865432aadc21d041e19faaacc29b005e1402aabc6a52a7e54a6a9488fcaaab) (q (ReplayFast.packedGroup 6 0x19d64518674a6f311849bc567f88b616f2b19c60f2c6559f61df923cacf708bc11e8030acf30c0c3ae88b8acc31844b3056778eb24f363a693ccaceb4bbc2af56738c721e4ab38c0f30e2a0ad48e3566f85f6160c392566d83d248f23d9c7b31131423ea5692409187423c461566b860604bc19356698c1e4b12398c7310bf1599e0979516accb0f246705663a9da491454656618e9a4b12b2fc74d24711afe32d86beacbb1d449628733248147c68f88326acb718e424a85d0aad747fc9a445678ace55aab2cc8850d794c6e036931aacaf1a8c8f3565589be1432b29c12f2c5959461be91e8ac9f1ca413484d0ab2f1d34acb564d8ba617542a4863cac9717a46dc564981b21622b23c2cf06b159162d19592a4db136493644fd8a8a13f2b21c5a30e9159063a5951cac7f1364813563da83e19f2b1dc6db2ac51f0611087c0ac7304bc9205637a47223ec3c356358a8a13ea34dc8e111521a6ab19c6d70f2558c68da948cac5f1bec2b78720ac5b0c0c920562b8b2a46eab14c01b005e11d2b13c2410d0958962f38e1cac471d643ab8cc4ac43177c2f18dd2ac3f388c2f38dbaac3b336c2ed8cb0ac370c0c3ac8348ac334f7c8ed5615ac2a35aab0bc75718e153dea7b8c2f18ba176c62354f7ac2e53dc2f38c20ac2f30942f08c3cac2b179c6a956139982178465353dd810e023406080cf27b958463aa87590eae33bab07c6b1185158362cc9592ac17076491e431b86360c740185573a42613f4ab985d8ab135624290560991d221fc8dd5607824a4902b02c42d09f553fea7f85f8ac03496c3c055ffa4b6523258ec4df1639518ea318782abfb1b7c3528718aa1f1aa4a8e54eb8262543aa52c3bf048948ee91d8408a8ff1dc436f94a49bd337a435586b11bb137a673a86af1bd147068e088db0e6e51fa451c73311450e4e30892c482f30e4c0bc94eaabf31d447fb55f58a7656caaf9c46d0cf956de3868724aac3199433e54ebaac20ebcadb8501005e00b400e843929d549063a89240abdb1d34587530ba6161c82af5c12b03be5532af3c05101f2028aaf0c07b04f1576e2de95cf805a007409d55bf862a50da194d229113a0ca46268676aabb166c2db914d085a016423b55258cca08c433f543388da16daa16c7550eae3822a11c665046619fa93fc5eb163105e61c9817f02f2166c2db914d00b204ea938c0510a4536a60fc8650989b10f409285bc90a31fcc4284bc781de521a5d7c1250b712b8e0f2941c9167166c02d876180ae16f21c9cae307260eb45d7439b879209121c9c39b28460ea45e383ad2bc222cc571839b2b6e140421c843b189a1d4426c8da90dae49c43b083932a1149c69418e2d1ada389466183c924e136a6adb8da909b250b45da4bc795c622ccaf0839b2b6e30fc3a6876d09b2310493f8bc71b5149fe3a684d92b7e31227abc6e52bb249fc9d34c4d862a1d943a44b498ea24b9a459c39b284622cc571839b075a31345a486d71ead2d26adb8da891670e6ca11839b11662d2432648b395c622cc1cd943309b2549470b8e3f1c42184458e8e32aa6f0c541d3514f8792453aa92c75116be533e2f58e1ca8672b8c71591c98bd6386a5afc757299d22ce1cd8b5f15c6311c1cd84d9239231044599423187d22ce32e88b3174147261cd8ae3187630f4624861109b2310458ed5d924fe2efa1c9c3930e912b8e1cd8ae324262c7428084390ece173a6d4c501085a5584046879907d60fb406e857d0e4e03e42914c4d89fa2c763b393a496271d3c91c4b0fa3fe50c2571c39b16be0e6c5878ae309b231341d7874f163a47245894c4d875e2cda5ecc44b089236a25afc3ad16bd2df64168b7c961f2b8c1cd83ad28462d7c26c95f9075e50cc3a78b19165647245874b498a762d225dfc6e50eb61e025bec73306492b8e1cd942307522b8a5afd5b72a4a2d262bc84fc95c7062c626839b075a484c5a48bd92b6e140427e802d003a10e4216814316fa15e42ba8b5f15c52df6adb85010872484ca928b7d16bf04c45df81e52a9a50945af5525ab6e54dc27e450f8322143a626c39b284657841d68c4d07365574a9285792a6f1944adb85012bda54daa92c1310e9e1364a9292830dae1b94af48b8f0bb62ef2a92c74f09b2491c474922911625764ae786d72a4a1af2ae7d5e91cae176c6eb555dab9e57841d68c4d073655743a784d92506491c47486d7245222c4af595f4aabb484c73e95b70a0210e4aae55cf831657841d68c4d02620e6c26c95cf2be6151c280801d2a96576caf385792a6e1944af7c0f70145579e3a795eeabb7576c2bc95e6abe70e6c62681312bc2573ca1195f2ab9f1d3cae755f38e9e136439085792bb657be47488b12bb2177472b55e78c9a576aaf0c39b2bf1568654195a0989b0e6caf095f907521d3c26c88e910fe508c62692830dae1c842bc95e72bde57caaf6c01d087d57863a7839b09b25784afc9283248e1b5c44e95ed0bba57a4af28c24abf356dc27e55e18e9e0e6c26c95e111d221fc6269423aa9656dc2804c4d989a31a4a11956518a9578627f842d0876136433e874f2bc1571618187510f8156c64568862a6071d3cae24f5789b22eac5d98bad0cb62e847ab86bc87374c0c1cd5497914a2362981c767299a0e5c3cb502383b2408a96fc6590eae4b7a5e3c6d7178d435e17d8728978f) (ReplayFast.packedGroup 6 0x11c411082312e3e166c0d5880b92ca275c76c95771f5226c20d5d3f32db5008e1d790db2e4a008cb1386850cfa1d1439e866326de202ca5e87230e5215c4386971d019a034c12b836f029e06aaa5ec3af2e4a4dbcb7653c786d60da412b83f890170ed4b87822110161c8c39496f30ae21c3416983812d41202eb0f96130eba202a9b7c0230cfa1cf43a28685075e0be4174825b04ce5b8c17c82d7004619f433186850442589cacc936f028204440d393c70ca94dbe011867d075e436cb9296270d0a088433182d705f2566417d80a705d21cf4a5e936f2796192c2e7536f8e424dbc32654bd835a1954b9393c7a79641e29b7c6270e19008e90d974700464f1cafd872923b2436c9b7864b28494dbe01183af2e4a57ec39485710e461c3497680d724364dbc0d653c7abf6008c39485710e460ebcb9291d3076a0e0413b82d30e194ece307864ea6df46dc310973a8047008cafd921b075e0becb7593c72e8e4dba011c015004611d29b7c2e905f60be49b781ef07f252f433f87450e7a4f3c00b93b3208d52f6120825b04ce11d4014842b297a5b7ab75c2fb278e0ba4afd921b2e9a090423a802900465d1c9b7904703de4ece2b893b2a6df1954327936f035957ee1d797252bf65bb2b73c2570e1957eeb9f83af05f65cc49e382e905f6436cafd82412dce5baab64c1d507f157ee17482fb05f2486c86d867f0e8a1cf49e780592bf61c34a2096e70c0a5b22afdd54f2e965b22aa7c5890e41202ea7b95fb2c3e584cb31880b0c1e553ab9fd74f075e5d4433d91792e7e5bb2ba8c67f0cc25bb2ba7c2d705f25d341109598ae9b0be4174867f0e8a1cf433293cf04b2013c1c08274ae975b9c39086050a761622accd4f72bf6587c8a796128f5f25944eb8ed9141e265cacc83c92cc60c0c32187aeac3b040413b5613ac265872ba4c7450e7a5b8ab64c0d92d965b22ba3c05902815b9eb7387210a9a1c32b8bd7171b455d1606180d50b11590e3b5964283431884ba181a10c9d5d0e3109068ada7183c3c2550f87ea5b4ca36cf2b02ce42eaa34d4691dea51b47604f5789be3d5a5bac74b16ea543c5bd574198e21aa4618572188be16742de52c78e661e127d4c3c51f524b1c970827b02d2208c3678607236a1b5c3078786ae3f5c4cb8f970b041e5c82b9fd7131fe15cf6b798724ae470234b91573ba1b6181445095b2969f0f241e28b4eae730f141c65737add250d2b5ec3c117e948ee3a5923a82ef05dcb5e573585860a5aa1ac5a128695cce16182c90d9d5cc61d79725ae4a3fc2b97c2c3052559260629648addb5bb4b798722ae5b5bccb76572b80b619f2826c04120995ca61078298ae4f072c08c8152ae4b19848bc9712ae4710b40185703ae0634442f08d22ae071774b81572181b60a4ab8fc6610d9e1b4c37b970baa9613e221cc43909f1584eb0985e72e151ebe3d78324adb31e1492896d8aa471d44a91410d85720e1c086571d85aa1c32b8dc549090d5c663ae90e2ae2f35441e08cf6ae2b0f1420257138cc225f4369820f2df55c461869434ae1f4f2ca248724ae1b16a40bb970d2c6a182ab86c6050c0e13ec0bb920290172a3440590e282eb05d4303570b994a329c2ee8cb0addb1ca4b768722ae1300e41a6564bada6592ab83ccf71d1a383c72a84df27a55c161e28c7eae07179c68657019aea0f1469456ff86d604743a456fd818e03141fc53298ed64ca2b7dc6d30df20a4ab7ccb8b0bba2e1ab7bc311062600c2b74c3172dd15afe03580d32d7d4bb602a92ecadeb2e545e085db17655adeb5b8bdeade7031c064870cade318ac32856efad665882b76c5410b115bae3b584750856173ab74c31900615b9e29f85889b5f17942f58daeadcb1e043c3875b1a8e0f146cc564b9a120f3c6505159a2b2191c85d5621ac42592c71056e386ce0dac0e883f8adbb1dac2d283190e915b6e8d98031026616e2b0fd6dd2db6587ab70c787274e39343088e62adbf5094a80c76b0e8e0d9a1c7c3c52a020e3ab0ed61d199558562ee8c82abf757ec6af8d750bb63622afdd5fb2c295b766f88e3f0bb639aab6dc5e10bba3752b6cc75b19d95b5e02c847502820c3496956d599f60f3c64b56d387920f1464756d182a24462b67cd7f0c223622b66c83311f9045608a81170e915b2e06480d904015b268db81ac9f534b841e28fa8ad8f0c141818c86ad8b1984a8856c382361752967c20b259d5b061e29520ad7f01a406883f906c95af62d48606ad7718ac0a885d8ac2f1dc49269616aa5354a4a4656b9802a008c033806d08f6134aa8ec74d2a3913a628f884309d247eab5bc5ed172d5ad62f68c20ad6717942f68b86ad6317942f68db48cf319e419256af8baa4e6c2e756ad8eaa1d6467a56ab8d421aac63649319db224c2b54c0c7018a0feab53c64d0caa18b482356a598f21ab461756a38cb61af2b50c27726fa09c2b4fc6a31d095a7630794ecad370f242015699887a226ab4bc3e927295a162259684ad2b0f649ca56938c1e56eab48c8fd0f095a3ea308782ad1b0f24acf9562ad170f24b44d25b2a415a1e92d9562ad0b11246d54da588963692b41c3eb0dfa1e52b40c62d0f3136962248da4a0cb41943c956078af615a406e55738b324c1a442c88523754c1e18188a2821b043498344fd89fa55ca451d6070b7117ee35e88850bf5))))) (q (q (q (ReplayFast.packedGroup 6 0x71410057a380960502bd0c0fd0401514e72b8e250bba39c2457c68f28a6203445786b2af3f3a8c245979d801a5e6e00891c2a9bf20b4a6f5799af32362c0f08ae8af3307a40ef8b22a00712948015797885a58d2bcac6a10d394dae279860aa38318943034675a3821cbc33a51c1a3821dc298bc0eb262e01ca5cfc2d30e092e7602d936b048d2e668fc8ba5173217b45c24b99a3f22e945cf86a1173a5e445cc57938a4e1582bc8c59908ce16dabc7c1d320f15e3602d8246af075e0c5d2978b86fa203a9d1c37d047e4e8c33f5789826a16e2bc3c57f0c995e163078604af072e7c35086a9173a2e1411f868508ce2e662f28b9888771d0c303860b087658d2bc0c27b0da15dfe3b387930c665df62a284f8aef71d1c3a085d2aef32ecc2ef8bc0aeef17ac2f28ba8a7ff1b7c35293feaeeb1c64463c8c70ce55dceb2f88daaee30c0c3e0576fa36616dabb6c58f09da1482bb5c8a10dee1b32bb4c6f70d9d23fe1ee841c915322a447f576795ba0ecc545576585f21ca4391867f0d0a1504330870d2de60b4c139804f099601eabb1c5a50ba94b0ea9092c329e15d86079852b24ed3d4e1858f5307821fb43ec838caebf016cb91441b8c66106a917c75d245e4942baec41903f15d6e213852f00ca02140db87d7260a21a495c87c309c24be40b58098a69b03cc9a647a58846011c3d2528f838e4a3a991c05f26455d6628294baa8ab14d4a2a57578a525152baac08b0596037214bc52f084e122210ec297052608743665753837e0522a7dc6c929f55d4633086ceae9f1bd4391548fa91e2132ba5c6f50d9d52560758072889f21642274a47a92a23ea48dc76312e617ac52389732e9607a448d4a49a48a205a48dc989148e5d2cba7891b0ed61d9c4d58a7d2a9a29240988a30ae9f291cba5876714fa4c54307876b075e26ac4e694ed2e9b5184b8a574b8ec6279aba4c3c114955ae636484faa91f20e45254a4f82625022525c305071929263b1876b2ae626aa523ca47003e0054a4790d2948f25cc2f58763143725cc2ef8a3093e704c49204973a3f2292c4b98a49148e1a944eec757133f473c3b8497392e6267c3b591f9149651d42f28a1a92e701b403580671db227cc52784d513ba15d4139974912e608fc19c90d32d715d2611091f9149652963a595d2949f01ac033827713bb0be44ee91f905ae3b644f98a4b0e9601b4033931509aa183c38f9465149e1d9ca528794a6634cc43b852b1a56201caba2c30b07820d22b9fc6f512f95cee1798722a4430ad491043d783720f5aaacc6c92ab153d607294f4aaf71d44abd44db810a136aa02c0852809483e13e920eae63010c25584210ce216c422852798d2e49e4a28571f80b2486c09e570f809601eab83c67d2a4a507ab78c131102d11d602c8474addb18bc32856eb820a4b62915d22b102d5b8e0fb91f0ad6f41743b850618df64182afdc2c9272d47c61f183e101b9283e312865093af47c4b8a49b18c224942384c0c701921c223d7c3b90776008c3d783af0af20ed4394872105ae1b5cafd89d72aea3b6450789b10eaa0f14a3155fb80461ebc2bc872905f62a0c39093f92bf6189c2a386510352147aafdd0472de203723d7c023142254941d783b52dde11b450086850cfa08843a187450e7a16f409995b3006201a406880d307f252f43d755b3810e0234290559981120234305557794da4f2c28d554f829e41e2a97c14f0baa5c6c2e95529829e0daaa5ec36904ba0dba971d6e926513ea63a390fc963b0b4c3914a1188de589a011c3bb0045029e07a80a69403198c22f867c93eb0f14203480b81ca4b8a0d5c6850cfe198c23a41a38d523002011c023132e068ca9289f50e461ca42b881ab0cfa1d0c33186610b7a1c3409980cd2a5d06ae4fa81a30e5215c43918023132e549422f81ab0e1a033406996da835727d40d187290ae21c8c01183af2a4a1984b7d81ab0b365c2a0d5c02308be265c4fa81a30e5215c439183b5075e549433096fb0cfe5c2c0d58221101527d6011899703460ebca9296ed0e461ca433096fb2e8a56324cbc4712c4d25962f585ed13e9068e1d78fa92e6a25940d189698cca08c412a8317043d068e1d782f905d22594a5e8023132e11c422f8fa92aee049409985b52406512cad981a70346193c305860f12d200c4034876b0ba925a64b48a7f0bda28424b4c96914de285c51f8b1d14ed25a6500954f0dca2efca9488fb0d5220944da881712d1553e2f689fc940317b450054bd8d0a19f412d82672e91265e4b283af1f525cd417482fb004652f4238845f05d20be406780d501b25ba41fc899701aa117c23880cf2dd2480c3b5814f21fa543e130836ea6df0d9412d867f16eb1d1439e8368932f19941188255043d259601189650cfa1d0c2db4965a6de09a4133954f0482008c1d7825b0462088417c83f51f520b5c22f867b2aee04cc2da81a70346480c18f864f2b661d24307860b0b962594aba97070062543c4f54965ad6e2dd4018896513ae3b64b31899696eb2dd4a328926aaef434c011554fa6de08c41208fa905d20bec011954f0cfa1d0c33185bd0266480ca5e554fa6de088417c87af046209047d482e905f6008c22f96db019e52f6386954ea6df0ba417d82f900461a1433f84710cca09641c0807b04e93ea617c8023075e198433e867f08be) (q (ReplayFast.packedGroup 6 0x1df403280cb018201f4787849b052e217443092b30fc6211495b816d07a6038c0c583ff03f23bba787c4ab21e62832270c0891dc206dc0468f13084e14bc01480170be6187c446888b2566219c24484e10936128428184771e1d3e3e046808b0da53b6e9f880cd004e0964067808b0d721c3476d8f8f2fea1a544d28a73079e2712bfacf090d763c5a7c7cf1b0d763cfa76dc0cd004e09640468f3b1db63c4c7c78343134949e643292789e930ecc1d489369e730eb44a84eb7870e3ce2304d7f523f2021c75b808d1e922974351869f141a29ec7a686091fd629dc7a88f4109a214242ba8a169ea302340438f510aea147a7a8c029002e285c23d84df27e628fa7a6c57f09a9182606780cb011a02249c180891dd202343048f4d147d3c467a8868f1e215fd68fc8a6eafe729b49e5851eafe300bc016831ea94f11b4a5390c0af6f00b42d386238c165edc30244eb89d6188c30257ef8116023405842338cca08cc86057ed8c664d02b47c3c52d1e5c52094c30902520c9aa47c3c5291e5c52bf5d6ab18c21a9463257e9838e43f2471c75911c62a32bf3d1ff29e15f9617792f4afc707d43275289a51219cab75d395228a45449e883e107c65baabf0d1e3052d21ae2958e988a331464435481581ce0a5c2838814afbf096413757dd8cb23f52bedc5071d315f660988af4afaf41848a256b78eb25adabeac63927495f4e6e595131b615f463138e7eaf9f2c2c0978aacaf9b38ac71d869f1c655f2e37e8722a7f708849fd57c98d4a1aac71257c79c521a8471857b58bba2c22bd4c2e904ae09daafdd44f0e41539e2c18728a4e703cc93945fb89be17eaa6ac75d079e49baa58c74d25cd52761e08244a9230454018546f8e9a47faa30c60b29861812908c01b242102ae02880aaa8b303f40fd52e3a5c600c2a27c54d2bf54abe3b3863b0f2d49f61c08270a303168421c4eff81d63bfa8b6c307064d3bfe07780f31dfd459632281eca2ab017c07582af0fa545063558b24a2431844a4640a78092029a863c053230142fe2cc90d30b6e016490547b38b2a196c225867309be1eca7bfd0d300b216da766c3cf06160e2a3cfc79f1d9a3dfa85ec113022e181a846c5790a351e7e0c98f7e866704040e981e7009a09a41358333023242349cc853f005a172c03d8069004a037408e811b021600ac264849b23a601bc11087490f3e44840b18fd71fea402c80a900d1ff206e4210869528b2123429b8863202e4a14167906720011e7e8628fe9215642f485a90bf008a10842d88695091a217443188570f3e224422890af0cda0b3c863853707a21ae433550c3a2aa1a5487f508d883a192c1da91ec8667040403d84c90936474c034939b067e497442390f1062e0ccc20e908d2186058c80a50c3a18644ee0b1900aa187448486186952273058c7fc50c38936430c4319285227643ec2009138a2770af412751399b3244de2f28d6ea243058c80750c3891a535414b841f22c20234018508da18a42ac85e90bb217e0af434a824f210f4abca6a433383a6040432591ed076a08020f3c04d0222474c12f826b03ce4e6c42395010666513a0f3c101009a01ec264826b04be09a48e9946103cd1e9e34a82bd24f9079e24d811100d25b7cb9381530196035c0d790c3210e079c86290af215642f485f869528aa4abc83341e78ef2079c8a1916f22ce442c84980ef05621e9a0f3d0872dbe079c83f90ff220643ec88080ef05661e9a0f3c1e722aa450489b5087841e00c42d1944f046e0eac14941e783ce0eaca4e41e7883a079c8438695211a44841c386431a1233fc352857f1a0d421e8ad93950c86360a0f3c2bd0802421c89c913b03ce1e9a8adcd9b1a060f3c64e51418a6a5162861d0c3221245f48b6915b22ca1a54a6a8863103e4e448a0546182225b7c9d454458a6e539a9bbc0e100e549e60d980f10fad495638187070a9a1e5a8d2c2cf05351e068d883c124a91cc630891b510fe1cc43c0511d888e19ca88ad461283941dea22864c9fdf1aac5874fed86ea10727c7cf8f222a1a3488e4f8f8d2a1a3c8d24f839f0606440c68f8e9f073e0c0c990769fbb3f747b74fd39fa63d8a7f1c9bb026225727edcfdb031e3fb27eecfef031e3f727e9cfd3031e3f8a7bfcf8b031a3dfa769c49f0842082c29b92789d9b06448394ec9a6621c723c7c03f296253d21b0c3b507660d822aac16728dd0d86bd4949106c205740b384151da90d86a488ec92f520ffc31f87f90aaa0764bd490d30c9e0164766841d07620ea40ea813b00565ed413b811505a20d843c783fc9d9b3b3486980591d920ce409d802b2f1a119c5424ecd9d9217b48fc8a928ff3059c0ae8ed28aab15543e3c1671d99155607193770aaa1f1c05c87f903d93b360ae8eccaf8b045409d5491a1a6044402c94908437086c1494f4d9e9a17cc7a457c38a8a511abe0c2af05b55efe2188476af7b086c3e757bbaaba182a764c1d921a6193c02c818b2f520ea4a6183b1031e062c09d811102ce057476456058a765812bd8c0192f615ee6185838c96df2d2c40b8b6eaf6f073c0c057b58cf65e32939c2b524e54a9e10492a6af673d9c7b091171ec95ec60168476a71b3dac7ad8f5d1ec64e347b257af805e00b418f92d2af5b05547b457ab81060abc93b57a983b2474c32a57a7963607a457057a581fa) (ReplayFast.packedGroup 6 0x29ec5068f4d040206b47c6891e8c1726b43af80cd019618241d583ff07e6009c12c93f1006e01bc046808904ea4f4c11f8a5d0e9a19649b48a3f119a164c305493f819a18240138259006e01bc537837d04ea08dc4a14609a3f225448fc8609076627aa304d1f9131a1d44043808b0c1224fc1d682ef134a274249fd1f912a118268fc895123f229ec49f83ff0c120e161c281e6934b4fec155493f806e47e4037893f1e92005c012813b0196054c060838103f251a249fc03723f226b4065802502a603347a489eb070224fc1d789d107e60f0485d815b20b524fe1c089eb135a032c0128153127e0ebc0d389d10782416c0ab900a927f032c06694a2924f0f3c8454917878a0f244ca4903a12a1a5484048cf860a275a3efc1df02563f9a343c68f0d2a5a3c0ad905e8123017c046808700fa022c04490f721023e6c888904b221e437c10480e1006a043c2578427256100de048925d006d0f4e9ee833388c656ca01bc0370666079c4a8433381220ccc1bb82ed12a10cce01b809124ba0ccc1c2d25d14de5fbc53b80cf019a0304012801701121c1c17f8a7b076e54441d6823b0d4e1b644c689d10d0a28341dd846308ce10ec48f8143146628fc098816b1fc102460488037019a009c12c838507a63d2434386bf1286249c49589a5125d1a1e01b80c1019a0f4c0488f49075e0eac1c2802704b2032c0438025002e022409d81f90d0e278448b8eaf03be3af2343c08701121f7c34a86871d891f7e04380891d7e1a1e757890487a700dc04883852fde033c06680cb07665444177873d0e0e0eb41f9879507a6233c4f04385870a0ecca88826d0e7a0eb43ef4385819a009c12c826904da0e149d183ab135a274453786bf126e1a1c4f5438585ae3d2433f87450e7a0e143efc775019a032c1f9802704b226b44f589d114de1a1e1e090c2870b0334065808b01120e9c1df83fb23d227ac4c6827f8ea2091213ecf851fb9024601b81e712a243cc34380372fde0234043807d011602247a48385127e240c4d68a7713d63ce49f889d10fbe0f047728f1b1d6a3cec7928ed704fa09fc072852f084e06dc087975b0fa64a4426f929d012205ba4d2c7df07821a54786493f806e0e147a4893f13c243cc1e9493fa1e600dc1c297ef019e033438683d30e46233a1e9c0cd006e5fbc067870d004e09641e98f10919f0334067870d14d229cc4d28a650db60f2479f47df8116022478e8eb71dd10f4e34a83d2870b47e4066802704b23d244d68a6f13d6022c04487df070a0f044e883a70e8a19fa3efc221047e57144c641e7810e022ca064037819a005c013803703ce47e44d68a6f04b2233c49f8f4913d60e141e089d107560eb43ef4385810e022c1c290c2927f0334065893f07e60ecc35f493f802e009c1d5893f075a091a49fc3ab075249f2467d1f914ba29bc34f833314f51f7e123927c8d7f0334065893707e51a1e06680cb0f5517d67b086711ed9079e92e8a5d03ce17d453d44e186664d2a0ffc5df1465079e01b81ff14fe022c04484e107fe1a1ca9b89d1078a079c348c3b712a1079e0448087002e009c348826b04be091c134836507761ca448f91f503ce3e02348c0870116254417782aa8d0f0ffc06680cb1e720fe2270d06f13d507fe92e868714f607fc199c2ef12a107fe92e868714f607fc27087690f2e021c045895105561ca412f833306c91386043808b09c11a1e92e860994ba17d634f8a6e89c309b41c2c26b27dd07fe92e8a6f07be032c0438025002e022c52e89eb0d461a7c5068a7b12a20bbc15583b7269609ac4c683bb149a5e8448f813b03d204ac7f440e3811602240ff40378116022401b84e101c607fe1f4953681c7138401b86090116038c34886950d1a1a1c92e8a5d13a21d34351869f141a29ec7a68feb14ee17d41c281ff0d7e3c220ffc0cb0182021c0458089071225441d982ef05560edc110898d077607fc48f92471d5e48da35fc77d067e02340458f1f1e363c8c297835f0f223b44790810f036e17cc30f87df2ea517d6046808701123ab47758f5112a23b9cbf28509142d0e163a6808d01160e1c1c28f1f0d7e22d445c85f527d228fa270c03701c6138401b8609002e009c348868d0d0e294c34f925d14f6233c17c8375076624fc13c48cf94fe27443a680cf019a032c0468029002e022c04483f913d60f1478d8f3b1dca3cfc9d383890e1a23ec7c788cf0e8617d451f93f326d628cc23d8a1708963cda270c3ad09c1294e92e8a5c89c300dc0b6d25d12a1038e92e8a6e806f18240b683d30d2a00dc0718a6509c20eb44a144e1819a032c1fe8eda81c7023404586d0806f29cc4d2875d019a009c12c80cf01960234043807d0116022436b870d0d723e3c01b87450a5e1eac7a483a713c227141e4968f1d6a3b9478d81b101c60adc41443d3819a009c12c80cf0196022c0448f091dc20f4c3868f8f0e8a1eac7868f49074e0e1c4d78995079227521e9c0cd004e09640468f1301165fd478b868d0da229920b6c0cd004e0964046808b0efa05b41e98f091e265fd478b852f084e1a3415d86f314a6299445d9373256629a4356848a82db05b41e9c69521e629ba0b6c0cd004e0964065802502da054c767416d819a009c12c877d09c23c543c8808b1e1202247708f0d070e0ae40db810f011a3c4c29780871d62))) (q (ReplayFast.packedGroup 6 0x56c82b92a120a51fe63e390a68f4b00ec3d287f9144225260af8948944303a403987bd103e056c82188df20891fe60b390a48f4b00ec3d287f901d201cc3de881f02b6413c46f90508ff3057c81a47a584121fe44a487a5128a41c23edca211dda1f6c7938a271df11f6e10487f91dbe3b2c3d2c08500c2043c91187db0f491fe63fc8a2781de01c2510cef102ba3b4250ac02f043219fc23d4a13a99239c24efc5290c8e12942b149d78c5a4e924e0c05b08f526f6282979293770afc99c49a5839a048a4c3d2ef0ac125e6216847885770aec968496f960e04bc554496d825e04b4557496b878a0f246434949a06e40c44a2c0eb00e1250e08f8180927f0404b87493d82ca3aba49dc3c92e09248e6668d2b078235da48cd733122f1be4391491381fe013c03d491184623fc2487c1312b864902483c1e524c52416262867c812310f487840378e960912011c0370122008c4878023006e0edc4a486a51285079e3a581df2b5d008e01183b9004602441dd892280474f6448b8023076e241a011c0231222079c48b89130756023404483b7120a5e0c4a2893d125605ac0ef84df20f5244e1d580370e96023404593730da2244c36b8755076249bc01b89190d4227041e289de923327141e289e0922f079c048803712f21a844bf41e7922202440118025002e5fbc48b813b03cd245ebf78911076e24f448b83b71209245e1d58023011a0224bc189451256137c0b5907b03be241e1d8892e83cf25bc483896b1306137c0f346098aea1822488c08d010e147c01b93f90aea25920f3c08d010e02249de81e720f6064c7c34091812200dc19089110046245c1d78087011206b409285eb0bda24649ed89bc9233439c9ed89b4922f009400b84e092230c8400b8025028224440118087011206b44b680370e961a4491c88d52482491c46d887b060a48a4ae389bb075a24ea489c03714e61a845314911806e008c1908017004a0504bf78087011206b44b6874b122e244c2f28910922f1794514491383ce3df4bf780cf019a021c04486bb11aa3fcc920924710f61ce4182830324520cac11086850e1a10f42d989bb01c626720f3c08d010e02249de8fde812300dc04886a503ce179451346918bca28820f3c321004a005c0f384e0866711b4ad941e7806e02443528023010e02240d68125075e490418289c481230c8401b8025002e24642f68a0521a64efc09d846707761a42011c0370046079c4898091066617b450240918046244c0f38037011a021c52c86af140a245c0488a2e92331794517491383ce00dc35586b10d4a244c4fc89172012288248bc5e5006d244e19989fc83cf008c4d2803703ce243e4c386a512fd079e0118037019603040f381f9121e0eec4a486b1024a1a4449a812f21d624ea487c02303ce032c06081f9121e490418283af127d243e01b802327b2243c48b8913142a1a945094913afde00dc26f8912922f00dc51e86a51475243ebf781e7006e008c487891394ea1a94532490f806e008c48785e50bda28bcbc88a04921f00dc0ec86a5121e48ec4f0490f806e1d2c38988d3248222dc73341e7922e07d448981e7002e00944d2813b004600dc4b690eb12321ac4095890e923304ac48c41e7802e00944d2891703ea04ec9ec94070832023480897ef03ce251449e84df1731244e00b8025134a245c0fa813b00464f640448913147a246409594071fae05ac1d4893e9227245c0fa93d903b200dc3558913147204acafc9263075227024d6c75524dd245e06580c128cd008e06580c128ce076401b80cb018226b40fc802305ae0eec91d892e8047008c9a58037122e17b44fc49ad87520ecc49b82f9002e269401180270766091c060934b00f60dd413c402380460ecc1d48937135a0be4bf789c9819e03343868722935b50bc32584190e51008e06580c103f2008c1dd81d9135a21344979411080926b63d680368047032c06081f92fde4fe44d280370eda033c011857f2615269606580c107624d6249fc03713821aac4e44917806e1abc35089fc92073fdc9314691806e2524355894083ff4454a764037a3f24fd48fc8037123e0eec4a84037a3f200dc52681e1019603040c581fb03fe1a440c58025002e02244c6813b02563f420ffca4d0316009400b816b13a20eac09d90d303fd1a1e21e93be8c17137cb2c85f68c13023404384630a3900de8fc803689c304ec869438587be4e520b6c74d250502462308520806f033c0668a6f012200dc53d869f14ba5fbc53b87070db245147a4816c86731d4492d416d94fe26b406680cb13d60fec1e495631d4a496a01bc091135a00dc0148017004e0094a25808d011605b4bf78feb0da2297453f934b0dae1d3417c968713d505b69fc8a170afe26b40449743147e29bc06780cd0196023453b934b09be0be44f5915114fe0fec38683c90dca465a048c0370052005c0138025289613845378a7b0d3e29744a883b3070900de3048037076e05b201bc60907560334065802704b202441f9803713a226bc4e2837d23d2275448b90c2806f182404880372f1627aa048c3ab281d00de066802704b218241d593f1006e032c060808907fe0fcc49f978b135a0c2c1e0875f1206182c19c80910d0e1a5453f905f02b643249ca82008673182401b806f019603040438089047e0ce452e869f0d46) (q (ReplayFast.packedGroup 6 0x3ddc1648f6701e61c5c772820b056e3db47b085f5008e0b7440d82289f0b22bc07e807b003a51223ffc8050ffe08a2457c8af1efb013c7bb80fd00f6474c2638f73001a3dba457cf771ec63de47b68f7d096e3b944574f7d9eee1c4c78c48af9ec217d445747dd8a9603f4033808b28520b3c7b580dd223e0af40e18f5b1eba0d0c91187dd250a527c79b47d180461a543478f6f263a3de2128c38702e500260de80610686002495b87d12596003c12840098012002c84f4d7d8e2a35f27a8cf5b06be3daa7a6c1531eb512060df81bb036a3d6c7ae84811ebd3d0e29593209dd33dcc39d81011dd13cee35c829a9e731a3c7bb4f379dca3d82799c06701fe03720d9c1b30566225a794c2b1056e3d9c99f8f649e4f4b4c9554f259ed20d5c7ad4f23894e3dda790c48b1e3f1a547bb4f1d894a3c6e01c8f1381da01ca006c02301fa1294033852900ca3c6c00684271ee23c7478985471e3e1a547b182d301ba06bc0e481c71eea3dac32091e11e313c7e2528529091d3c6e78d8f1d9ef20db478c4f1b894a14a42448f13804603f425280670a52218c959928510e63c6c78b8f671e263c5278dd2b310e61294294854d1eea190478a8f199ece3c5e1368f689e2b03cc38b85629e2719047ba81c901ba0ab416782d31eca3d8c105869526c53c461b68f769e1f0b3c2a386c909f600bca2b4f0d86ae3da2784c537091d3c1e3468f6d0bea128494395b10d653c161a98f689053020c4144efd8d2e14dc95992cb09163be600894509deb03cc15f84a928893bc628996049dd7008c7bb4ee99ebe059c75549bb8562470ca43820b1ec215462a88f6480031a3c00089ba9dcf150c03692b51eca082c8974ee584d63da2770cf5b1d7317247ba4e9da9723da2000c00100164a2a456c0850a4e4ce235ace9d26c50db677092210d1a129c15a871501e614a40328e931dca122c43192b3115a224443986b30d6a0db437885632cbe23a447d88b11d724adc1e6861324c13b9638a82b501e61a34253852900ca00342478863256622b44488873256e1ad43788563079a184c9324ee18d1a129c294881d2566123a768cf67056a03cc25494451ec63b4476dc25d1ed13b467bb868d2e123d82255c4ab1eed3b3e0d78ecf1ebe4ea408c8f5d037606e47ba8f6b08224bc406396a907e618a41d781fc9d9f06c4b938f5c9d8b51447b74ebf81ba41849d2853f0e4d3ace17d8729020209e26d7d6210b8f17b46d740439d66010c0ea81c723f2171c2bf86529d67010c169854b14da121c017843704b21b4c1f8870c8b8f010c06582d30a9601ac24985c707e21c3475987430b42169436985d71d6e09540184eb78aea3ad6232807709ad3ace02181d5144e171a5c1c7830eaa5b822e3c04303aa07442e3876717063ac62cc85d2970728bc5c14eaf9c56177c72e4ead8bca4722733cd290bbe34e2644cba1292e298a5c1c4931706098c8ea8728970753bc015801b028201ac06280cb0086152c2e391f1070207440e394688b8f152c16994ef0432010c0e681d50e1a1b4c2e3857520d2175a2e3c04329de08642a582d30e1a1b4c015801b03a2071c394826105f2098c1fa83ab075e171c0a1946896e754c46c94b4f969e2d445b3889b2e2d2d9e8ad8d49078233ba5a8cce71b2a0f046a14b4fac962a0444d8a899512326c1e78d0095130f241e28c889503456c1e483c5191529de53b8b5116ce0f3c5c14a77969e2d941e08b7294eb29a449185df0bca39aa3d2c70504f1010e3d28a6d008640242cc85c70bae464c8a686350c0e131c19b81c3039628f62aa8ef502be40e21b8c5552175010e169804306e2006c12c837302a20c3487e437185a61e94219854b255e1c3436280430756032c03596f706e253bc382802b147a0ee409e833c94e7592cb8b4a69ac9629a41e2896b07925852534d6d50bba299664c83cf19fd298e32c979494b335dc6c585dd1b45294e5ef8bc30bba2ed251ec7a514da010c8fc8261269628be1db85c4942b057c0b281671f910dc621980cb2dee0544b88973721fa4ca42e0918106e20ee4ab281fd030e075a2e3ca6d201216642eb9193229a18d423490bd02ea04ea021c7a514da10cc065806b0086074c31a85c10b8e175c2ba92f504c2098c26b8465145228ba021c7a50a960b4c53691f9018a010c9a592f50bae46040ba8a2729de1c1400d80a5142928ee6ba8ae70262306a51cc1312c59285615585c5aeee5de2021c26100860544bbd90fc8087098c3d2854b14da1c7c26b826104b60b4c957870d0d8a06bca77801b0056085c50a85030a2e126c0a080430b8a21ae2e687488087010c760815f1f95010e0218fa5224a449c78c803d0c8221aa021c1651e623cac7828ed51d663ccc15c804300c2039c295920c945f49a4a774a29add243f2513c15114431dac2e9494992922a240978a80929304ac0968b40928b1e7c7f447f988021e7c80247db8fb640942848f728fb7142c2828f708f4b0b4c2a5870f255e1c3435c86d30e861d1439e84370432121c12c849b067e054487e94bd04c2099439491d90ba607240e787a50fb61fe48548f07007628823fcc0470ff23c7c7948a271df91fe63fc894921651fe607480730f6e4b340ad9059254241523edd0ed1e8628a486847a58fb61e943fc8a292162251485b4a29807203a403987b7259a) (ReplayFast.packedGroup 6 0x103e2958ee885e3007c012800901be144406e85411ee50a7608c8f5d04563d8c00f802500123de414e80df0a2203747b9853d0a7e14ec7b78f751ee217cc17843958d72515c7b242f1a7723e3446b429d9ef204647ae81b904563d8c0318081016e0a543e992b7111e4acc14e8f6f0d2e0adebcd8490853b04647ae81b9005a007c01280090b923dd43bf88d7275617c42f98f731ee24f2c2b385d6852b046c08c85390a6e3dd490b8f6e84573c3401582588293139c1c18f3a816f00ac15680b704b202dc7738f67056608aa05ec149240e0a5a05bcf63057a0adc7b58f65072a3d8c1588f670012009415680b7057a3dac00f80dd056e3d9415f8f7900560a6c3e786c705e25b741f940b79ec60adc7b282b11ece0af47b582bf1ef20ab40158009016e02f41fe928f07f20a6c18c8f5f081e1b1cb7f83632f5a3d6a05ec2bf1ef2151c7b8854b1ede109c2a68f75003e222c7b982b71eca0af47b580bd02160e0c1d18f5d27c61f949598f231e4102de15f8f790a8e3dc42a58f6f084e15347ba801f11163dcc15b8f6505623d9c15e8f6b017a02e405b80b3055a042c015877d0dfe0a5414d829d07060e8c7b08f5d040e17cc9f187e50fd61e8444980390c363aac32285f491170afc7bc80090a823ca2424c7930e7a1b323ffc5470d8a4ed23edc05f0a56183c28880092632059c74e8f691ebe3d741aa841125aa0204016810b25e2031c08196a907e63d9c3be83832756222c44787e30fa645549f182b51eca3dc4a5f8f788d27070476783551ed5184e0da8f42891f1a3c15f9363101a21dc4248612849f14b416092b681370b2496c40099f0e3aac004849b049e3dcc062807b009e3db42598f768013093c7b980090a563dd40e98f5b039200360ae8f5e801300347af80091ed607440ae8f5a8013093c7b98511091e002404d8f5a80131a4c7b1824f1ee6144400481af057a4d7a004c24f1ee614443498f63010202cc7ae81cb039a3d6c0048f6a801b093c7b98511091e1a4c7b181af001a070c0e38eab1eba3dac04082bd2671144607680f10a2117d63ee8f5e891f123c7b7824f1ee61a4c7b180d901ae3e1c75587dd1ebe1ffc2638f771eda1a3c3238f790bea123c7b7824f1ee61a4c7b18063035e1f6c46887d3112e223c437855f0a06175c2f886350c323dd2468c48f1ede10cc3498f63057a0adc7b58f65039a0754a5f47db849e3dcc3498f6300c606bc06b8f710fb6108c2af887310e221bc42c8867112e5d6427182b705623d8435c8f651ece083c14e82948fff123c7b780d9018a121c00e807a8beb020c04280811eca3dc47ae86c9039a4abc386448f8d263d8c2478f5b03a23dac15e824f1ee607147af80f10bea3aac25485290f3a1a5c7bc824f1ee6123c7ad81c51ebe03c429481cb1eba02040d786931ec6018c0e88f6b057a225c43781d31eea19142fa8eab0952157c2818f430e1e1f4c44780d901ae1c2c3be861b0be217cc7b89323288e00ec7b645f58d263d8c031824f1ee6123c7ad81c51ebe03c429481cb1eba02040d781d11ed60af495b92b3018a17d403d804f1eda12747e145f5849e3dcc294848f1eb6072c7ae8081035e1a4c7b18063038a3d7c07881d11ed60af43e9888f256e4acc0e98f7501b2035c24d8f430e1e4eac9db877d0e163de204dc09b178e3de2247c24f1ee61ffc7af80f10a521a4c7b18063035e23447b581cd1eba020478285f5256e4acc791848e8beb1a4c7b182b11ece1ffc7af815b0be93c163498f1f1ec523461278f730ffe3d7c29480f10d263d8c15e8f1f00111ffe1278f730a521a4c7b1800d0386071c7558f5d1ed603b4468424f849e3d9c7c385f59e2e3aaa127cf771f0e3aac3ee8f5f0d263d8c0d782b101de17d424d84c909963dbc7b6869508425e7c898824e8beb03143498f6305623ddc7c38eab23a601ec9be85f5003a00cc7b082070ffe1a548ea8f6e8fff1ffc9b147fd8e3e163a3e8c2bf0001093e05e86931ec61a5429a824f1eea074c0ea8f5b06863daa3e6c29b0a020e0c87241b3898206ca349cf871ef91a2607780eb0a233d7c3ee8eaa88530ad43e8422b9e0a3daa0d9c52b2645026e7c38eab035e036406b8e930fba3d7c0ae8f5b1ed2072c132826d04d63d747b18f771ece3d840408063057a081c20080ef0366470c04d97ab260a1ff440c86930d120d047b2886711be1c3c38b869f2482235438387cd119a08ac43686b91ee210a4023851109c52f1e0e28f5f1ed2059c75581cb1eba02040e98f75035e14e47bb826504da09ac7b18f671ec21a3c5e34f8d911e21827c3d319038a3e160b38f5e9efb1e9c7554ee784c23da23e8c71305bd1bc6036802301ba4ad415682d1058e3d947b18f6704161f449b180eb101a21241e886bb1dce3dc2309c2bf0a4a152429e85430de23dd47b98f71098203b445686130ac53c1e0769322915f040c88f481b9eda108478347dd801a1e9e1328f68896f1c5c4de400d915e3d8c7bb802301fa019c7be8f6d096e00347b985410fba3dbc210881b1eca50a41678f6b0dd2447c7ba8f5b0a6a0d0c3d3481b9ec63ddc3ee8f6f0d2a3df47b684b7210e419a3eec00d1ee613247c2400d9efa22bc7b18f77004603f4033800d1ede152c3ee8f651036037488f81c703863d6c7b58f5d271a0d0c47386b90efa1c3240dc8af1ec6)))) (q (q (ReplayFast.packedGroup 6 0x1a2405680db010202dc085802d100a4b2c95c87e3256e0a1c0b9852f0d7206b20a4c22b100a03a40a48f67058a3d8c1618f6504163b1407481491ece0b147b181191eba0b1c7b582c31eca0e1c08d83a70dae485c7538f751eee1dfc3478d48845704647ae80e902923d9c1638f6b05863d941c382c51ec6082c05680db016e042c01692b90fc60a1c0b986b90d7606b62f885011ee105260a48f63035a3aac02f81191eba03a41688f6b05963d9434480ad018e020405b810b00120a543ea9293103e062c115816707fe07e47af422b8d1210a47bb41ad82323d7407481491ec60b447b582cb1eca0e1c7b587dd1ebe100434492a704be3d820a4c689015a04647ae808102923dd429c81ad1d563ce434494871e6d06b605681ad03bb130c7bb41ad8fa23dda0a4c29500c61a2405680e902323d7404080b70faa207c94281491ed606b475587dd1ebe237c3898f76835b02b403181191eba020405b92b70b923dbc2568efc82930b347b2820b28a2222a056c0e9018e04647ae80b7003e009405681bb036206e47ba8f5f1ed602fc3ee82d11ef23aac7b185c91ede12b4a2240e982323d740ee8f6f01d206ec75c40e9804a007c00480e901ba06b47af873b02923de44578f670a5a037c1288f6b04563d8c08c8f5d01020a744dd41ad82923de414a81191eba06c414e81ad1ee205247bc8025003e002407480dd01be08ac7b18063010202dc085802d00561f4c3ea929d11220a6c41486f31eca1ae43e6429d82923de41158f391ec50a6e08c8f5d036208ac7b181491ef21df479c822b1ec6018c08c8f5d010202dc012801f001203a406e80df0fa64a740ee8f6f035a3dc41288f6b023a046c085802d11f220a419f8f6507fa0e0c0b985f10a021b2c43541dd82923de4012801f001203a406e80df04563d8c08c8f5d010202dc34b853705363d7c0d88ea3056d06b60a48f79004a007c00480e901ba037c1158f6302323d7405b8533035a3dbc34b829b1ebe06c40ee429b81be1f7439d84a5288a3aaa0d6c29b0efa05247bc8533004a007c00480e901ba037c1158f6300c604647ae8081023602dc90b8f75037606b214dc1491ef214cc012801f001203a406e80df04a23dac1158f6300c604647ae8081023602dc085829b1ede053c90b83fd1eea0e0c0dd929527c50a6e0a48f7904563d8c34b829a829300241288f6b0292053c3d5429b804a007c00480e901ba037c1158f6302323d7405b852f03ba06c47af87dd0e7612943ce8eaa83bb12acbcf4149804a007c00480e901ba037c1288f6b04563d8c03181191eba020408e811b016e00b43be878d0f221d247ba81bb02923dc429881ad8be61f4c447861e82931b145e340e984563d8c07481491eca082c29281191eba020405b81ad1ede15242a58f751ef206ec79c91c2835b06b47b9822b1ec603a40a48f650a4a018c08c8f5d010202dc0ee8f790a9a151c7ba8f7103763c8c9a341dd8416149408c8f5d016e0064a288697101a20a443281bb053a3dd421385451ee106b607481491eca149406482511ed608ac7b181191eba02dc012853d024e14fc7b78f791eea1a5c0dd882881d309447b5822b1ec604647ae811d0a220bc47b98f790a7a14fc29d8f6f1eea18347b886970be606b475580eb01d23d9c7af84ad1b8215b421241ad9eba14447b9853b1ee214fc7ba85f31ef21f740d687dd1ebe3d8c2888f730a7a3dbc34b81dd162105261288f6b02923da41aa8ece829314941158f6300c604647ae8081016e00643e987d5256e1f5c94e9285256621a40a48f790536150c29d8f6f1ee61a5c77c829d8a4a032424588c1093601ec755429b82323d7404080b70a4a08ac7b180630fa64a743eb886902923de495b92b304a23dac085802b1ee20a7414d838327c63dd42a48f6f0d2e109c255848a853b3dc47bc8525010202dc03187d710d24adc95987d511221ae44be829d0be63dd42a4853f1ede3dcc34b84270dda122c2ac84e2853b1494016801909ce139421384230a063dbc7b685490a7a11dc7ba8f73098e1f6c75541498a4a042c015854b0a9a151c7b78f751ee217cc9f18427029109461158f6300c604647ae8081016e042c01581b9053a0bc4207929d04a214942a5854d0a8e1f5c7b78f751ee221a42f993e3084e0e1c1ca84e684a3009400f800901ba103c94e829d05e204647ae81b904563d8c08e811b021600b401585670b9a0d047b888d128ae47ec7b285f104a10d06016829d0b9a0bc408c8f5d037208ac7b1811b023a009400f800901ba159c2078845253a042c0158e930ffe515c3868f650efa1e2c1c383d70e9205cc1a2834127911ffe03186b90b961d2436387fe8b9b0a7417881191eba020405b81b904563d8c031802d02360474012801f001203742b387d710d2103c94e810b00563dd474e8f710be64f8c1c38f6528ae1b1c35c874909ce109c2e68f6e9d3b3d744688bc78c0e1402468c0630d721b243ffd2cf1ec9159e2b38f750a6a14c47b78f710beb1ffc43545678b923dbc2948f730ace14bc7b845678ace15f4a2085cb0e91103e14e82f102323d740dc822b1ec6018c04080b7003e009400487d30a4a03742078f750bea14a4445c5c91edd17d614e81191eba06e404080b704563d8c03182f10fa6009400f80090a4a3ba406e45678e0e1c2c362878b0e91) (q (ReplayFast.packedGroup 6 0x3aac344805f001214f40008f77004603741678f6501060a6c95b92c901750a6e00080391ede01b429e80091eee008c06e82d5053500067bb80011ee202147bc80391ede14f408e809b00063d8c158800d1d561a2402f80090e261a3c3788f6b0536501447688f907922064214429b9ed606ce0de81c11dc100067bc811d00723dbc04d80031ec60ac40068eab0d1206cc7b58a6d09363ddc98c80010b9207047ba420d80c600240a983511ed106ce01c8f6f0a7a04740068eab001205263788f76823b0034755931900723dbc036800d1d56026c0018f6300c600240a9833f0b923dd429585390a623dcc7bc8f711eee4a941678f6521b24a643db80bb897647647b64039823a02ec01c411d801a3aac04d868900063d8c1588f1f09223dda01cc11d00d2052429780391ee1052604d80031ec60ac4344822a807300e47b9800d1d56002495284ad0136000c7b182b1001a3aac34494451ef23ddc16786951eca419c406929910ca1edc246800729290476006811c8073026c0018f63056200347558689095214a478f879c8007026c16b800d1d56000c1698f7905763dcc01c8ed11edd00e60a4800305a63de404d82bb1ee60b447b582cb1eca0ab4344800d1d563ddc26080391ec229b414d414980060b4c7bc809b05763dcc38a852d05963d9404182d11ed60ab4066806b0d120034755849b00723d841068f111ede3ddc178800d1d56017c03181c10366225c019886f029100e6041805f0072082403987b70f7a4b3440f92a125f20d0416d83c30dba225a15dc00305963d941698f7901361a240068eab1eee1c4c76d8f6100e20d0435c86bb103a3dc49648ef109763db214dc20d01360034755800305963d941698f79055a036c066806b00c63dc435d82bb09763db402d8031085610c47b786d5095e1a346f0400380d600240018f73254a3dc41a2829b1edd0d160018f7300d6002429e83448537000c7b9806b00120a6c7ba853f068b3bac06e429b80063dcc0358f77013600347558009004603742a08f790d1a0ad447980bd85363da2001c06b01360b5c0068eab00123ddc01184c101ba0ff47b7836d1ef212042a6854704b23dd47b8833f081e3c9405e8297000621943df820686830abc16e429b8d2606fc7ad409b81363d9a103c4a91e25026e04d8f7681d301b406e8029090d026e074809b0046002434786951ef23dbc164931a81370034755809b00d24c6204dc0e905363de4011800d1d56002415f809b267603747b28345058e419c7b58809108a223c1038f6f0a6e1242103c00d06823aaa04dc2bf00460034755800901b6149404d84911ede232c2a485431ee63dd47b88711098222b424781bb0382082c7ae8f6b1eca0e8c9c482071ec11246257879c81370034755806300124c6404d8863250a154c0a9429b80460034755800905360b247b980dd0a2214942a585470a9a3dbc7b88f752656021443192b3250a1f9c01c8f6104b63d8c9d690670aa23daa0a4c031085610cc7b68f71096626f2006cf191dca00347bc8f6102923ddc3448207225d00367bb802300ce00347b981010012124429e80dd0d120b5c3ee8f5f00c60b4c16782d51ec63d947b584011dca3d84bd992a7241e0cfc1a1c3431e9912460068f7302023ddc01187dd1ebe019c0048f6f092213947bc854101ba0b4c16782d51ec63d947b59067259620749c844e59ede00347b98f770e263b948e9881a892304047bb802300ce002434a868d1ec63de416992d8801b05247bb87170fba3d7c0068f5b092213947b784e7104221dc25e88e51d71139e3ee8f5f00c6237c7b592d51ed113961588529094e1a5478a887325664b2c3e444c38a8e0b2479944918fba191c7af448b8a5212749a944819ef2151c7b8854d1eea3c8c213808500ca144429282151eca0abc94b840f09010ff67b387170d12152c2a18f791ee20ff410682151ec24c247b243fd8a863dc42a48f750a963de4344806304b2103c7be84c107f9103e0df81c11ea10ff602f8085056a14946be9323268a00cc215920286bb00e406f8072842f085c1ae8258853b0ac4031800925924b2c002829d26310f5e78a8f76872b198434143459d561a247b382c9058a0b0c7bc8f631eca1a3c833880d10ca0d147b784af276d0d1675586891ece0b147b182c91ef21a3c1618f6520ce20244478845058e3dac1a0d31900c600240a985c9067e3dd43bf932511ae239c1c185f10689026e00480df0a223dcc01186891ece026c7bc88cb01ba3dbc29d8341084e3dc21a2d1b71eb90d0625792868577002403597551eca1ef440f87b710aa017c01180dd266e0b4c1688f671ef23dac34487130a6623b421483cd05750bc675c9318856f06d49d7429d867e054a14dc10701350a5692e8dae84a31b248d2422b9e3e3a8cbce8490835b1b2428041498f4e3d8a031c0631eb600340a44005a92a001412541499d56018c98c400d8fba003208ed3191d5503a67738f62816f15242a18f750be63dc2056c259067e488a031c0b7021600b408c811b023a3d7404080e9015a05247bc82c905aa0b3c1698f671ed63d947b18689070e018c0d68f6f0b923dd42fa8f7127c614c494a41ad81d205247bc82d31ec60b3c7b2820b016e06b478f9362835b03a40a48f7905a63d8c03181191eba0b547b582cf1eca0e1c10582c91ece) (ReplayFast.packedGroup 6 0x2cec58095df18e92c064c1898120ee193c3268b3b0f261d4c4738b010456357259dc54100712c06811864e8f8331cca8487970f3231d43a986d704561f02551d39500724512547c08f2a8526f640685b691db1d3435188ec93771d34a2148ed8cb247fc88e48e791ce23b24b7c1692e85239e2bf88e70c9923e62f285ed18865e4461548f385a609da473c8e70afe23b661591f90bda31d2473c7210dae47e463a874b0c1e18a4aff8c7691bf46bc63a48d78c5231da468d0770b161932465c33b027d230e0988194918311cc23c80550a3d22b6182836c9153394c0b58b3a91473954449c16b167922464488e850dca3a2a448c6db0dbe3a02447ce891d1e1b6474647fd8a821ff2445c84702a522163a6874f1b6121ae08d831e90d30aac1d691a490c719848ca87ae90b713cca3085a9027a0164028942690ab1964a9f88a90d31211636986cd059e1c2a414c8c30e310a1e36f8286904357ec394481b86e604fa40cc59b21a618840b88ef10ca629b4a6d480d8c9a5864327420182060802404c5d502225aba402d2b31f85056e855904902b63c2a3ffc2d104b11f9e0b581df0782498c80d97b88fb7137c3ed47dd84b61c8a3edc8850d791f5e2cc90d30b6e016423b802d086210ac2e785d503a6054ca5a94368fab49241a447d18eb2267a3e6c3cf16e11f2631985a121711f0699887188f7b1d4491c9265109a190c202417382e61d0c9b547b7860a228a3d3d22f11f6240441288530f4e205a3d5c75d06061d4491c92411062213487187a782aa5c523cec7512ccd1e3624286d28f1717946d8473b8d5a1aac6f846f38e8a0c6418b963c8de304ac0978ad88ddf573c3359225003604ea33cc3050cf11b76081975c8dab47c495790608d97118c34246bb944250940a793568d274984344c8fb0d0320e44409266868b15141a2465f8302061c0e786048c3f006c015813c8c3b031c547460d80b22042300c96f025a04ac62045f581ee02a22e6c0551021159e07e94288ab3197c3cb455387820f3c6b045518a7613e2103c2070a5251ea2a4c1172acd14de31386530a7a174229ac67d270a198cac445338226060a298c1130386060a052c0f700a2029228ac6f506b11446b258cf6801300248d385110d5e1aa47374511a34e39e433691a72d3d0a66017829305320b3ca5b44e78d560fda272d07d0d0112ee2ad8718896b1bd43ca44ab86ea0da2248c3c1091f077cb5b448185d25f2a214d7072a4a41f4a0f9626881f2a34922956287fb1be47d743d7a2ba44a41c3909287870aac1d695590a3d0db6095924086bb148c28f8345885a14021a1c6d70e964fb48a84341a72a0fc43148e7e85e304b40978aa485bf0b7c096812f15550b7e584812b18890b6e16d8b01025630ea16dc12d025e2a8a165c5e5299d0aee0468545271d0ac62b98522853b070ca2c429b85363f2c0b28ed48537057c0ac8ec08513199cb2142878d3e1964bba424b92fa5efc366422b98d61a94639420d8b3250ca105c4610b7d077618187c11fe106ce14486d282e713cc36941498a36047629080bd81f6028a05bc74f27cd026e3a2873d06cd018e29581c1112d00e616a939c801f019cb6d400d85921c7c17f40098c024deca638dec800f1c0c38585470da5000e28a80a880030034755931900020034755800302063e12002c6450c39000e0068eab03ba00147b785c91eea00347558f6700063d8c14e8873000e3dcc295864107ad001e0068eab000204147c240059ece000c7b182b1000a1edc42d929909563c7c9b1801109190016031800902a600347558f6700063d8c00080df01860304031833f0ed600147ba85c3095a0d740398f61007608341098f271ed90016158800d1d56000429a800f036a3d7c39d84a5040e0014003938b1019003e00080df0455000e03180091e1a054a000c0391ede003c0008549017a3dd2000c0b71ed6003c08e80391ede01b40068eab001200047ad81b7037e3d747ba8089017e05247bc400180023dcc08e80391ede000c7b1809b001a3aac2e48f75097e190414e887307ad02de007803903663dba007c0011ee6047401c8f6f00da026c0018f6305620034755868900c600241058f65001e3db401d84b501764c8c3db808500164a647b8824b0a860cfc95a83431ed5003e1058f650116047401c8f6f00da026c0018f6305620034755868900be0024215800f256e02147b8854301ba0b3c7bc80031ec63ce41c8400f80723dbc14d848725960034755805f01361a2408e80031ec60ac401c8f6f0a863dc404293050fc615247ba93af103200047b9854b1ef21c5416f83ff01b6082c7b28009050e3dac15d877d07f6422419f83830746092c7ae800f016e05ca15dc09b00063d8c1588689001a3aac02f811d00723dbc2a18f71010a1f5c44980011ee615249d58f74850f026c0018f6305621a240068eab00be047401c8f6f0a863dc404287d7112615247ba93af103200047b9854b1ef21c5416f83ff0efe237c30e8f5f0c7e5b2a105c0011ee6047401c8f6f0136000c7b182b1001a3aac344805f0012020c10593c3256e4c3c44892c901763db4215829b14da51242438f711ef2036c35d871524e60a1c37783ff078a4d847b5429b801a3aac04d80031ec6126c14e40bb807612d47894001823a00e47b7806d0136000c7b182b1001a))) (q (ReplayFast.packedGroup 6 0x2c6ca888b5f16311e9e1cf876b07660edc8fc83ad07763c5c1e6873d1ad6388470e8cc112d61e9c30790692a2205a470d86a111e90f361e68c5f1646388cb6389f2879b3d7ca9183cd0bba35da1e6cf6d03ca48f42ee8922873f47e41d683bb1e2e0edc1cf83cd1ebe3c5c2f585e51c450f361cf91f9075a0eec1db83cd1e2e453409288270bd6317a413c5eb27b634ea1e6cf1718f62b746a8439f8b423bac303860f23f20ecc1d683bb076e0e7c47b8cff1a6a16841e68ad30f6e2ab21e6c1e51a6e30144e589cf0ea248e4413923d109a23ec1e684091afa3a1269bc3c50f6e17a461797912af64cbc6374d35a29a049462e8d391e822c8267fd1eb18362b763a89247245255bc8a648f78b42181c8fc83b307760edca919247245223dc51d91ea91ef0edc1d983ad07763c5c8fc860f2a4623dc67f8b0b2e022b74b1b4cff875a0edc1dd91f90bbe23da56ec6d72a46079441395330a9e0b5c38a87271e0923dea9192472452388462e8d392de22c82318d22914750e7e2f583b3076e18c460883ad19fe0c141dd8add1dd60e7c4f98d6a873f33fc4b985a10c0e183c9c09599229a16dc092842d00b223dc1cf973708fe34d48049791098a51046c087211b0621546c34d358bda355a47bcc11060a326419383cf11ee208a318c74b0b423bac30386350c62183c1d683bb1e2e56641db9265247259041e288fb291a3ba436b8f390bd634dc36d86ab1a6a5b146984eeb875a0eec2d0959902d23d8c30786310c6a530c0c0801f1ece1d2c790923911f6523436b8eeb1ed259048a68f391ee2177469b86a51a653dc669386a51a493bae7b3874b07660eb41dd8f171ec6183ca61923911f60edc7b98f711dd617748a68c0c9ee72b742ee914d15b13dc61d983ad07763d8ca618f671e4205a430786031ee21d2c91c88fb291a453436b85dd19f63cdcbc08fce9ee333fc18289f3229a35aa792d48525e63b6a790c3bb075a3d8ca6191f91e2e3c9469d914d1e413c961d683bb1ec6530c8fc83b31e2e3c948a68a589e4b3d9c1d683bb1e2e3d8ca6183b71e4a317c2ee914d18913c961d683bb1e2e3d9c8ab822102d23f3c13d83051ec6530c8a68f251edf2c8c7b6c5dd16193c963a588d50fe60eec4f98f25032e48ec04782d705553d9e1dd83ad1ec6530c0b491f907663c5c1db8f67167a39ac63d8da303ca1d4446a87f3229a230c71f4f67875a0eec7b194c30c1e05a48fc83b3076e3d9a7b5d2f32e713da61e288e9258a1f6439997389ecf4534a919239248e23a446a88fb24521f643f98f671a7247ac5698c0529d634a27b3ca3b078a3d969639738947728ec40b8c1a9ec70eec1d683d51ec316842e94f5f967a31ec6a892431c7d3d7674b923c9eb742241554f51a5d64b72288cf51191e14445254f519ea24b74ba48da29ea335448f58ae315a53d361e097b89e97562cb524f45878a0f045614f43860a58e27a0c1df119d3cee3a283192c793c1663c8b391e0a36847478d4d1c7604c44674f3985ca1c8a79bcd6f0dca35c2794cc55154e07946094f259c46079458647a79c461e9c6604f23a456230a790cd2b0bba354278fc12b025e2b2278dcd2715a204c460147a787820c2c3d394ec9e331884ab24f178b4218cca66876707aa174a789c30307925c6497284049de30b947784f11a01642ec0aa905a873f45342d0876b0baa04441cf42bd857a0ae487a4f0d923651d2782ce692a0a2ce21a7c34f07e9292652494849dfb0634b8a4ef9a3b241e2778c8690e453bae5fe8c11290a317a5a8c5eb18a92a265448b509dd3246ca384ee7876e0eec85e839e9dcb5d0c31095789dc31bd4bf64edb878a292a76ac63926252cee0828b3a90ab1a7c42a49df81e2277a277c4ef2f6d3b4607297c094c71d5c5314ecf83924e62762c52d269935760158d5c901706e4405452f8a5e520a1cbc40b072d13062608f1a8ffb041c3fe456780ce159a261c08d09850036083800c9d7300d49bb4eab858e4a3a753c54729f53a8e0359754814b06940524531833a14c274ec7672fa9072e2cc8f7e8313072c0c4451981f61462749d21b2dad3a16a4696e49ca74984b6c4d7d8a5a59c26aec0192e1931de3a8967898eb0f84b234c738ed65aea635c6cd0da6152ca7147a58f4a09da154c4c50551318e02b9256873f04ec09f805923250a26034808b041e044402b8031059a1f3c0e88f7b073e0a249464c5981ca471a626c2cf0d923dea621c0e524ea024a61dc73f29ad30ae0e0877f2805305e60b84ad094a127c7a24c17982e12e42588f4a982f467c25f8f4097e315cc231851a872f0e5c97f4bc78e96234c91c889f11b61dc439787330ce631349204b018d423782115d1f918ea08ac2f58c58944b0fd48ae498390660d2247cc2fd29cd1cae395923891cf07940ff48dfa4d209ca115c22b23f9235e12b8706905305ac9f2422b8d0e08ac46b47c1a6861dc2115c8e7045659023b2c6ab2c810fde36f83f68d0f1d9460b88df0f8256ec4738c7318ee31ac2f288f91886318c34382868ecb1f0463b88e718e62894414822b18ea1dcc3b28bf118d61b7cb464829ab761f0463b8c6b130620a463a498391ce31cc3ad947e9053239c6398c770dbe1d6c414925d2aa126068c98ef120d91f064c089830f825bac60b47c18c9a153c47387c10c9a193c83b89811306) (q (ReplayFast.packedGroup 6 0x1dac1db81290b32072c86993bf217e1754ae7843d12be11fc410892709b617dc69e8511180e2f1c6a145f79a8a226c69f44db9aa235346a388551a8104a61d983b7077621040ec83ad0c1e206ca91894511aa23a491e877b248e35ac3f98887236a214c41688dd032a000420481b905661e7c094832b248245b401f87390e661e8c69789cb1aa217dc26d91bd24191e8e3b888210bca3dc23cfcbfb0bca30122fed523248e21e46948c05121e2b4a14fc22d07764ec213ec3bb045a0ecc69a422d80de1dac1dd83b7075a034431581510c9a193c510977b0ba233fc0ec81c70b4a168c1b7822d1036548c4a2826504aa35ac01891d9151e0172037c06f0c560544327977b2fd101be3b583bb076e0eb41d98d350c525afc03781cb21a6573c09d96e902224f1a037c3b3077634d43138629075a0e7c0c282e5076e04fc4a28d6b1fae02040378ec100be09f432a9013276203b4b7e80f70206402c000900503720acc01a8d372022210c35c85fd053e40043d192b9260a14a414d85c9201d17f6802805f055655646be901684fb0eb41db83bb128a35ac09f864b03be3fa2037c3b7077604fc1d6839f030a35ac7eb83b31a6a18a4b5f86270bfa195408080dd00de0124000818f1fd101be32a810123a601bc1db83bb027e0b941d6807b0ae6132412b82e3277623d41388221053e1fe447b81270f3e3f4c13e900d20023b4c80b49459592179456947f9827e1fe483990af216a25144058f8a8ff304fc20087f91fea3c7c54c48f7827e44ec85d48f58ed63b922fec3bb01fa4ec2172c2e511ea17f41d683b311ee25841808303286e31f24b0c5fd21a6049492088f492bf5b7409d48f78bfa434c09293db11e90b9647a83b3075a17f48fc90d3287e0b940928023135e27ac92f89ec85cb23dc33085fd0e7a51d49df88f507660eb48fc843d21a60494172895f27b6341c69e91ea92bf1d449ed8d012fba340a47bc5fd277e10c41d983ad076e0eec1cf943f21a6072c47b86ef124f1cf4a3a85992f2241f408885d3121b5c6c83c48f7811203340678023121a26bc4ed89ed13c2278c386816b0dca428a47ac3b707660eec54d839f181e0eb45fb816b0bfa47e460d896112be50fc60e90d3039623d460c82e50276044cb6e838107ea249c5f142e5a1a6072c1dd83b724161cf49df85990ba641e4315862723b20b9439448f5ac821ac43558c092f22304a413c64f038a34d22fec3ad076617f41cf8d6907762b641db8c0d11ea193c67d875103b204ac48145fd91ea4c5432790770c9a0e7c1dd83b7075a0ecc56d813f104e34d406580d9038a2a8c2e8977b23de3c848fc88f70afe15cc2eb85fc91ef3bac0b5812d11ee590c9e548f787023f5a343c16b02623c8a121d07d04861a122fec74f0c9e0764326854f108a235446987f3110e1ec434385fd15d22b9c57295fd15c117f60b585fc8d0f342c8f58d072bfa340a2fec8c30bfa23dc3434adb95b63c1467e48f5873e0eec1db83ad0766183c47a8d690bca28ee8fc8d7e91eb23d467d8c0d115a2b6247aca3b23f223d251dca3b1e4317948fc91ea947716540b585f9110648a48fc85e514753c169218c0e9dd72b9c2f08ad69dd305ac2ca94392f711a4e0b586928fe305ac3f84ee78bae10e42ea4ee58baa3ea41688c3a94530334b748a289d4304c46944e8597c22ac40988c829c43301c56a81311a55361e5fa8ac3026233326bbcab326a908e61d683b30d4a2a02116c22d047200c2559cf4515662ba2514c76b253628a2559c3cf156534de2838d369ad704ac0968bfa9a6f149c90647f1832a1fc43f6922910fe53fa69ad07703f2193a67fc59923b616da643c7670c521e4c605c79722a22cec9e84b2383b24eca56ec1df20b923de26f8c0a91eb2b642f28ae6873f0e7cba18621104f0eec83b864f03864ec23dbd7cf025a04ac62345119a7a59021e6cee521a50e7e1d983ad07763c5c8fc85a1076e0e7c3b583cd0a22209c47a88f715ba2c8c3db930715612c8e3a585e7247e5904540893b0d425e445444add8e96179c2db843d15ba48fc1e483c517c12b765548a9d11365e4455348f7904e0ecc1d683b7077647e41cf876b079a14443a5875311ee2fdc5f183cf258a45343078ee691ef168456e930718f923d61d6839f0ed60f3447a83b3075a0edc1dd91f9073e1dac1e685110e7a168462b85b72a2210f444d8c5491eb168456e9307190d209e1d683b707760f3478b882718be2b7469d4827873e1dac1d983ad07760edc8fc85eb0a211e9eb5e8c068a233c5c2888b3d1cd631ec6d18d5119ee07943a893d48a23144462e8b211b1257ac66d4511ac963c5c1fa85110f4e209c57388ad23d5209e91f88f68f4f2ab491f8c1a8a230e0475043cd873e1dac3a991f907660eb41dd83b70f4e3c5c1e69523104e14445918a6911e92c8e57388f795a61eac56048f58bba1ef456c45119e2e48e4474884d0fb223dc53492c50c1e41a40b485111496177467d4827aa46209c47a88f794d248fa47acaad0bba2a82413cc1b0bba30323d3c3b3075a0edc1dd91f91e2e0e7c3a9876b079a548c3d38c5d18222a9462b8bfd12e225d45f5896b27fe4b14a6a923d048a14e415a81b503c6471a3d3c39f0ed60eb41dd96c70f4e2b2c4f98d228f4f0e7c3b583ad2d8e0edc8fc83bb2a461cf43d389f31642) (ReplayFast.packedGroup 6 0xecc1dd839f23f2034c5f0875100de193c0ec923d073e0eb401983b3076e0eec17291f901a632140948c9117c2323c03781430c2e185432781d924760edc1d68be10ea21dec1d68c910796323c1dd8ab1132626443fa819b01d2236c926823918b1050e19c948d0c9e076436b93c5109a236c204924d05ae1c4c3918c8c80df0b941db8033075a0ecc1dd839f00de47e40698be1191e04a4648860f0c56189c9328339291a1b5c0a180e911b5050e1d68c91132a493479c8239191903a61db83ad278a2f82069c12901d20f140a1860f069e06345248ac119a205ac0698eda831b0f141a7812521a606321a7cbe9152e1a4c5f9418d869e04c42fb8ccb031a3c921a7cac10bca2ae20a1c3c50c9e07641a781428bef04c465f816b291d0d3e09290d32a460b6eb05864e8287233c5f48a9717e61d2c48141298ece18a43cb93d1038e1562074c0e9024a434c6c340e9a7b62fd2069c83d107e221c48095810bf101be8fc90d5076600cc06880c307760edc9d8838128d501763158a2680670174019858507660eec06981511a6a195403480e880670edc1dd80d3029e08b486983b302a234d430783ad07aa017403782e5073e4ec48738129006651348fc81430f6e0d3c16d85e50bda2baa1a7c16302ca3b7a094c3b70776053c11690d30766054469a806f05ca0e7c09491f90d0d04a61db83bb029e08b4869834e8067034c09483b70776053c11690d30766054469a860f00de0b941e280330c022c143ad878511fa23745d091f90f6d00ce03782e5078a05441dd93b100ba439c1d98d350c4e18a430783b7029e08b41d683d500d21c3c1cf80010bfa01ec02682ef002e00cc2fb82ab200e03747c08ea3059e3ffc62145fd829e08b48fc8143878a050c76183551d81050e0b382e2825305441dd93b12a2a017432a857921ce0edc1dd814f045a434c1d981511a6a170c31383ad07aa01a4037876b05ca0e7c8e9851923f204a41a8835b02860f14805853782ca3caa0a1c6290f461a1a094d62908e61d249e786610cf6005c77840d380ba1dac094862b01a64efca3991d90fbd04a63cf85d081a70ecc1dd805d01a634d43fc81f9108201b4074c0c11041034e02e876b075a0ecc9e8864f0caa14dc315858501a603a41fc85d510361d1c1b78ea305de1fc2069c39f0a6e1dac02e86550b0a193c31583b7077604a403782e5075a0ecc06680d304ae050c2ea874706de02fc79c434fa3f217f20a1c0d3019a14dc3b586550af23b9c2c2864f0c56439c9e8813f02d24f2c00e843726ba4eec03d8c6b069e1e8c50a81431d8e2c5c57f84df166d0d3e09f83c5053628541a78ef702c63b0a3fcc05d07760ecc2e888412a0504a609485d10c5618a41d983ad0ed617543a3881b0ff20dbc1fc80cd01a6189c02e82d51e71206e3b585d51f5223d41fc47f980ba04a42e8862b0c4e540c2c282ef1d46095c3f8c06b1e5e097404382aa8fdf0fe416395948fbf540c02e41298fbe017409487288fdb19742fd47df85de0172094c3ad073e0eec3b5805d0f3e18ac0c2860f076e192c2c291d90afe4efc9e5801d26ba04a4180925d00f61f7c50a8eba8fbf01bc17283bb076e1edc2fe8f6b29091e8e4b6893d161903a62c2857f01d11e7e32685d30afe168c9e54787880a4ba492645f7875a0ecc97e8f5a8487090c33e42e3878a233c202884d10961fbc8da926104cb31449318aac80bb01bc3b582e5073e0eec1db83b324ba0b8ca91813f0bee17f4343864d20ee193c98a8d3503b2032c06c8151038e289c55185d12ef60dbc2d285a31f520994a5e82550062476402e808f11aa1dec3f9882d0336205c55746878c1e18a43438b0d0bca2cf2343c1df0f0e179472a868718f51e1e62487f11c3117f61dd83b70bfa18a439cc96d161a04ac62445fd87760edc3db85fd0eae18022fbc3b707760e7c172806f24ba0b8c2fb87b70eaa4f5c2fe42db82d60b6a2fec3bb076e1edc3b583b30c9e34d40a881c70ba25dec8f7836f08fe0924a88860119122c122fbc06f05ca0f141db83bb07660e7c92e82e3027e1dac2fb860f0c9e34d40a881c72ef643f47e6836f04ca057c76145f78e7217dc2f285fd154117de6288aad03be17da39cc3c52cb90b8e3b585990396434c9df8125027604442e9860f05c60f1439c8a49102e233c411882503b2077c0b3815d236a213432a8b390f0e4bdc8e987131db91ce61e285fd15562ab42f68efb153a1aac352979118c117f61e281df0bee3144ba692608bef0f140b592630fda46d43ec8f6485c7434ca1f812504fa31ec5578c530e960a7e0ef890284fb434c09293da80df4974037422d827e072c09d414383be285475e406f87760edc1d6806f121627444ae87510046491cb2088dd13aa1dc4a1f87331fc64902094c02d003a050a037c1290caa1dac1dd83b700de4efc85f91d928e501be03783b7075a08b413e86290e7204a432a839f0c1e0eec40d952305c634a469785e30b2a346c2b9829f239a352c2fe96c508963502171c3ad076e1e7c1dd89452a46195417285e51a5617b468690e7237217dc17187df11d2590438996308e731daca3a89b70bca2732094c22d07760ecc09480c303f117de69385e523ed14463a2874309b7053c091429f9a3e17946904129853e03dc1d983ad04fa18a406f83bb10820b941cf860f00de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7e28f94b30a350ca6351865922390c062db85bf04fb167c09d40b7a8661d0c860403387760eb40d180b723f200cc569830504fa423c585427da3f20eec0d183b70b561edc13e42aba4da4faa13ec1a3077647e401980b7075a4f6c56940338066068c1cf91f9055602dc1d6827d1a7204ac721881710561fcc0ef926284fb177c15581a3073e47e405b83ad04fa385c1948d2884fb02dc13e83ad23f2068c6a38599077602dc3a883b702560db41808303191e50dc2f490d30b6e346c21e80592f2204ec6a09247029e451c77c869f2a0647da28cc7d508090ca609586148557068c01983b3055647e46c442ab85560e7c1d981a314750aae0d183b323f21a046d082ab031b0bbc11d8ff1031a1c8a155d1f903460ecc6c991f903460ecc3408da10c6235d42cc83bb0a3247ac0b589e713d602dc3a882ab1abe4efc17795030e46160c26286d70652368c39888e886531d9c2408ebf0c76173a155c3b3034647e46cc86811b420eec318851923d605ac6ba86a30766068c6cc86590b3202dc8f583050ea2235446992471f9e1fcc44f832904f619cc110843d0b7a0bbc09282ab011e0662340c3b3034618c48fc8d750b32366405b87510d02364c34f909b2fb91a061d983bb034618c428c91f923d605ac6ba8d99016e1d44bc88d5f0d4e15747e793eb04f61b5c36c97511b3918c68fc85ab016e068c019839f07760edc1d991eb15ce05ac3438a4b077e1a043b586308d030ecc0d191eb016e0eec573816b0b560edc3438a4b077e00cc1cf83ad2c9629643b386318f3e494c31888828c9307942fcc16b0bf9101e0b58f4c871b1d3422497dc816f47e41cf83b70776068c1d68aad18a230140b5838d0bf2068c1db8c6f073e00cc1dd83b318360eb46028aad18ba0794628816b071a02dc63c8681045619744c68989112a23ec3248bbf0a9e31ec3b38e9d080e0efc3ca92af0dae41842fd8c37013e0d72203c1a3076e0ecc1d683bb073e00cc1c680b718f231bc60d8c05155a31740f28c5102d61a0411588fb177e31ec74e8767112a19242a7884d0cba26344c4840705ae1c9c36b86fd0bf630dc395835d011e027c7a98ebf07e22fca395c1fd0f451a066288c5d0e561a04426889511f6101c32482d70a9e1c9c36b86f5170631ea395c3bf078a145463d40b7980a2ab4628816b183631740f2872b112a19242ae855b185e30dc80480b7188d1cae6028aad18a205ac2fcc8810e5617e21c6c3b7076600cc30781a3073e314462e861118f61d9c3cb83bf07762ab460d81e5071a4ab20c6c3bb04765454394942303190e361db83ad180a0eec556816b10720e3439692388f4741d486681cf03091e7e30796cf0f2e368a343c83d0fe6221c461864324a5185e0b580b70c86240a30ad22b120d17f61e088371e9914668fc8ae685c71d9c2158ed5090d068e171851903464f6a28cc2e3034600cc1d685eb0a3216642fb85b7087a17f468897911a62226c69945fd8d5234ca2fbc74b2931146617183ad006617ac1dd8acb0346348c3a59239248e236c91488790656243cae38221087a1a1469843cb8e962d7a19cc2d724750bc649d8d1c85cb214493142e3876e00cc1d682e30bd62ff2171c2e300660e7c1db83b303461d2c2f58c11053e312a171c033076e0eec2f58aa483470edc1dd8033034652b42f582f118790b6eb7480310cd250da0d1c12b034509961e28786834717ac01983bb024a434c0978b0281a7118c1ca406f8c221a4a019c39f07760edc1d683b305ca00cc8fc806f01a60f040d1812521a6548c13282db02520494869826505c625b458642e382520494869952302560f041718aaf18a631240b58ee92f72183c41c864f109a55a2171c3c105b748e419c4265824a434c3db423982d63d420d1c06f05ca034c1e0830b07660eb4019812923f20e7c1dd83b7034608e41938823105e1f64bdc88a3119e0574b8c423998f63144556816b25ba20f441f87f31202099459194ec834701bc17280d307820c2c1cf83ad076600cc09491f907760edc3a58759028608e40d182db07960764b8a968f05c6492c427860f028e20cc32685d123de0d242bf89050d1e5aac63043cb87820c2c327860f05c60d3e0ae922e8673213447d84051646521216dc3c1155e4f8462942398eb20f04b5b877103b2236c46c864f107246d430797b9290a2abc0b58c52834717b4172806f01a6050c1cf83bb076e2a743f38c22833708ec17786850e46508c7f88729031b1464434414387820c2c1a58327104a2134074c15d0809034e03783ad076600cc09491f905ca0edc069819b01d2050cb168c068287434c2cc93bf101a183c1e492611df623ec41281430d621aac0c697912b222ffa0c6d40917f1050e1e4860f24c2240442988fd106623ec41281ff03b23bec0a18f1321ce068c5fc40e9876e0eec1d682e5076600cc094806f01d204fc0c6419b9aa23014aa6940903b2208c32791b52d3906368fc83b7075a034c1d9803302520fd41c0900a8287353c6018a4729d903a61e487a7124628e456a40d3875a0b941d98033025247e403783bb076e04948698e212a460f243ae80d324de0f241dd83b7075a1b5c16d860f28ca3bec16b87130e463c6a069cc051d422b4a037d1f900660b941cf83bb076e0eb41d980d300de04948698e8480df0b941db8033075a) (q (ReplayFast.packedGroup 6 0x30ba126c24d19561f446f2424d8b2a1964305830b0499182e65885dd0252329a2d4cd1b1a2a00544da95b918fe1da4b8186790c4910e66eb8ddb1bba4db448d8ddd0dae17749f58dcb0a9e45421c4c2cd043a10e4bde416da1e605b2035d37300d65d2a0b6c16d00662e120b6c5a911c205b41c48dad0bca371a1c4c389110a01a4305868b87662e1a305c5950d1637ac6f2860b0dae5cec5ca460b8cb6137c30596a30c1e22d4a178cb106161d7c45c468b8d161a846f086c30dae5cec5c746c38cb616543ed816b076a2bc2345c5950d161d9c3b9468b8896378432c8757251217741858dcf070a32b21c4c8851b7e36c40348dd91bae16546ee865d0eae0e2436b973b17190e2626f860b0d7a183c45a942f11720c2c654416d8b5222140b68dbf1b5a371c6d283891b862c3c3508dc087131bd48a285dd1b7905b647088851262217c4ae88850b2a1b0c3d48deb1bca196c26f90e102da58241c4868b11991ece2a7850c8f53231c58046c38b2a112c4b984df0cb61ecca18896d0c1e226444f86d70f2621fc45887532c561b0c1c487a892e75f746f0496d89be464242fc931110a217c4aecdb9129b2d7c6d9485f9262112c2d486f5110a1c842a7884909b2217a424c0150dea1c84ba78feb10921b34814873d096924c647085a9110a36c46ee8d590b2a24c46ec84df2c12375c3ab865d263e538249cc2ef2e9d246ea89891a92631bd44fc974f0e420b5c498949d195124c600a8769280240a43c9491ba28a372a470c5a91a26346c68788e11a2e137c38e816c91c31bd4312477389be112c3b948c78cb6137c2ca844b161e5824a7e876f263d1dce3d9963323211c7636b86248e3317946ee45a9a1e616a2312d1452e0516a600485a90c4919e63148c0a8b53002433c85a888731cfc21c85ff272519e600488850cf2112c38c97dd1bc51c664a185e51bc919e600a89f91b6237742ee8c871b9518966d589dd1b4d16a66dc89dd1b6516362258942890b214c26e437b8ece029218ecdb92d0a3772143c2090e910a0618e830f0275082600a8484814b00543128f89181602920d2d7d91b710296312879280db0054117967b0cce16a2035c6672ef901a637a90f880cf02940d2813b262204fa010c3a30309007e01f820901264afc140401580d200541bf880f002b19e438e8015003e04ec010806905da25342f290d312710086035806704ee01a41ba8287135601b4033858d00d609cc26987731462119c010837b0e311dce1bd965313110a1e2c6837b139626343b980692342183c4ae82868ee701b403384d300d609cc01084670e331c64bc6471d876201a238cc3b300d10dee034806b00ce0dec13b46d9a8de479a2c6c58d21a6524c0344679876a01a22c6c96d2ae90a1e2f28a2b146a555c51142379de6057c81b40d582d23d32068c7470b79030e11f8ff080d3030c0348ed900da019c4fd8a6709a613542a780d101aa288c2f291f914d50356538843d1db227ec2338a5101aa51dc53540d580d6019c3aa91bf0d560884a2f8ec881a343cc53585e52902288a061c06901a2030c0348ed901aa26344fd40d592e601a42f58a6a81873b644fd898d01a901a68fc80690186296c4a6806700da034476c8a0909aa153c269843d0cb201ac2c68273044208dc1c08989050e29e44c68f0d14350a1e4ca82870cf229f4a2d89cc8b1b0b5c1778a79132a231c38e4069818601b403491f920f254444a640d58ee60df448d40c39db20f2c4ea89b7018627dc06a823b12610356352806b00ce3fc413986d913fd030e3ab83cb13aa26dc352877111c21ec406a80c300da019c26984d50a9e26444ed84610b1a1c64afe86d7228a297a4edc5e514392646036806709a6119c4c885e512712646036806913211b6616b86d893ab27544c689ca93ab0f2c2f2876d1db227dc4f789cb01a2007c00a90d3287e0cdc3d7813a939717ac4b949b79db201b40338a0314aa134c23385e514551b663ab86d8935f0884a5247c1905a137236cc6d90f812656355869f14d5264683c9510931b15fca3c40d180d2019c14d80d101864f040348067147925b62f289ee8d37196434d49618db21c624afc467270925763149314928b52243a190b892871d34aa0493d8e56467210dc6cd0da60b3c10d49278ece0b8c2ea490d87e24aba485c7672d060d6439087230f260fb49ad46d58daa47c41ac49058a0e22fa480cde91cee55fc74548f78112547a47ac8f51f6a03cc7d648f581ca039c89f48d9aa4e5bd22ffc5ff0a8a10e215bc645056d230e06583ab07f1228e3a6874f1c5522568d985bc9123590c9714451830a048a022c5b1008a11422d4c7490b4f16a42d38030911f0f0456945638a5a1c542b148838caa072432648818366151c7fe48698b0a1c9a42ac25504dd214624186ce90871d0caa995a30c0920de9b283a69057151cb5c44b781e612cc25b481b81024af215bc52701e20adc87743a1839a0e844a147f99b4e37cc2248dfe8fe335dc5598ad48fdb24348f747df80ce012ca4847d582f618d483447a7809e11ea3d1ce891d1e1a7c73e479f9c7e177c735473181060abc95b472d9d1a395474487ed1c1d1cae448888e8d4f020c03f8fa68d0f14bc99e82968d0315e4318c7290a3e03e41cf42438486508ca0f4615ab3e5482090c121298616e22d5c74d0ef5) (ReplayFast.packedGroup 6 0xed445682f114922a3c54c8389064e28c48698125026e17ac612834b02ba233a193ca4907120c2c45682f1151e2a643ac87b50b32493c86993bf18120494193880c8f6b0c2c2cc90d3277e2034307922f02ba07fa1c4c8ad05e229245478a9907121d642cc924f21a64efc5fc8125101a0c0c193c3270c1e1ed44114a99915a358468e924f21a630c40928142952f59a43274a8f8bca0eec5c3495592aa193a524c8ad149217ac6534a49996631fc5148c93249e2f942cc90d3024a16dc406860f1491297e4568a5f0e7637c46ee8cb11a361d345478af504722a6a547c00914be1cec6ee8cb1115a37c45478a97185e1d3468d8a991537371c53cc8e9079e46d43ec92510c1e29e4bdc4a999a361d341e7875d0726374c86993bf024a5f8c21e91470c1e5a4254bca8f0e7622b41fa8d1b196237c41e7838122b92a3e9278a5e94fb07fc2fe860f14f305a4a624a718e9608e252fc8ad110a1cec52f4a6b82624a7a533c30b13e51cee0049641115a32cc39d87d094bf37c46f68cb11a36535436f8de494b717946dd4a298bca329249dd58f1b7d1cee4568ddf0e7637ba2a9c00922b90bc61788c9305e2154c67c42f185e20f0449d8cb2941b1d347ea406b8dea01ac25a48ada3f2023a3d4c2fd24610e262f58d10811f0e2404787a887130e240478d1b141a22b46174a0d811e0edc5ca408f941a1d2c047923911b6296a1c4c08f071228a41dd957b13c248e446d8b9514b717ac52acba11b9929463b386f50a2a5d3c525c793116a1c821c4c08f077228a2035c38900d5291e92a8794947717ac6124a358b322f1a518c5eb1aad28ae38e85b8941328243c94a2995ea288e2f58aec8f331e640e390a0943b032406c81f88f8f18e406e46878f8e3bb40af90308a1317cc34345058a12287428385051f6128768b0850b1f6514267da91730a12458a50dc3df0d7e2752317c62f0e0e1e6250ac62f0f2d283604789e19bba17ac6e5479ba38a49ec3cd48f384ea23cc138491384ea244c13848f381fe01ea047d43f011d093616488f2811f023c1d4824c90bf0bf442f46d59d3a1b5242fc85f13965a024aec2f713c123660fb8654849b43cc1268db1110a2572126d0f304992256aa4851c849b093404783ad11b1005600a889491ef005447b45a7802a169a485c0151215282600a8c0a9123005444842db802a0b6a502c01518c5090e00a82429407005451449ff802a3cea4fec0151675208600a882093f700549a7478d802a1e32272c01509c91bce00a86f28577005415d4549802a152235dc0150d750ff600a83fc8dab005436a49f9802a4a924fbc0151e4d27be00a975e8073005401c49ed802a3afa4f3c01520f9278e00a953893c300549a849db802a5dba4ecc0152fad275600a91f0939b0054b7149cb802a41824dbc015289d10a600a8428936b0054b9149ab802a5cda4cac0152db5264600a96f6931b0054b744989802a59ea18dc015063525ce00a909692db0054ac64931802a507a48dc0152675238600a939691a300549d048bd802a22f2463c015208d230600a8f2e8dd3005437440bf802a02fa45ac0152051226600a935a90bf00549134829802a47ca11ac0150469037600a80dc8ee700548dc4031802a00c238ec01523650936879824d0bca357a126c773049a1c7444288d50fe621ec2f2831d15ea04b40ef85b3032a164c2ca81692382371a3edc12b0bed1dce8fc87728f63199cb2247a9875a2e523b9cdaf002a1d9c31491450ee627646054773802a1c6c047939507da0fac1df8629228a1d9c4428773141a581cb0586508ee7005404795a90ee61ea45028c0a8f531aac3e883ad16a51dce00a89f918151c761d7808e8e37451431491510a82234238cc0152d4d1b0e16684b48d171bd49bf87930e7e1cf43b48607242a5d2a33cc0150ed21e5c1f890648c2f077c095947c811f43cc6d7837b011d182e1d98b688b5318cca17408fa1e6023a21fd25d19510f0e1d88bf8811f023c6d7416d859a1e52047c16d011e09362bc9150811f43cc047868b011e17941d98b94834b015421f408f811e00cc5c3408f910a023c6df8dc51b8e1aac2d48c23076e2e22047c24d011e221438c83c31202182c5ca877b105a235443d8595076e3d2c9708671034a16ca305d2470cb61aac3058f4b076e2e4a305c595060a177445c80a11ba10f0e1e18438834b0eec0d2443980662e521e1c3c3133e0284aaa43c3910a05b40478719078610e48a28dae887316a446988b70dae4fac2a7843904562c3cb1f96a28b53234c44f86c288731b5c9f5854f0ed20c34aa48439204e2c3a21cc3b717210f0e3e8860a855716c42fb424d811e05b44428d131a32346c68b86ab1fde10f438e88d3116e0aacb51408f910a10e40478dc51b8e37043ab93cc811f0024442816d087216a4126808f1bca165444283c30c2e19e2361c5f7133e16c484246798bba373230bc015296e1da481694010f260fbc1f8860f2c0e472c26c88c10a350f0e00a86d70e021bfc6f189fd27d62e3c2a783b718520c142ee89f31b9a2bc4314943c811f16a412688d3113e16548f3822116be37b404791451ba60f0c30b862515e90f0e1e18c2f034a18961dd8b9487871da43c983b90c1e20a457a408f91aa1fcc46987b10dae4fac38d8b950a9e0b5c1dd83c315ea023c1db816b2056))) (q (ReplayFast.packedGroup 6 0x1d5c3a588cd2482164c5d74625814a18945518aab1cae1aa45504ac78dae5002555c6250bce2aaa559d2fb1cd92ac62408023155f243474e8aad93f603742be8728955722b44f680a49547029431286af154322b44f6c7690046243474e89fb00461ca4240858313d928c691296dc8c4b22cc0118a3115421aa43ab8aa30bd6397c6c08dcb0c4a0ee462a8599075e434c9df8d311efe04940998457078a205c16d88231cb246d4a9a4625946217ac4598d810c4a2c640ef8e5f0256233c69883ad17752a8e5188eac954328c454dc5eb1cad2a662f58e64946328c435085eb075a2ef2547c457132928c635088b30e9617ac6998d831cca0f14165859928862c6c2dc8125026e4f6c62b48b3875202944598a8f07b60f7417c80230e5243e42a08a30951f22cc052802306ea0be43918729083a1504082857f03e2037416996a091670ec40528a99151e1db41ba83b305f20f741ed8a9b0e5216643b580230a8203740808eb304ee22cc1af94d11d612a6e17c87290046299c6d74a99951e02941ba82f90766107439483b5020a07ec0e481c52afa3ea424c804380865b4254bc6a91ce51bbe37797c4951f43e40524a7d8cd21b3a10ec21d0da129e62cd946083af05440eb4a71818a032431e4a6787ba0f6c1f34a5f88d2135c02585be87cf15bc2c180dc87cb0f941f380dc94ab0c541b3836b07ca4e7a524cd81224235e2460c02311820374999872492df04e44b74a318b0a03722e6c51b0b9a147a274d33501f213a2514c0230af25594410834a9447161439449bd839611dc9df48f1940a16f246cc2ef2695231e46390e6814b029435086ab11b223c46cb85e51c62434c09283b12d5649041d483051a8923c635086ab0e961794718943f1d0e23c45969443078a35141d68bce91e31a8435583bb179d236605286a10d271aac2f58e608d131dcc46c80dc830f044c0c342e5a85e1534a6c40a58eda008c406876b014a00241728b27068239ec4788599277e434c0e58457131a1a246c88375076204ec015814f07521aec24283691a7e183c3494689964e04943a581df0d1204d463288cf1a7e0eb45e44689964e077c3b5813b0062095434446938d26391a1a0d39507de0d02172c80d0eda00240528e6f0ed61d2c0118a071cf617947149009277e434c0e58e0108ae04cc1728e4705b639d4421c4df2bb90b960e5898d0c4250d416d8842814b029417290d3076204943528c6124820ea41828d3c85cb1a941724693877e1a4a172c5e51c490296352880d137a1d2c6c681df014a39cc2f28e2521a60494a2183c51a7a288c1d58c60814b077c352876b287e4e540528e25077e0fa4722812d05ca34f2511c6a5119e34f41d68bc494172634a94813a94132e341d68d12940f18a450449bd8d4a2c942f28e25249e434c630812524820c141d78d3c93631884afb496f826a00c24a6c1f706ea0bdc20e493b8bca38b2478c5e51c5122ce4598fba91731c4c201480d8bd6396c3528e568d130c341b9967d06cd189662a83b71775182e12a822f04e90e264c68890864f044c09e41eb83be57220cac8ad024237c46ee8cb11a361d3406a832715ea06546e981eb15360d861e789b10c2205ac34441eb824232c468d80d5064e2bd41d88c2f14ce36e20cacaf51a3622b46f88ddd03d606541e68dc6832b05ac96e883d0fe6434c9df8125032907ae57a8db903d6371c1d88c2f149e208c3ec896f25b907ae185874d0eba05ac2ca92dd107622e432c8de483330f3c4d8861111f607fca329663107207ac03891b081ab04840cc8dd3115a37743a68df11abe346c65883cf0eba0e4c47492c51b8e1f6430780d520d106660908d5f115a37c46588199185e0c9caf58af4864f04843124199824237744568df11abe346c6588a0714160ee457a863f0e9a0f3c3ae82392b920914a6a92c503b6078c15a8539294104863a58121071206641b083270c1629e453883b317111ed63ac874b07250c9e193812107662a121e1c599137a434a1b0c1990712048419383612fa61d2c4a6874b0bba48e446d8a5486c328c41b083c30e9617944a643c38e962a3c7a843618e9634349239229149e0f0a0ccc121115a0ecc5cb4195832a0d840cc44858c423d821c4c121069f0ecc5a94121864e297c45682f10f6a12141c48121069e20345508d58901b203451181df0bd623c2406caef1b96079449d434f8e9633e4563923f1a2104862428759115a0bc43a58a2902422b5c1a7860f0d260f346aa434f8c9e1934a1582391aa9048631f8121101a0c2c52481d90c9e183c1a74a498f0e1a84578412195de24ec0ec864f0696183c09086931b7e166cbdd493b8bfa29f449d4a2999f225564aa923c87131d2c4568d1d15ee35841c4923f1ba90e266b08af703be0e242fe4485915a0bc43a58cb318fe2ad46498485247e329a242c7550e961214b8a895583b22a5a3dac32714521ed46d788ad05e225545188a4915322a86b2086a11ab52a6631f880d901a23c61858759080a1e1c0ff968f249617f428c884d0d4214e4478816b10721864766888d2596419a524cd59101a2922547c1692e8624ea524c30b0eb21e1cb4785190d1e375a518c5e515d525563a58cf9247a20360ec89548f6b28a4193874b115a347457b8d612c3e0e249758f4c871305a40b597431b910d2e2bc8654864f) (q (ReplayFast.packedGroup 6 0x190c91e4b6f814a2d4a57ac76d15e92da605096ac915322a46a74b3b8c560f0a1a0c02306812cde64d8abb247e334a591d3950c5238144ea4b17aa321dec8b48ab4961b1174280868096070eac09049558792255257ac3a902412b5e5a98b87149e2a12556c6a90d4a2e4a4ffc6e9083927b60118aac8d7b2e1c3548bac86831f5c06e426baea202c437f84f8842f045409e40a584d602943a586bd068227b410b846721d654548ee89ff024a0fa43bd8b47105a1a945b744dda5b61372564c5c306dd1af6052874b042e1af41a0c21704d6008c4f6834115630b2c3528af694ab09e41a9827293ff008c4ff814f085127fe3b480230d0a08c44ff94bc93db085c4f6826a86bf0beca73435588e2117c4c694370b320d5210bc2170b32029452a84710046117c4c6943706ab2b6c4f34217814a09ac3b4802314aa085c9ca862905c640841aa823114b227dc2d1835b22310d56810896d06aa436c88c435586aa0d7c4894217842e2b5a1a8c5a515b5085e52a826b0ed20294011890d1d3a0a7c558952513f6037490d872902022b2457a89f7042e0d4413b4af59d660d5c1394a55814a19f434280230cc62964270c74315b50a7e1f786fd280109ae052829f2f2209aa23ac4670d8109ae270829f04d602944d8823f016e11d24d8c9b10d4a583a4d8cc2d0d5231b2360c0230909138614f80a500465e449df847108be1384a92899489c316641908adb09c11af623390eb0d0a0494b0144858b6e1a142ce859f14b10e1e2d38604853f1794052826b15ea2c0c1c386bd0d4a1ac43a58db3188212141b983b1047e0eac86583b9136235bc7b88125160e0a7c70946bd84d60e1c2f28c45076e2ec21c3c0a504d62bd458686a50d622c0c3a5876f0bca36cc71a8e2f2a7612146f989b11c2623a426f91b5116246ac1df86c104f61af439a960902d20e1ca9b8d24890b1dac0118a550852053c2424b0d961a088413583210e9617943bd9157105a3dc419583af05bd26c60b895a313612c3658180a515ea09ac58686a9161f1d2c47488b10bca36dc71e8e370d9657646fb84d9108605c470a4b0d8bca38c2581cb030d4a0b2a581c26b15ed2bfe2f28d2695ef17942f58e1e95eb1dac01186611fe24e1453395112a4a29644f789f7085e0c5410d4ad795ea1a943588ad695eb2bd46e885dd1b6d2bd635485e71cc12966a92824100612956231857317e24e1490984cc944315a43284a15822e5d1a500c6630cca25ba4ecc14f21f9275e2a6854b943a1942135c0a504d6152c01184290afe1694533814f1442189c985499788321942465c01908e223c44ec454b814a152c3b687af119523c650080230cfa1d0c39e88f091972804011859921a6072c56d8a1502751c962cc805c8a971db405287af0336265c052826b0e4a1ca4133876d0f5e096c17d87211196008c3b5854b0dee2954b92454b814a09ac3928a830e421db43d788cb21b61c342a5854d28491c963b680a50f5e09ac4658997048215c42c280230ed61c944eb814f00f603744f397a90cfa0d449e749d782a21c924cbc0a504d61db43d788cb0d0a3fc40d5804f132e1ca439182730ae25b9a4cbc99704d60294390876d0f5e3fc4985854d11961a1474890db2849265e05282e905f61a14135876d0f5e232c86d80230ae2476463980dc9197549401195e5266a1a045088aa305f20bec2a389d71fe20ff411f8267077a052c1f2936e8e4b1dac2bc8ac8871304cc2de426b932e0294bc88389014a265c4658023085200b400c952504d61bcc3b5814f0b4a0ebc52c8a671aba1aec2ea964d092a035c0ea870d297a0dbcb6e868504c23be43924a678cc25b7252cc0230de610a40a790fd005a006450185a52a4a5b2435d4389814a265c465802308521bcc3b5814f0b4a174c2ea838923ba0dcc26290fd07561c84b7e80be87131db44cb80a5004610a40a785a50ed6175424a85d30c1e1dbc465802d00325494379874b027e0e240918661039e27ec91c884d11f629641df94bd06de1a1412b84c52b6d29663c28a592f321012465c02308521bcc1ba82f92eca23e43948a67083a0ed446581fb038a070c7d4812295df2b646c14aed804624c44f3867c95d31bdca23426b80461bcc23191950d9615d439e842909ae09ac12f9528932f0294a92876d004636bc50089970e3a2b6c0184475aa4a008c1b9830d047e477433f833d0cc625bc23a4ac9a1b61fb42ea867d08562b2256dc76b2a5d2b660ef97a695af37342ee8db295971784b124ac98cfa3a5433f4a15846a27620bcd63502f1276601186850cfe11c44f349d7804600c44f3897388ba19f24b6c02311831a1422e89728fdb198c3f648b3a3b25124390456b8afa15ac06e478ba44a0452312c76907e22852052c78b0c4a02943b489d7004624344ec87d793f6288a3c5c78b1166189405290d3159628a42cc805d277e072c3b583b90fae484423b896d085610c42e795bf0c4e0eec514847708624844bc688f304ae126446086d30e1922ce312878b014a22cc56485990396434c9df8a292f6211dc09d84312e212b2e0d390e69593008c2bf90e7110628744fd934a814f506c05384d68f170294312878b0afe008c555d0e7104219323c5caab15921aa43c54ac99556375c2f08e2495571abc35085e51b652a8eaf285792b421a02550c65d060a) (ReplayFast.packedGroup 6 0x2443558b450d82068c04886ab014a16649838b5a8d83068c04886ab168a068c04886ab014a1b045ad409181222c044874091826e068c5a5813703461d2c46a886d121e02942a78b612c5a04948a6809117aa2e8cb2a8bb6921f04dc0d18b1d16961d2c3bd882d11aa21ec1818a8d162e19c4548890f17612c760528b60962f38a44f98b26961b04dc57b4b038bca2c22580d00903352b5e3558eac959f40bc9ca4acb99a617746614abf98b617746224aada0b6057c7954a99814a33243558cc2916b22d43c945838ade160c540c59915312926233868491bf1a840bc46ef8c764d021f5c6a118d10e262ee8c3e85a31d643ab8cde826f068c09b417995022d9a09bc1791d3a066c52486ef071205e4168858305f601e401187670b324efc8698a5f08ae04dc7dd88df13290b46377819b02f229241c480a50eda008c3b385990daa2a841f58f7f15320e047dd82e905a209c2377ca4902f2066c011943f0dde42641af962f09021d0c54ccabf15411bbe0bc8e9d1532066c524900903fa1bbc2c182fb00f2029c08446ef814a066c0bc8a490dde0fae011859915422afc1f58aac957f1d9c55f4aad8b321d9c01193bf21a6115c09a896f1012262493484c704e609d44fd937515591bbe52486ef02f12afe06e939f155b18ec2e946ef8ece16648698f7f0ddd29260cd835f1492066c011842902f258bc24085a50ece037431d814d0ba52aaea0a867c95434abc4e583589533066c47c817900461b52465d145272a41dc01c865290331d648354179833605e440c8a990713008c84c846711961d0c1c489e69533066c01197770afe5754541930b01b2153473f49158bca330240cc19b004620640bc8a49075e0ee454c94ad0e9617ac9238c55122a34c254cc6a10bd62ef2545c5eb18ad29260cd8023103223322cac59527ed1fc605287f0919b0b2c3508eac82f3066c0bc857f0e52575498596f30a9a036417c8da89163179471a484385f24d2a0bcc179033611d44218a990d4217ac72f4843833605e423a8179119a210c052874b247223a447d88b115161a8455095d9177e1b9426c860f2ac641b45244a8b8e962a2c551c5eb1b052a2e1e48a8795b248f2466c843076205e43a592472452233435085eb1632502c62a48cd90862a6c1d885eb0fda315a421c0a50bd61fc666a86a119a508aeb79966e82f302943f881791ede25b41d5874b248e48a4115940b189108ae2ee8a4f18bd05e63f883ab03362a1c5458aa305961d2c9239229247223ec41887f1004610a401680a502f2233411585a51556358c79b8d7110865234bc28d6895571774555422b8792558c372868f2c3608aa555cc11149e5d9a466c74b247223ec4668aab17ce33046638cb50f7a2efc421860f02fe5672555c5dd16b12a8e54387f1014a0b2c350874b2472491c550884d11f648a45df83ab15462c6470d8cd3149e3152551c5dd0c86330ca0e8d6c9517066c2ba8a8a95432a84b328d8e95171ca4390930b05f6151c1cf4a8787521fc2534ca871881294e66a85dd19891fc63b68a530eda2a2c05296110e9629a491c883111f61e0c3f886e50d1e2a8c1a4830b1a0a510c5674aa38e96233455f923f19ad2a8659b8e591712363a3f8c76d2c2229a43a5923911f61e0c55087f1247e179470e4aa19b06177479b4a8b814a0b2c3508ead2eca08841d885eb0bca2d5ca528c3c94770be413c8277163a1c124f6c02d0b465aba4d8c74706265aba4b6ccdd0bba33323f8d239109a1fc420292c50c862a2a478c5391855233664c85dd192d21e602b8030904f2d642ee8b56903315fc55547ed86061d64192c74b0ef620b4192866f15962332360c30312924902053d4d3014d066e0cd83b70d822ab42f68b8e8d83066c1dc8023014a066c36088f11032549411f867f0e86198c1d891dd10f2486c3f6939b104d23c60cd88190eda008c11f95250cfe1d0c3318daf10f325bc2dc46c19032066c1db86c11546579437e86fb047e47744f6867f12da2c340bd874323811b060cd88190d82171a40cc19b014a17b43b68b028d8311b48918685026a23c2191c6210785066e0cd85ed06462f8cab989b0864721e41918a3b0bda066c60f8c290d42309c115874b0d8250fc40c97411086308a51dc8790bda28ea191c5ed10f230a43508323184d21e643c83bb0bda029443c819b15ae0ebc5b78cad19562a8463f4ad7833617b40528b01171e1a84654830315ad21e658b818d10f12c065808dd8962f21e40cd8b1716df1d2c923930724521d0c6c28a8c95af1d2c56b4b178bda2dba43cc8790d4217b40cd80a50e963764654830315af5064565c593260d21e62f680a519562bc435ec30306d90c8e106819b86461af40cd89b117c22b2c1dd887895972f8c3a5952a83370c8c1dd86bd0646066c5e346bd8d621aa435e85e11c611af619183bb0d521abc2f0819b1c490c8e19183af0d7a2b2c2f28c2095971af4052874b248e48a456b47f9888a1fe2191cacb0d7a2cfc1918aad171d21e657886a515e50c8e3b780a50eda04843a583230f5e0ed40944323970e491c43c9229162e0884342867f087a195cad285af064623325f1c0a519561a9465746bd8bc21af2565cacb2df12f866d986a51b6d2b2e3548aca978f02943b683ad02412e4653c914c971b434cae789bc971323a48da94ed0792)))) (q (q (ReplayFast.packedGroup 6 0x1d142788990915322a435286ab1ce5314e1498c0298a33e3c4484c4b8cce2ff4901870a89e313c43694c2588ae3092622ce330bbe398a27acead25be0b2a220c4f50881310e2258e3a986f54fc73e4c2f8d3e1aac5978e8919da393411c8d468bb3176473e4c2b9c76177c7344c258926134a611d6110ee126f69df92d31379240e3a68902966b4f7410445d9965239246a0823919c913fe7468cf11b3e2cd2103d28d0bb100ee01d820689fb13f401684fe983f3d3c8d48be2983b121c60b4c1ba28a15045674b0b8bc617b45854c1994da51244be4c11a88e21122adcded1b56156c6e94c0faed213e2254c4a91e15302e5f4841c980f057c82440e19e0e4c8c0708fb4980b3014347869522e13016881868d221912a688184a9220d300e00386ce97ff0b3c1494bfd8d9e1b44046820897f7016410b4bf980b211e25f9c1f713952cd659a8e391a963ba47284bf1805a007409e4be9818e035c0fd4be19ba22f845794be39e9e3d1a256c4ad1e62129479644ad895a45aa5f0cd191bde32bc1b08dc497ab0b243834bc79b3e3a325dfc9fb0e512ede2bf90e7110640f233cc6290cf11216233848488db279c119c98d286d0056a53833308da5c84ac48053002a08cc05180c901f6140490f4bb18bda2c3a5d7c8ad18612e8e76d8efd102d2e1e923899f113a42125b7d611133d15ee46480a30af619525b3c2d30f292ae664b8ab9190632fc666816b2e712d662cc8baf0bed2d2e048964094d70c0c535431386260c44341845d08de00c24cec9fb0e4d20a6236913c89d313a44144475933a11d42f685e5195a331c9df9791087a33a444d8ce0933b179423a8b4b122a02444ce8a072c8233325a5c09108ea17b42f58b4b16b25e44a1f964119652d66bc88ca69697024423a85eb16964efca1f843d2c8257b46734b4b99a64efcb4c8cd4846b0ccc05b943308da08d42df4b3b88be264259bca1b21892cce1599760964b4894ac949619c5e37d41948db48f171e2c09e42f5a28a2b3c2a08a1d05e915762ae8960963b08ac2bf90e7110607e2465c6291d3a15fc46549b1940e033c56747c78e8226c424989908c7718ec3e3412f825a04bc54e4b17847e1b2a162c2c504b12b5e1f38728940343041998a01294d286e56b81df2b0e360239dc76d0e75182e1b9860a82431db40904a078ece281a1ecc3d91435158e0798562800b14ac0024b0181e22c0257dc0f115f51c963928b3a942b16d450a4021839a008258ac1051d9d2c3e4568dde92e7198c4b948a38e96228a586c59d2cfd2c263a88b5e801f013c00742078952081a581c5a128c100160da8004960314a48014afb836a459256bcadf03d22c6255fc0512b112a6e8b3916f093a45ea251d18d1e7a128c8c24a91a5a6275602c847a93031db43e896128b3f1d1c2cf859d13120cf2487c5ed0241230e06688c28c731db42f6873a868b484c1a285d88a1b17b4456447581221f421acc091133d079e1ac863913a9066e6a286a11a7d02460cd81e70d4a143404880a508ea1794662450d83ce029404886ab026f1a9466f40918122260454d81e6812304dc04889811522079c09b809113021a9435583b90e96143ca1f83b11ce607ac6c640919302024456b81e68123243c048898103ce1aac09b819b0e960ed4286923911f617947138d6d2c7638b2487c98103ce1aac75683b9121d26060cd8475026e2ac40cd8475130202440f386a5026e1d2c474877b236a214c28688b1076a2afc89b49818772066c4c0890f8762079c352813703361d2c89b890f11d21dec45891b510a62afeb4d87132ac52606011846721d616dc3428235826a167411a48a99cf61a8474341e7826e26040d18137115226040f383b91523434c092962d2fd526060cd8475115304dc57b80a50336079c09b850d076a2da43a585e5199235cc4aa8e3c8a1b14348a841e783ce024409b819b10fe2c0c09b81e70336024411f887f11520ec424d874b0bca35cc718944328222c3a487c629159e14342a548a9833602440f38b0d10ff119c8ee41e7826e143c09b81a3121e2a4409b8ab303be066c43f80910e964024869943f277e049422b898103ce57241d588a8956736443508d96930318840b889810a9613ea487c1370bd6243a548c3b1012121fe43f81370bca2ec243fc3b701211b062f28cc88123024409b819b2fd611d436086a515f51b06048813703365fac23a8592882318a49ca84110ca51af6b6187488b271794622450f8d821a948a040918d7a1aac3528a910336024452f8137014a1db43a584750602532c5928cdf087a1184b1693071c0223a446a85930b3621fc4368e451566143c8dd46bd826e2a440cd847503461af43604a91814a2afc35285e51522331255fc137014a179466482df2c592a6e35586a5153524562f58914921f396c3508e608d832cb43508b268a1b15b456741a3814a338c3508cea8123066c28690090122066c28686cb044204dc2b981a3014a1b043528b470e961dec4168a8d14a51b061108abf0e961dec4168a8d0d8114360cd80912f221434352890f15f71794620490f8a1a1a944878a918c0258b2487c50d03461a940528b5c8a1b029409b81a315ee153c5b08b4b0e961dec41688d510da58b44878b0915f62ccc2d8850d09b2137c0b88b14921f293c5d846c199b2177466440918346) (q (ReplayFast.packedGroup 6 0x23ec2d68bd90bb11676266864d0caa1b6424986212efa187462593870da115b62cf84a3076201d41d583b707721ab496b8079056215b430f82030db213246439079088915b62db91930e86167436c856d0aa2211236cc88303f21952356c3b9277e187c162463d88ea29cc91c8bd111f64e9c1b0459f8b3e0cf2272c0d10b7a08bc11e8cac89474efc51744978aa61832222c2530d9e126413844378cd2154a1b0c47517bd094eb9982fe80eb1de41b083b10756094c1db80d5047e01d423a8b9486c31de41d883ab04a6477406a425387620eac129823f06c21de42724361888a094c197823d047e0ec41d583b7086e0d843bc83f51906002424b436190220d842394497893a125c25144e58e0611d41fa8b34888b1124129c77904a50e36a79865e84a70ec41d583f5071a01d4652424d88e22cea03acff100e9001e753800704a6087a03ac075076e0eac239859f067a13c45fc40db81b60f34608407580ea0edc1d8859f067a04e418988f3058a09342418a7c871b0ec41d583f5076e0e3427284750e061cac5398ea5230e24f4341866317662f7c222849f231e55dc7038d671c1a5a2c65d44e5871a0edc1d583b11a0a002421b84e48b3f0edc1d583b10e8a0c4462980c72e66321c428827089cb0fd46419185093e46321c6c3b107560fd41db80d1027204d42cf8475071a1c0c53984e51279167e068813502720edc1d888f309062ff4625807b0499125e080937c88930cec869438d88ea2542189d2091a1d0346068833c85e3167c2de42078ab609e203ac779076e01d411f82f107560ec423a822101aa081c6708bdb1796234c3568313113e3f94685420780ea08bc10393dd047a0cec51543138e9a4804480956b19bd0bc61038075065e08f411f83b707720eac1d8831305e220441b0c4790e7a0a62178c22105e2221465488d3113e0d84a1380bd0b210d865f094f115e234546558dc11bce0d846e642f184420bc421b83f5093a02f436380c7020e04043d242f185e22a24491844918a90c4e03a822f047a0cec187ccad0b71081e1d883ab00ea088411f82070db21c0c23a83f5101e24f2103c3b700ea08fc2c3823d045e0cec1d883ab07ea081c10a838d086e203c24b4215995a16f2103c4772f6226d43338cfc80eb08549ee8207067a1d141898075040e0cf4381874107560ec423a83f5061e1dd449e430f8eee29ca03ac207067a0c443a2821527ba0edc1dc83ab07620c3c03a860d98be314c367973318b901d696b804f00ea1b1a103c331042a0edc1dc83ab076229dc68893a30ec618345f8861f040e19ac3a482170b422afa103c63d17e255dc30f885b1a26081a31ed2d7127e148a103ccb10c7a081a689d3dd0e8615246298051018e1b1a688cdaf14ef08541d883ab07ea28044078139026a23cc2418a7708ea1c0c59aca73127929de59a8bfd05a6300a363d76d0a45156eaf382ff020e148a2a9c2090d8e022c5fe4215901e0ec41d583f5042a11d453984750b0e1c0c3958ea5233623a42ad91ad236a3684747956319e5125e06a8473093910de5368c7d086e125c422421594ee0ec41d58ff10aa5036e06d80c918060bfc10a826e8aa70fd42a94a77876e0eac1d88a76990f321ca77827098bf312c6438c5f05a609ba687c93f0ca9343606d9582895f46748c784af1e7d342e2248e389a0f08846424acb8fa22b2a250d007203a3b0c7fd90191dea407a24ec49d094245fc259918a893b463424e91989a0b08fc1ca44f18cce0a6614c84f099ff34ec6c583c119b933f642280db18a5312e06380c90e151b1e38182090d8e03346254cfba472480447d8c2e99f3199c63d4c8785920bfa126c24d190e1c2a670c74d19c1260e3ae8783130623f2678cde71be21a845874ccb8d521abc7124ca99bae376c5878ca92d163562644ca9919950e36544892305e205e4644838c99a300243958703234524f6004893c992332446688e2a99bf11d45e54c2f9a8239e46c98e7d2d8239c25eccbd90fa2339a5ecc7d119be548467149618e9a491cacb9201113a2f644b04b2d8e9a491c44e85ad185e38043d18ab9089619dc32c8b2d1a8a392c11c8cea95735f1c71d45ad8e9a1dec41f9247113a480464291e70e6e53242d68ab899d30c4416245ad8b5a112c674941729921f4465c4ce9a85a53243af8cba990729cc2f0892392465b541e283c919052ae63e88ab899c31d3c5d542c584f20b1413a4cd99922595c9a48e8099af008c6428a5c99a311142248e029923111c2248df8915311d43818c908f4722a43d14cc9951229cc96f8178998f18748f2827894e307f45384cc19b4639ac91f8b3c997f17941658ead0bd62bdc9618e2283c307840ef8d88996b31143cf9689185529c63a68a1b1d2d18f6658863d14e2036c62f4cb181ae031462f4cad8e863e3c38e48df9512237c539449d893a4612250c4a70942460a653c0d718ca1e92652c703193311d45398c918e56457a282c50519222bf264bd3f128d1315662a8a889923348465d8dfb0fce359a62acc8924011b661788a8902f2322436c430f861e264414c8c54991305e43518a88990f032417f87a4990b1d349604c7d890e512453680db043931eeb7d86cc98d700b427b862298cb035c06282fe98c7035ca9e4c5f85fe5f7a62ec49904dd316e3b386ff2ce531664c8959298ab) (ReplayFast.packedGroup 6 0x1a845438aa2894717ac5dd44a19b5e55745c841e183c211440f48b2083d707ac744449d9cee380c7388e7d1eae392224bd6f310d111ee30888e6829b17b44f04115829a0452228c1e115cd0d86003837d0762114423a83611b4233cc747875d07563534395968f03be0ee459c436187720ec4003837d08a20edc23a836108f60cda228c0c308a111ee5e88a9316c60f240ef861488a30ec4003837d075611441db8bdf08f61d345e54451876e584422883ab0762001c1be84a106e212742518497095e13963509640895f1d2c9279443164d128e559951d1b2112861d8800706fa0eac24e96110d4a267a24ec1792c221d2c2508bc5093a35146758d972cbe48f4185883124691286b088370893b1d945e24451876e114224bc3c507923232228c00706fa0eac1d8845117be228c23dca7317a248e447d952117b51146003837d07625844228837088d3183c36b894488a3590422886ab088911462f288a319122ae4712968b1ad911162f28ab883d7366459781eb19d90dc63d1899e86972ac43b8433788ea2e02198c1df15250cbe197816702ba3b5a197cef702be40ea189cad32886342210cc45712dd06965368e910d9905366c98ce5079239f208acb292886364a065c33721a501d61fe899c803729b463e802f19f1001e00383b1076e0ee408a80cb05e201d400d857525ea119422a872105f60e7c0468547132227ec19e898904d20ee45db81fd029a51a200dc80f0432001c08a82f100ea032c1db83b9062615e400d92d7009e25e428f401b800e04541788075062615e49fc83b1076e086406583b90696187450e81a50a3e10b423c801b047a09641378c6313f50c4e10c8dae85e308fc33f8745067901d68fc800700ea0ec41dc80db0432228c0659371000e0edc1d583b105e2474c3d38721005e10b467c86d70c790bc61d883b903fa032c08a800707560edc64b82a5045e0cbc4c489ef13ee10bc67c865f06e10a96674833c80eb032c0038075043211ccb14823f0589086608a90d2828f030c23a40cb800e0edc1dc8219028e47e406541478aea4bd429182fb25ae0a94051801b0589032e06580070432477408a83b707720eac1d8831301b60fd417888a322a645744668a1311d246d441781fd1e221e7c0a39727274e3e04347834715810c4e5d38eb301510bc649185e514e5032e3bc80ca8433477440780cb000e0ec41d583f501aa36bc18782190af24234536849c8433035418783f5144a454c6488ccb0d521fe2065c11507620eac1fa83b909ca0bc423a8089010e03040658a73123e07e47c0411587720cec08a805904320c4c524867f2a4a04f41628111098e41e2129c2530b890c4e1dc8115000e08643bc843d07620eac1fa80db169e0c4c8e984c70e52098c8ae81fd22b2430c57790ba86270ec41d583b9022a10f410c8779000e036c5a781fd07ea51b210cc77907720454003833b00b20cc419382190626001c19d811500b20cc410c83ab0762035418783f50e4a4a345564331aa4a3acc03d82c4843304541dc8219064f2fc45fc4219822a016419d8007064e04542da83b10756035402c833b000e0fd41db83b91d660b1413c8913014600bc90882d7090649a410c97f30ea63d643fe85130d9e29e423a8a7314e212bc1b092c5178e5b3c3728ad92a650c3e2f68a72822b001c1d883b9022a036c19d8007061e012c193ceb300f50c3e19d86ac822b0ee49df861f17e20cec003868507620eac1db830f058a01dc1018327027a0cc4335811523f20dc63a9847514ea228c660863d258a2f4430786e520d213fa198c2c51d661a148fc8025066215bc2ba84c920f2246463d83e70faa13e2198c3f514ea228c01287210dae0ff43ea915d119a23a48da8b8319810c3e3bc8dae81b72edc9a54075809e474c86b807a800f0ec41d583f50ef2329406d83b1077201d4228800704a61de41db83ab01860c3c19d822f047a0cbc19893710ae61b64625864d1106088466483f52122452c30e86dd030a485c382853709410cc64f7843719f90c3e03a80c301b60ec41dc8451000e094c1db859f00b22fc423d8cc72121036e1d8877907560fd4652845100ea11a406d833b045e0c3a06dc45100ea11a423083b10772001c12983b70756167c09a843701b6125a129c07923a61b62003c77907620eac1fa83b7000e11d4381872b14e63a9431e4007800e0ec41d580c314ea094c2cf8221114632fc65a425380ea114419d80070772187c1d580c317e2016423d885b027a045c0888331076e0ec41b8807904a50dc6658860d0e7a5932129c4c720f2128a003c3b108a210f403a83ab07ea119c5a788a921a60ec41d583b908a210f403a846108ce2d3c23481fd026a15b409a833b0662114403a846908ae0ec41d583f5076e0dc403c915d004625bc1048253088a09c400384830da515b6b9393f1251a4e6ca62820901b23042228c77908a1128e1d88445067a187c643445188a21c0c1d883ab07ea3262228c4a3076201d48ee83ab076e0ee42b6822106761394664845125ae01e415886d90992228c91c88fb0b02174430786211ca61e8c2d6458191460fd4b9391f51f025d0c59685ad0a1e1762228c3b107560ee41db8075094615b419d832f0ec616742c08ca709a607e469a8493192e17242e0862108a226223b1c2b1226642422d6c8a32472))) (q (ReplayFast.packedGroup 6 0xee412b823d061a08bc628874302461ca400d942508f25e3c2b541238aea08f4117830d07721ca4390847905f6096c14c83fd029630ec1b283970245085606d863d069605ac10a838d847a08bc18683b10ed631441b583670cce053c4618988842b036c117823d071a32b41a5825b04420c3406a8c510cae199c348847706760852348c0a5269616e4372896e871b0eac06d825b0696095c11e822f044218f406a80a5061a31443a1865707721c8c39486f70d8a1cac00d838d18e6161406e8c850d210e363a194252c92553c1c693828e57035406d825b047a0d2c186822f18a2195c11080a5269632147564693861a26241f3814f0246073487e42db87fa1b3a06dc63d01aa0d2c186816b0762432c1dc80db0ed619cc09c8135201213fc16d808b010e02340608bfd0a3e01ec00646738ed60c341dc83ab21960ec430f859d0b021cac339861f0ed61a4c04686c511222fec938472b84ae1b3c36887210afa15d44fc801b02a241e2349c51f0a36579c02892f5102119ce2ba84a1927e003206dc34b02d6432c18683b901aa02943a583b1094204e409a8599286e082432b866711a6227c2db843d08ee19cc06d869289430d2c3b5830d02d60ee41d590cb0c7a03541d8861f17e216042ce84a10e0a1d0c38e872b001a24fc10184c90ba91cae3a182570c3e1604021c04321fa05440a7813d002e3acc1fe40438fde5b24021471d8da215443904705ae2231ec36786f723011286a1a8b030d8a12822cec30d07720dac986859c89434f642d0876d04ae1c8438190fd07aa0544ba183e709410a3686581350272082418683b907560ec42cd8c6b12de095410f828d0e06211a23cc029011a0304ad9839f0aea11e214cc209053200c2006c00d04f1160624c87cf2e5e16041b24703aae25b24303463d81aa0d2c1d58769053e1bd47f584b507e21c842b5806a869703541b0803681ab03541a5863d02d6112404d46dd80521ab63359436886f04d409c830d086e50da04dc5990b7204d409c830d07620eaca1b85b7086e10c43358255013609c231ec0d502d60d2c1dc80a5061a1d2c1d88769287e50dc32b86ad044208bc11e87030c7a28c433589f7086a167c642836714360efc36e4703a87e0294372cc850d251ab61a580d5061a50dc32b8599076250fc0b585fd0ed20ee4052874b219604e409a85b7087a1ab42728a47077e47fc3398a1b0dbb48f45bc46ad8e96491c44e86730d2717ac521463d861a139438e97888b3b0c341b383b121960eac97e859c869703541a5863c8cbf565c64296410cb23a0a31ec0a50bb11856277866b2869183669a864f02a25fa204dcc652e6a4bf404d821e8bfb1da41f7825706cd17664ee9641116116b60128019022e053c56d86bb21fa280cb64434b81aa0ec41dc834b0c4a18a469a434b8596473c3ab834a8b3f097c5f184d3115916761b58581840609ba2b7c7490b7a10c4335456d89fe19ac01887490b6a56ca29bd0cb02721da41dc830d09fe25bc12a900911e513fe22d9281029113961049436895f1cbc64244a3817a146a06ac3ab076200dc09480d489231d2c3e89247133e227439787572c4619cc2258cb881ab0ee406a403b884200ea09bc13719c504567a68115236103561d883ab01a9123e3ab875914a5066e55986ab0d4a363206ac74b033603542f58b5f1b05066e3a5819b0ef648e442988db091e124450d84050bd60f04669449197421a4a247c99f0fa21d5c228c5eb19a9066e228819b16d911464cf87d10eae322a0ffc6f52e9e1c84b97802f0aa105ae1b981ff006e11d422890d30b3205aa228c02327fa267a0cdc6ab033505ae7bf832d026a05aa035c6f50ece3b84035438b8dea01ae035879283ff0dcc01b81ff06c311d437a8feb1d3a1bbc4fd974e866f1db4357845083ff0dcc1d883ab006e04a41b98ead15ee59dc48a41e98dea45120b5c2092b2503562f58d80806f0edc1d8800706fa0eac01b823f1fe211d453983b901aa0cdc5ef816b16c50356003837d076200dc1d5823f1fe211d453983f503fa2e047ae807183d2077c59040378762001c1d5803706fa29cc54481792c2256aa01bc3b7006e0354003837d00e239f41dc800706fa26ec59e407187720354003837d006e01c467289bb158101c606a800706fa00dc038816b9526077c20281ff109a183c58983c3176500de1db836100e20ec41dc80d5075600dc0b58ce719de2b0c56e8ba082d70e2c2478a9503be12442fe86a102d205acba18e4e891f036c5d8438b9a92350c56a86a1091d00de1b080d52c221d2c01b95cd24dd03561db83b1000e0df45c083b101aa365465187592b56366a06ac3b101aa326c2728c9c81ab0ec40038361075601c41c5837d0e9617b406a95d50dae5352228d5d501a90e2e68084e51a0501c6003837d00e211d41c583b717810e2e1db83b1000e0df41d583f500e211d4539838b077211d4538923f15250e2e1d8800706fa01c423a83b7170101c61db807086271d2c5c441eb99fe25ac5324071877201c208ac27b02d205ca038c6b9000e0df41d883ab07ea0d8438784a314e629c408a831324721dec418883f095e0c2c1c581eb0cb21d7c1a48451247a0914bcc80ef00e249bc3478c8488a307f46d1845124de1a3c86744af994259b466d44a3ac22128c46f899e89475844251874b133e) (q (ReplayFast.packedGroup 6 0x362426f855686d30ca4196c5e906590cc6865822f0add0b563b381d1047e0bc48ee867f00b210c475984812a4a18ec16240db83a247a406d82d50b89036e06a82d507621d9c0e885991e2e254406d887f17962e043a69239109a434c092813900e20da418685fd066200bc35d863b00f23092198c30d21a604d44b7898904aa0d9c1df95c104e1036e06a840712a20b540e880db061a50dc32b824d179622b4004874d23fe48e488e88c51c1a37f4703855d1c15093611f86630cca25bc86540db85aa161c78b80d5080e074406d83311795036e06a89510b320ec411f824d026a04e44f380db015604943b384fd0a09093619e824d0b79101eb2882d50b8a594420380c3061a1ec406a83b1286e3c5c8698669024a13844b74407880e030cb2882d50762035445183f908a9101e16a876703a203541d885991e2e17e48f4840721a6049409a813910121384104849318b1101e45680090a422f2c2038d9911da359a203c8e90fb2101c47685e91bf917e63308d052fde036a16ac3b10c520b545678c1b0a950b5606a81d10ef217e4061943f0c4a316c9ca914505aa18a42c4907701b917e69ca86bf140d051e37a81470969101e6a38b2f1c9a101c67645cd988638322daca131c021a7c62145b391aa234c43d889f0cee1cd432c85b31c6516362a387928b1328cc5378a1714ba163453d45598da61b34380938687171d341c544e1923e27444f58a5d147e077c48141d1876e0eac0e8437d8b4a2c920e8c3b903a104b65c088a300e248f45d98b63025a223a196c6a31cc507461be80d506e600dc78b832d03a20ec4270874d0a930fe45c04331915a0024194432d81aa0df41d881d106e60cb45c083f90e9e2eca196c373006e0df406a859912a2434c19681350272279cac941d187720742000cf831fb600020e8c37301aa0df401b939503a250fc45183b1077e0cc45c041d1806e4e541d8921903a218a411f91ef0cfd0e2e8ff867726921964740425984b21ffc5b341ff90920e2c0ff873d2e9504b6096836889c3364c50d84e08a4307f43a68a1b1d350ca63a688d3113e2e9488e83290cb63a0228dd1c524f61e52270ce49165235042fc8ce488ff15640e3879688ab35d42ef8d8886630cc491e43f980e248f45b883c116c50da65c08b7116c62a4c3f38bb8864f1b3c368866709f107360c281cd039e1e5a06ac3b701a90b1601885490222174a0a6c04b0589051e856879281ab03548ee80d5029a117411f814706e6432c02c8a01162e0ee409e83270cfe22ccaa7432781aa08fc0a38373219605345008059077204f40888327162e0eac1d8836916ea5bf48c495e086d3035411f814706e6432c0a68a0100b20ee409e81172e210c9e06a832723b90d2eac48051017a028c28d80c92abd0c9e0a380d5029a094e22e823f06e6432c02c876914022c5c1dc816b97f6138409e414d81aa477406a823f028e0dcc865805902d60c341dc814d07561db41d883272e3e04f408891750cfe0da41b596fd04ae0fe406c82531df24c2a129c2ff04a609e2193c0d5047e051c1b990cb00b20c3409a8467286e279c2f6893482d703548ee8147061a03543b4823f06e6432c02c83b90e9605ac10b813d004a04441b58249140e23a44528657014a0b2caa7875708fe1a720b5d2d300b204d42da84670e920b8c33289e72406030449a807b1eb250fc2c4414d818603520a3c14701a904767f8847481b70934b0640d58756036c1a5830d01aa05ac0a6811d064e009c36e4327877240243b5830d064e04e409a8455127e02f42cf845b250214822cfc60b006111561938135027202741dc876b061a0d1401784f4868b1dac18683b1006209541b3869106d50c9e586865e813b0ee43b5830d053e3a744868f171462551c06e89fb0ad6147c28d92d7013a116c018898910a904761dc80d5029a036c1a5816b0ada0d142cf876b061a0ec419390cb0cbe115411e928125a60472193cbf10c3e0c9c30a85ad2b12014409e44558ed60c3432f92810b990d162b6857504563adc23c839f0ed60c34051852308aa197c30f8549027a185408883448cbf432c51889888adb1dac186829f1d3a243478b95470ada17342b5859f802e11e22b6c57525ea0bec1cf44f5827204d42b644978c4a272a10ac2fb092d05361a5816b042a0ee406a80db0762053418684f5014a167c32f469182a21fba2cfc74b11a6227c2cf465f83fa2cda2cfc76b014a0c342cc8749277e195c84144f58ed62c744de414d869605ac10a83b901b6029418680d50eda1da414f8e9d121a50dc2cc943f1e2e195c27a8221045e19ac01492d3086a03742cf9553108e5344b378c85029913d618685b725a619ac013825513f609c210ac3b90696036c27a82150442029406a83b10cbe2c74052874b2472258446d924d1275197e32f8eac8c7b095c12d926b0fb913d61dc834b061a05ac1d884f50b8e169e314860c89eb085406a822109ea11de2bf9150842b036c1a5830d01aa05ac3b683b121960ee410a8eb30ed61674548824904ae1e2c00b804b04f211dc6d7860d0db218ac44c44778e962c7447482cb1d5a2294269847f14c51126a1a95bd16050e5e46185a70e0508561a5816b21960ee406d80d50ed20a7c74e890d1d66037400b878a81b70eac10a80db0c7a03541a5816b0892048e19d838d04b6) (ReplayFast.packedGroup 6 0x34637a8feb0ad61c82065cf1700da000474e80cb25ea57a42ba82fb0dea3ad4051835c81970ec4000806d019636bc3b3800100e240242cc90d306760342036c3b700d9049e4488031053256f4218814880db01c4000806d02d604b409387c909de4f64055865e824f04b40b5806d0ed20c3400080d50762061c110822f047a049c17a81cd205a0a6419d85111121061e06a812d02d6228c038806d061a17f43b483b10002432c0c38bf10b4e30ac6228eaf2a8210f4ad9855b1b5e075c55f878a83af07f42fe8c5b03ae01e413c41d781ba18ec1f881d6825b03540b5806d061a0004804943f025a50dc45680090442195c64285e91cb905ae036876900e2000411f8b17140205348658f1717e205ac0e8c34b0d0505ae5f8876908de05aa096c0d500da01c4865812500020ec429b93f309c1049e4518c2b1d5e5f9c622406d9e2e049c06a83b100da04a4096412781aa01b41d88001201250fc45680090a42049a068c0d1027223cc934825881a3034419e891306220962036c3b1000208fc58b8a0100d9053611f8a011a0a1984bf7845d08de085c19e87451322051e237868280e30edc19a8070828b146c3618146819745149ca86290dfa0fcc0e395f080e301c406588a306e603541d8854906e60ec409440c3943a030a093c3f90bd23622061c61d0e0e1e62038c00114022c5c1b983b100db04a46d7400d818201ea003c4ad115900061dc83ab03a20004003800d00e201b418685a10ed60ec45819281024e030c04d89d501b6095c38190fd07aa080c83485c909a5049ea3084fb2c6a03640a2860680e30744000800724ba01c204dc0070b364fcc635813513120a32038c00d03a20004003824d00da01c404d80ab861a187c224409b800e0c34a1a85a10ed60ec411f859d04ae10ec38183d521f901c60e88001000e0edc006806d024a09342d0876b01860b546d7801b2e8631cc0a2406d800e0c34a1a85a1219608bc11f8043146256f43114043800e4f64865823d045e1dac18683b1071a01b412b814f072e43f2006c1d10002001c92e80ab0676074400080070ed6026c05580db04ae187c006812717e219ac4ea80d5076e2544451804307620c34b8887df029a2e0491c8bdf00e2213413c82d713ea399a0a6c60d0c5617043b984ce801b02ac19d81d10002001c1db876b013602ac06d849917e2187c18681271522010c06a83b1029a1c1438e8215001a080c2649078842b1ca413184d6829b126412b858901521d0c2e282a500ba1dca093c0ab008607440008007061a0edc06a83b1047e254433f95250852198c2d640ab8136035402181d10002001c3b583b1076e0c348658221045e08fc11e814d12a202ac518865f13ee22442498657065232142da822b0c7a593c1b5836702a2049c97e8722829b03540e88001000e432c11f823d045e0884021830d071a314412b825f04b61d0c32b8667029a1ca466b8692829b154c0a78511029a51a206dc00706761672021c1d10002001c92e80d50002086404d8473063a010c66883b103a2001c1db89510ed6036c5f883290442167412b8daf042a09d49e5857101ba18ac0a885d084eb085436c404381b60cec00083b103a2001c1db876b0136086406d812505aa2fc430f830d0b3a160438e84a10c3e2fc42c082750e86095c02142d581aa074400383b711460c741d882d5001248e4469822111f6227c2ce8c2f291602a206dc1d10002001c92e81d10002001c1db90cb0442026c10c84730762035406d832d071a006c5ca825f183d08660e88001000e1dac04d823f061a0cf474991dc81370744000800701aa0ec42cc824d24ba16e4092887f09c24efc43f80070b3216e409c8135076e086422b822f01360d14265860a849b074440781d10002001c3b583b7061a03544a8824d13790da60038345127e167a126c599049a5c42196c22106520c76648831c86530e2c055c0ab09390b56451923911a623ec44f8c2f0b66284ca7885cc854b0a9436884f92efa152a152c9d70e1509d66078c7a829b070c0c240db9146002491c88d319f623ec44f8a1323ce30ba055cb731cf902a612a825718a500061db8f1701b63a74b2881d101aa2544054830d0bfa24344fd8ad72ca202ac0008dae815302a405580db01aa01acb28895105aa1d9c0e8878b0c3e08f40a640a981aa036c03596510156254416a8bcb1d3a0744054830d0bfa243486589fb04422b5c45188ad23fe3362054c0ab0002036c06a806b2ca2254416a81d1015222b43b38275047a1f1c1be8989086a27b213ac33d054a01dc3e340a997960ca43518e330bb6398a000c0db2ca20354055806b12a20b5474e81d1228a000405487670f16187c11e804b04b209d2000c0db01aa59444a891451d3a0004054c6250fae125a000c0db01aa59444a882d50156232c4568c9108e618a49ca8767039a0ec490c847f1616031405480008157036c06a965112a20b5474e81d1076250fc86980ab03fa0da418685fd121a27ec06e832d115a160c03c8108865b0da418694370cae0ec4a1f90d301aa036cb28806b024a254416a8bcb080e0cb422a44079b32101c6b344558e9a235446987f3113e44746fe8afd1a42241c6fd436981aa434c06d965100d650fc09a895105aa2f2c2cc876703a20da445696af0926262474e8eb309022a02203cd7f1b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x30a437a95d4854b04b405582a5075a0b142bf95d50dae1d543a596010c1e1932162c6af0d422e3a152c77d0d420cdc0bc86d70309086623a81e916dd04b609680ab058a0a943a582cb014a0dd41ef94d90dae4abc16a9239118a277410c42d585f210747599466859702ac09682a5058a0b44165880d133d0b2e168899f03ff07fc04842c5876617ac09683cb17790a96152812d01560b14000874b248e48a41654137814a04da165c0a516a217ac58c940b19a50b1615286a10e96491c914812d07fe02ac2f580012ece1fc4a058c56854b0eccb20812d0bd62f0a13ac00118e109362f296b4825b09340968375076209d4146c76b277e1c940e590d308ae04ec015802502220b1450186270d1109d612683b101562e32126c12d070a04b405283b1076609d4126425f814a5902126d64104bd04b6000824d015604b414690d3024a5fac920962d060a068c1d48d3c851b0a3412680ab025a2c14136962d0bca2a62146c24d025a1aac16f828d2c5a1b02146c6ab0b2509d6b2085f7176a04c454a4273960a17dc136c5e5187d097e2f28c4884b350fcb0842559032267a096c3b316de50fc5b78255049a02ac12c8629272a5a541f083e3126e1dcc32989cd092a596caa9812d02a5096639d847322ce127c25884b922de45ec79a853d0202162a12acb6f01561db4b4a890f272a5a5420883e107c624dc3b9424d849a094e17c80910e5215c487c86f90046161406e81f104a602fc327425385f20244394857121f21be4011858501ba07c420e862b234109361d98b6f049a1bec31493952d2a1afc1ec89cd20c509368a28b6e847f1db467886af152d08f60168350846b000493e42339d3a2a02117c0011f7508ae16088f081e303c4309406780a2019a007c457001d07fe424974f0dea0bcc17582fd0e4227e41f1937f0c6e0ea40ff42199cae39bc25d8dfe842f177471641b38366220427c4215895e267a103cc35089631020ebd27909110746bf89280835715fca6e40db936a0e1a055c0db149202ac10b4133853e243406e40db82664efc09980ab01b60472099c0ab0b8d036e4b283548157036c7f889b1015611dc06d40ab81b650fc06d871b023a036c0558679002e06aa06dc207149202ac1dd811d0156074410380db0ed64efc86981cb08be04cc0eb802701820334a25807b05fe51cc139835704f1081e06a85d883a33fc4055876d0f5e15fc3908a832616153406780d91cfd02ae0e880ab023a2924a1f820683a302ac08e800101aa1d2c0e890eb024a17dc0b5d23911b6585a0a5d7ef072a1984238816a819719843698ae92ea102ae0198ff101b6000408e80d5042a032c0a596970155085610a821781aa032a10acff10002036c08e80d52d6619fc9a5857f0e86017410a835f04da07e426a8653092a18a4985414b933e1d543ab8b3118e2052c71a40db876a036c52483b30002047406a8375042b04fc4a4901481b7036c08e876d1b5e081e4b283550d09036e08e838501b5080e23881d788be11b206dc3b501b604740e8c001030d036e3b68daf2eca3fc406a874b2d62036c09187550db64facb499600830f434c0e585992b9e2b6c09d41858e9626b20b5c45f046505363ac8a6a829704c42fb41498dea5d4209ec1f117e504e6a7c899e826b03543e8412d8b4a1d9cb619592824f15041cf41238bda17946db40db8bda296a06acff10121034660b84d11159032e4ee82ca815718a460d80aa81871da406b83f1148d02ae0618652813b29b4a2486d0802b20a400a409b8dea4dcc366873d028901c6420882080db4e14048404381ae03641f1862e806f31d49c340298ae61542000c029006e49740004029aca200061d583b9000200a401b83b7061a010c038809b00da0274117823d146211e4093409d806e1dac18683730002432c2ce825508921e2c5f880d080db00dc186837300020ec411f867f14220bc4331866500d9026e01480370ed601c40218373076e00040a681230ce501c6021802921a601c409c8135000200dc3b58235076e4024186837309ea13fc013836880e3434c09c8135000200a401b823500860ec4186837301aa139404d93f914fe29bc4e889eb14ba28fc526875b078a5982021c029006e010c3b5809d019601c411f823d0f1501c6065809d005200dc3b5804300022fc4038878b0156034602c8abe80e300a4065803706e602743b5859d04aa095c1db8043061a0ec400080710b424f6438190fd02222302038cbf100e201640e840cb805203540218037061a0dcc1db8001219608bc11f823d14622544093409d808600a401b83b7061a1dac06a80012012166411a8009286e2f2c32b809d1a0e04e40008235061a0dcc1db80d111e502760008235061a0dcc1984043805200dc18683730762010c21b80cb047a0272065c029006e0edc000837300861dac21b80db04ae0c341d8809d00b2012c103409d8c3e01c65f8806d8b5a04f2021c0370ed60c341b990cb008608bc11e8c510e86154c288818502962694a5e4029876e0004036807101960c342fe8029121a3a740a4809d0ada04b4065409d80020c342fe890d1d3a05243b4943702720cec27f8a010cd6009c04e41498dea3fac2b5899c825b000412991dc81a3095427a402980e2032c18685fd000201b486582f1045e08f448680d11462049c01486ad08f1) (q (ReplayFast.packedGroup 6 0x4de466285dd16ba236466a41e582f61abc336812108ea01c40f2824b2d550796038808f02f61a8455496ab08ea1abc336812103ca1a84514876d11be31c46278c0100de315a0f2c6a12d5613cc9bc8f1914d105ee3e881e504a905ceab1846929d9027e9fc857909e6164428f8055013e0a9c151872702e61e340bd83fc842b52c4103c7550eb22d920a6c4f30d01023e0a686af0d5601c433682070eb2023c12c81a2811f081c0a686ab011e094cb56408f840e1d540a686af00e219b412282150122008c0478218840f0ecc103425985e64bd457a4207829a081c129c071012219b435788ad0466092e37a95e8840f053435780710cda081c10a8245875240240904215829a1aac10a8af684671a843558bce842b08543b696ee840f01c40a686af0cda081c1d481210ae611842df82b114be15ea103c3a9040d0866af1823e840f0534357866d0242081c355821517b9081e038814d0d5e19b409085730d56085457f965f11f61b0432683cf2da505360008219040e0534b2080710cda267c3ac900917d6179c5d74207840e086651a814c840f081c0a64215abc601c20a6c3a9076605343e88826840f50fc09c414dac8224dc1038a0716ca2ed40a68a94840f24dc5038138811f15e40478fd903e2104c42f408fabe215e437a8fd92dda18b43d482eb01b901c6336800100e2023c035822125be5714228408f80d6088403886750d5e4b7c04782210cea1aac96f8214811f11d40358221011e4d2caea86f70afe008c46c826913f6135c3928b9c811f5714655407180e20ffc047820704325aaa103c071011e1abc355806b04424b7cb5584750d722aa45f7839112f6076c162407180e2081c03582210f8204ac19542158e96574c6754207811e1a8460a808f040e1a845454207811e094cb5541e39d5204ea077d2112f19023e0358221042901c6035822125be1d2c55495d3157901ae000820700d601c40488b5880e301ac0488207011e02ac5a8943f2c8231a2035c08f015601c4077806b014a17dc095927e80d700cc0f1808f015608cc4a08b5b0fa201ac5e486a5178908ce3a5823317762d6cae58bcc84671d2c58c8abb17122caa077c071011e02ac5a8406b8dea242c0354071840e434c092943f03c603bc03880a50bed01c68698125011e02ac2fb80710b324c1c09b40718046072c9df943f025a02ac3a583230786183cbe1807121ce1dbc11f824b0dae5802077c0ab011e31a4b2080a517da5fac0f480ef18d1088e168899e840f023c0558b05040e0294136962d0bca330a103c0ab011e09ca0f1c001025a02ac0478adf182604ac09680ab011e17dc052962d193505ae01983bc811f00040b581e3040e023c0528a350bd630ca0f1c16b040e078c04780a5146a50fc61c4207800205ac04780a505aa081c11185f702622c246f942238e9648e446d8ba11869081e54f82ab15f1078e12f808e82d7000404780a505aa10f49df81e3011e05ac1d680a5129217da0f1c16b011e029416a844b075a2d020b5c16b011e029416a844b03c6029451a41e3811e02942fb8b0902562c1a0b5c08f03c605ac052820704461d2c16a899f0ef610f43fa943f23261d5c5548c57189e43c40928906844702944cf87571801081e16a899f0eae081a0b5c0a50e9605aa0f1c1e3025a023c05282d5133e10f43ab8c15295e17da0f1c12d011e078c052874b05aa1dec225882d181a1bc440b41e397ee2b1405287da81df1d643a58954811f078c047800101de5aac11187ed01561aacb5582330eda5ed451c8ab884671d643558b1f14720a9470f42238d5602ac0d140ef8fa203bc0f2c5f7161204ac55e40ef80020952047c08f08ea02ac07780230d421abc0f28e090dea120445687210dde0f9a0f2c6a1025a00043b6874b1972079461a830317320bbc11a8249223648720f2c6a11ac903be0f1808f0fa204b423a8cb7192a2adc5aa81e505de0eb464082652e9e32f2047c08f0d4204b423a81e30156086411980ef044603bc35084750e96491c46a922910da2a3433882450dea212439084d90f6509163b6874b1cca2cc45e9923f075a237a111c12d1b3624e45bd40ef86061d2c91c92472c5a20c442688fb24520494546866f044631dc2d7824507925a6c90e9563247a03bc89742458eb21a843be876d0e9635bc6c18b7b229a0eb46bd88df072508ce055812d03c6023c10c86a1046604b423a8cef193a335455e974f03ca0ce2119c6a1193a1df43b68cd50f7a237c1d68b5c84331abc350802308ea1c3c00086b917de08641228259046609d212cc6a1000229a2122c70f0d7230541898aa512e225d40ed4219975e2a744b3896303b63022047c2452c8202ac16a85f7088e09643e884750eda023c16586f51fd60862165c12b1585023e0478cb284b30b54225964108ea1f445ab893919990916b20800101560b542258447175e0b2c3e88475000225645fa82338dea0866240966f0465078e10c825883b71d2cae483c9048a076c0f1818524ca0ad429c89a885ab1d2c5c342cb8fa22f9a12cc00101561db412c86ab03465fac2878b6914722ae4152c3030649096624882592961086610c82a50d5e1a8423a80ab05960eb416a95d50dea2f4a16ac76d011e08fa165c2a50d5e1a84096847501561db43a58337032a1bd49a58d9b02f2575a162c00118e2) (ReplayFast.packedGroup 6 0xea41da894d076604340758419024e095c423831707aa5d0c32685c92d4201dcbe184cc80ef0a6403b81da824f0aec4fc864c8153002480a401b86ea0ecc086801b01d60e144a6841d05ce02a40a889f901ba15144cb40a986ea0ea4abe8b7501510436000802706ea0eccbf78017048e1de41da8239205a01ac4a840eb8ed60ecc1d480eb0e8e1d1410d40eb80020dd41da8239027e0ecc00d8171070a1dac3bc894d07521ae41ff90fd06ce06240a88257093203740588627021a107410e8127043e0b2c2fa80eb001223d49be826e821b095c3bc800104c60cec004901507ae35ac086433b8ee6125426a4339a2ee141c7db412384e62d3200ac01515e60eec5c940158672048c19d8ded0316005403583458442097e3a5877b16fa267a091c33b1bda062c00a806b044202946578a8d24520cec4778dec802b097c6ed80150cc257cc19d81231bd9005619d8ded02460cec6f6809104be376c0c58015024a0cec2fb8dec84bf0cec33688ad031637b4037825f1bdd0cee19d880e867b1d741a496cd24a10cee1bc8caf000230b4a6f966b281252b46db4339800230b219bc375054d0cc63ab8358801b005c006432daf864744326432990a620b441f8ba2864f00041de43258e7a1d14a878b7486471f345b1431d9356054a18dc31b074d0846108886a86274e2439143118dee1c82187c15d02be3c02149c20f05264e2448b972885871bd47f588492e9e3e54083853b05860c3cba5873d116a12d2187c91b0c6e1a2a161c8491f2a14ecba781070dea1544193802f0586246c14983ed0a290bfe3a8951685eb02443b842f38b86172c10942f18a16478c24540e581ca1cc2079c0f3238d0bae0048f35202a058486242d5ab9e282a165c5410e150b1618c922c84fb1b2c05540b7816e02aa096d5e302590996582873905be0994273426fa28643a488b9128821b0cfc8ae9129202a043484940eb801245748a196a122fa45ec79a82b301d612640e0852b00be44a4041927684cb0b7c39c86df0c0109163b5826480a7028c00c80531181087ebe880dc842b0c6410a41f38cc209f41ca403187520ed41c2866114ce091405484f1006221140f98a59062e558410f895d04de211c28985670ca9096612c86f30852276417c83db07ba2b5a158d3851fe2299c22c8a58854b549433082a52a4a3fc4533971313de4e1212cc76b05f20ea4bb290f90e521504158954b0b46198c4b9821b04b10ac6120876b14b22634533814f2e3a52f2155c65d24b10a9e14f82f907be50bc4ff8728806313c40188a5908de0e52152c315054719f433f805b11210a36123978d0ec109f6b148c5284eb0ff43904273976604c454941f387ba05441b2401b90860ea400d82f903e6253420e83fd04a61c9c12b864b2dbd099618c9528824f032427681270439096617c972d21f1035e1ee80d901ae0004385825905da23fc0e28fa916ea1b3460895db09f1096606c80d70e16087427c802f0cce314a129c0dd07fa228410e4239800208e2122c0c909da15a41cf4239876a0a340c3423398f21a7c63740bd80a602f202bc057048d086631d942e842b169426d420b8b4600c20f9c1f111fd076e23284ce83472a3c4ed4199906a09f4105408f80de0eec0cc808f0aea01bc3368219042a0664047866d0aea143208ac73f0e860452047c199011e28a40d1407583de07cc03a41a38cda1db4037817b08ea066404780010702076c0f483af034604820edd3f92baa1be437b88c6811f01bc047866d201217b40ed408f8cda233404740758352147c04684ed00e9086635781db875e0482047c19908ea3e54bb9808e833301bc1dd81990cda076c2b9863883b7076c0cc806f0caa07960d390d283b7076c23a8199205a281c10a41db8d561db4336844483470fd4187915c833319b40d186af0e761aac0cc41a3834619b480486388347123c4cf419b877601ba0ccd00915ed05ee1da806e829b0aec2c6408fa49a1dc43ac808e828b17942f58c3c828717ac2f28d22822b0514ba5408f99ba25b42f39009196501be000806e80e33e8434b8fbe80df01bc1d6817b046605ec357847500e219b4047809f849622b2047c06f02f61a8404784750d7201c404f8115028605340cc8a290336068c73285dd201238d20d1c3c90f7a1a841c886ab148a076a0cdcb311622566c58d419998e22aa46278a2908f6315a0a6ca2908a1050e2ba84f3075a18c208ac17b00de1a8435783ad171d027e35083ad16f501be0f2806f02f6023c04f86a10d5619b40cd850f1a8a0f0430b409f811e01c40bd86af0cda048423a824b0286079403786a10eda237c0cc809f145204540a68e4f0c9239920a6c6a10e9a08e43de8e40822b352469687b51a65027e350874d09e64de404f814d25d604520a6cd250bba34ca04fc09f0299066612586a10e9a340c6cd82391af613cc9bc8d6f0bba2dec46c8d8280df05ec350806f17dd050e0f2817b00de1abc33681210d56023c23a807103322b4457286ab20120b7c0a141998d421aac35c81a314522cc45888acd15c2066458d41a38d4213cc9bc8b070bba3c6458d406f8d5e19b409086ab00e211d4037824b034501be35086ab011e2af40378c9f19ea32341e2861680df01c404786a10d5e19b40908abd08ea08642798a290eda237c6778c8b199e01bc3f842198d42))) (q (ReplayFast.packedGroup 6 0x441c60381651ff204442e585c90b864b4c50280bb220506fe0108107220e140c283850b220a440421697972f86039478580c1180e05947fc8059037e044410441bf818a030402c8111063906c612c80e581ca440c07e90ab0042043e0ae85c92091039607a8f9900fe03f485580ff21f60084083910701be03040729101009e06fc2818507220a10b42ff97972f8604042f8907f031e06c40f6816f0216043c14385cb209107b629480650c8e1fac94e87e110ee1f4c3fb89df05b207b20dfc107220e14a407e90ab0042086c580887310e24acc43387c3229202a607a8f9901fa42aca548ff901be031404a80a90316063c2f880f18a6641fa072c0fd215603d47cc8107220e142c580887325665d5a05dd0fb21ba02ec98094f48153037c06294a9012a14bc0f940778a5a01da010c02100e7041c88391090c8a42ac07e810304ed00868848021220608e47cc8073215603f4002821d2209001607e8f0b006a001408391070a56086c74c810321f603f4785807f00ca041c883852b0436037c06480c50182140c28580632882440487a842d288e0abc27d86b90152204c95c930f25924c1499680bb0376412402d907f02320c72054c2af00ca0a0c950820521ba27bc12e80e5037606fc83f8119209101ce03f8065020e441c10d807301e2059c78580ff21f61c5c8854073800a041c883852b0436059c78580ff21f60acc15790ff21ea01cc439887125661f0c0548297220902a6083910701be018ca7a90dd041e09441d1821f0131018e281850b105610b4880400580ca041c883852b0436037c886806321f6040c8558005220a109c283855f056e21cc438826310ce02a2002d10d00c643ec08190ab00ca086c083910704a60994472887310de098c44486eb0009099603190fb020642ac0da8107220e14ac10d80df01921b8437182f12202098c439888d0abe186c28185f1288d098e10d8261a5663c22129d0ab221a01fc0839107043603c4388910a80c701fc0328107220e14ac10d80df0192031415a87150ac603c4439887110de42ac96487c3112e018c40d80fd017606fc87f907f1e1608748248035220a046404b85030a16054c88083632302084c4f7423981f203d413b40bb9e163c7486e4021820e441c884852b04a60084882843304723e6407a80f91e1643ec15a82af00e6443487a887310564b2428b80ba8473442408391070a5609843e5887700e608e2130d10904a6008488284330182098478580ff01fa43ec85582b5055e443487a882b0d92140c90994f5295243747fc90bd041e21e2130c107220e14ac13090fb02060862130c21b00e621cc12ed2c91d71087e0c7907e8043041c883852b043e21cc43892c910ce1f0c0108239a1f6040c07f823884b3059c78540218436041c88382b3055e43fc87a82591f3200848808eb904ba3c2a010d4c1209a17c42f9818b004241fa12ec0c90856131c2434259a1ea041c88380f501ee3c2c855910b098205840ad90dd1ff20a8414440bb8176440210fc21b020e441c06f855f0a0e3e6407c821f21f5094e02f8f99049b03d407b82399e1608660b390aa80e7086c083821f220d017e0839107221214ac10d80df00fe017c8248061037e086202fc107220e4424295821b01be032406380c100be42ac07e88af1e1643ec01a80730f7e08ce43b821f9e2a442a10ecf0b006a041c883852b04365f6a02fd109036a01fc08391070a56086c06f805f0433225ca50886f0be2157c28185070431017e0ec821b020e017c78580790ca627c210dc107220e12f488541f39ff207cc88242198bae44120fbc5c9220507ce0c5818f20fe044ca554107820e58720edd0ab1e16056c0b0928d1ff104be11080d4825704bc575812b184106264c6884682a32f440c4815107762f420c4c3ad1a8d05460008c6f060a0db4597414b85f20dd419b933504b1049e582808f0f6d04363af875b19ed0406301977c81af47e400080d700662d32075c23318cd035e130825d0002040406b809101aa5d3cbf540d782021db4075825d049200041c0835301ae02ac086939516a10436563810d000217ac9ca8c56821b1d5c34d8ba081af03ac00081010eda0e041a99395000204043be825d01ae17b40a29009175d0406000810118e21d5c12e899f01aa0faa080c0010eda03acb2080a5070103ae12e8375020205ec06b80ea82030dfc00083b3169903ae00080331689035e000827d016e0932054c6e709c501de388856080631984a8897ef05620ddc33097ef00360ea43b58a67006229642d1821b2fde10a41bb801b0062552c52c4031829636ba014c2f704320ed417682f9075200a42cc90090062257424a942523be151410e40318b320dd41d480d70c6a289a014c01b05da1dac91985c48037006c205810d00360f6c1ef8375075208e401480770cc20ac41d98c0300624e1c0f9407786ea006c1df83df07b60f740868001076a08e4014807701ba1de409f80eb2fa202a2075c2650f6d01de014800106ea0ed40868239027e006c1ee83db03ee19543bc877302020baa014c3b3021a0ea400d83dd07b6288c129401b929a0dd43b5810d01d6006c0f880292afa3ea42ea82570a860372014c375076a0ea41ea9743003607c408680eb070a253420c812704ae540403b91d7284a10cc01496a080ef053c1ba801b03e2) (q (ReplayFast.packedGroup 6 0x23446868767029900e600780352156442c011803911a2109431395ba8073442c0118f990022440400780390082062c7fc803d048a00d485581c511160c5c026842b0312013c02f404da216008c0029103094e205488289b5009e3c2c1a68c050592151c88f40419ff200d485581c5000a07e43bc90d307621edc052910a807300448808059048a003c7cc854f006a42ac002910b0046029401c802f085e10c4216842b2e224414881920b2e8e141c253880f0346116c6d5403980b207140c482c7082610940fc871926cd003e87d801122023e64073807f006a42ac002800104ee013c88596a104e21c5c263910300ca14a4007904902b23fe450a8039027604fc015811308ce41fc14681b7238e0acc87f81c7276100e601a90ab02b2069c7fc400f8022440413b80052d42131c881852921f6442c38b802304e200d4855804f007200047cc854f038a003c7fc803d009a08c42338aed023241fc0c880410a0e441402880630ef21ca457b8c2a80c7118c0d0832c80a307ec9a582de809b00d485581c50022440413b80052d42131c881852921f6442c38b80391f32039c02681fb03f218fc1ff8f1510ea207c170404d806a42ac0089101000209dc00296a104e2442c011800f03163e640089101007243ec002827722161c5cb5084c7220614a47fc803d0082140c1388815220a10b486989c08083039c4c38094801f131c02781112416050450a94db05e6003a01cc00509365a82008c0110966442a008c0111e163e6412e850b0f8a22fa008cf990a16010401c8017009a012c86e8ff9221619c402890fb29ea1e3c3e28011089d01462858041006a42ac01d805110b216c422940518a16039c01a90ab0f8a21cc826855f0316064431f829d20fd00e67cc850b0082039c885803904d243743388051221a1c4403b887310b222ac22985e50d6d014601a90ab2216008c01c803b1f3209a486e86710a1601044db910900a2200442c94bb002208a2028c50b01ce21cc320855e807714b4295910d136e442201cd10b00023e64285843d01ce153c87d8717007241fc01d856110e21f0c826818b0602541c39482df1ff100ee2a785290a4e14ac8819105221210cc291810080731c5c011850b01ce00d48558005007612dc76285650ac24414886863f0a4a14ac01c910921fe0aec5f482cf0316202c87a403b8a16010407388710f86025a01ac0af2272059c785800500960444000807b2f4600d401d939b24ba4efc22b910b004602940c48151017e301201dc1671e160014025807b00020444bd1813b006a0764884803b23a6285488386530c8a50942e793270ece43fc1d783b503d500ee08881671e1600049df97a2806b131c9df402180fe094488680930582200a002c0c1018a00843a08035215600147cc80f51e1600ec0c5816103b63fe4186805105a900ee0028f9901f243ec01d9109006a42ac08391070c8a14ac10d806304661fea031c0051f3202a407c90fb01ea00ec88480352156041c8838021018a2bec20090ff06b6076a002c03b221200d48558107220e1914295821b01be018c2af88710f8602640398ff9006a42ac00280c50316063c0784063820e441c2858063220101ce08391070076442401a90ab0c8a14ac10d80df007a064c0ae910100c659d404a4063800a041c88380c90a06141ca239104806b00d47fc80fd00bf05947854035800a00ec884853120fe06ec06280c7019222f47cc807f01fa3c2c01a810321f6041c883803b221214ac10d80df1d7203843dc82b5055e1f0c88690f5120a025c0319104800b00ec01087470be2181c002818b0042031408f8181062a017c7cc80f501ee076a02fc021000a062c08f80c503020e9487a8083074243fc15e803b2212070402f8f0b01fa42ac0c98ff900960a0202fc107220e00ec884852b043600d47834005800a00ec039400581ca42ac07e810f1f3200ec884815b0172017c10e9103000a44120adc107220e086c01d91090a56043c7cc80e5215603f4785861904ba2232072c021018a056c87f80e5015d057628596752099056e01d9109020e441c0878f9902b62bec20090fb01fe09620adc03b221206d408391070c8a01fc295821b01be1fdc3fd888910ee186c472855f0efa1dfc3878507221a1c2488286c9057a017c44b80652205043e0839107007644242958021018a03e407b90fb215619140da80a901ca43fc2008afb0fee222430c40e582360d6c0a940a981ee03d40ad403b807603f485580a9021e440a057c15d209102a6057910101ea3e640208107220e142cbab885d10ce1f0c054403b815e440408391071e16039401d910281cb172460340af820e441c05785292206172407280bb980e3c2a057c0af004202ec7858167180e0594855835b27be3fe205dc0210e821d1c05d85d501cb10ac263971a817700841ad811b273502be01080c9018e030487f824d1f3202ec85580fd11c23c2c87d82b301ca06e40de907f20920594b938ff9062a02ba072cf0b006a01fc10d80df264502ee87f81671e16013c0b38f0b01fe43ec159824d1f3201fc010821b020e441c06280c102c605747fc90490b924a34881898d00ca107c0eb402181ca3c2c0108f9901ee0862010c0e51e160084083910701764404603844d03ed02ee0df80c10192008406381b1215623840728f0b020e) (ReplayFast.packedGroup 6 0x47e400f804d21221eba026c5790096014402680331422028a028c01f0af257c4025851f0a8a4c2a00fd1f900c2012c028864b10421ca40458087011a008c9fc826704b609a400f8475142e0ce48bd401f867e45ec79a8fb72252001425f801e80a31934028806300ca27f2033c97f22ae2712032c40d077e47e40ec803312a21374497406380a210340e38723058e42841d78d3480a3018c025864d0afe15c483b806126fa014420c8723147650bcbd4870c80a3018411d80510c9a15fc19391f9272a1eba028c0610c9a15fc83b937d00c615c402583af075a18740fc805111ee07141d387bb0535018e32685710afe41dc8fc806100960cd420b83812b4e54940c687af2a1a0ef430e88f72a6d0186342867f0e861cf4030864b00c5018602587210c9a2084006939500c1018e8ec85ce80c30334067870c8097012c2bc872905de0184081804b083219842bc97ef000219f4508872100ea117413a8631077a071c0e1806280c3198402585792fde57c4030800105de19f4508872105f20bec22e8f9523f209d405f8863039e18c41de80638d920c6a030d33500975fbc030804b12fa1bdc38f888313f5012e030804b2fde018cba1817d088227ea031d70b0ae20c42030c04b0cc25dac0308a232e161984bf7974302fa0e7416d406180c2012c00091f90cc21b4c14787290cfa474c1d483810f49018602586612fde0c54b21943503660a92025c6610cfa198433f806103d219840318621079a168402540638cc2032ca88829280c319847f8934b0cfa06ac9c480ca80bf0c4cba8405587ca54da028c20f2a19013607c973c8097181433e91790a2613ac85c930a8093034c05540458b2631b43ab874b008a5e4461686a925cd01163b68c6d0eae00ec4cf404182a6046c1be403f814a267a01ec02f003a091a01dd7eb01d500e60198ba8806b057c77740218792518a00fce9f1d7100460198950801f079c9a0400d8a9a1e44b8e4005806a42ac0068f0b180e05947fc8005038a04440d381f9076208b2006c00f220e474c00680110b7e012c0008038802300340079107006a42ac008864b2212474c880801f093613242bf87792216440c210945510ba215c000813f1ff20b7c02286ab0f6d007e006800f220e24fc7fc8001025617b43bc87b6801b00d4855800f220e004432591d3220200140f781f5003e3fe42df815920920084006807b003200740a98a070ef247542d891032dbe127c1df8dbb1aa636e405287868043003c88391d32202007c7fc85b1002216fc01a90ab0c96442431f849b099215fc88591030842515442e886110ae21f4b9880450bde4b7c3558e30803f062c0079107006a42ac008864b2212474c880893f033a13242b9800120fe440c0dd9455277e2174bd1956d0fc6042c85e8551004205ba008c00f220e474c88080111f3200d4855801f1ff224fc025849b0992000488591030046108401c818b033a41fc9df97a30216045c0889049036e00ec2f8817702de2c5437487e50fd20ffc17392b3103e43ec2468ed1180a0b3c87a403b801e441c01a90ab0ba214fc9024039827e04ec08b85b6803f00d4855800502b241240e29466802300d485581a9006a42ac008800f220e00d4855944d0092165c0008573033204fc8f68ff902b24122007c005007200d4855800f003e07e2007c039001e00d485581c7038a0d9401d944d0b2e4b5c3bc90092a8a0004093813f1ff100ee01a90ab038a02ea00fc03b0c7e00e400f91030a52003c2a78035215600140f8803d1e1612a4076803f0bea57bc28180550abe44044028872807f001401a90ab007200ec0f893b0807b4ec496b403b8072007c8818065001e00d4855800503f607f40d781c30392071c1ff907f221243fc040803b225a2ccc87d403b806a42ac002803903f6071482481fd001e3c2c0ab8ff90766232201cc00f006a06a485540218be6441200fc00f006a42ac00f944d0002019c7fc815920920084bd2854f0b921932010c00f006a42ac002801f289a00040338ff902b2412495d819f20fe020426385bf038a44042d8910b010e07d424a85c9223e257488482ad21f614ac0dd86410e2e2864079401f801e00d4855801180be3fe446480bb07660f1a007c021017600d48558039038e43fc0e49109038641fc06c802120920184007801122023e64073807f000a013c134807b2216000486e849b098e056488180411ff2285400f813f08c25314a2391050a0e142200fc03f01b2039c0c58175102a007c88290f5085a06b201cc0212092003c00891011f32153c01a90ab000a00e460381591e163fe4904910b0936131c01d90ff058e104c1fd81f9007a080201dd103004600ec03080e700fe06f40269109136e44346028261049d013688180e700fe190402084c3220a141cbf04041a21a3014388822a807300d4855800506ca0b1c20981f9040200e401ec7190046442a01cc365000a00d4855841303f20ebc7554021806a42ac0e280112202001401c8153251a00647fc802102ca3c2c263807a80433e6401a90ab038a00e49468ff9007a5c9c83f8191001e054c012803b0032039c2a78005220601940109105102a126c03d84a8804300d485581c5251a3fe401e972720fe06440a9810b0056001402090ff03724a4c87a8021075e0ea40fc4041838a054c01282c70826)))) (q (q (ReplayFast.packedGroup 6 0xe03d80c70006024c07380e50185000e06180df076a00b4042807f010600cc771952500e203b4a868fab000644d2076c0c700f6030c17c974f184501c687c8ee300f600cc04880d500da19845cf81a525da0e4404584f300e1037e03d80c302f600b4063803f13461d6406f86a9072100b606195e30059039e2d480c2805b031c061807b005a024c1d48375005603961d98952805b030c03d817b005a210c2f58a4081bf1dc403d402d80f601f447c801f01560ed4ae880331dc643e41188429005a037c048806d0cc20ea41548c7b173e01c206fc08500fe020c7e2882b1f550366a74897681af20e41d983a9125253941d88920818f2374477807a818700cc49640bf8f5a01ee8fc807a815b00044c740a38102020c4e3912b13c9021e1108f9280f7021c3a8807a810f3fdc05189e9010e2474040807f03be065a043d1f9010d029e1e8868f0d69028e8d783b3129d02664e194e480e30e4403f808300e202647cb8f9d1e1e1a347d140718722022c03f80831f563c3c038409980fe1a3c34a8fc10d921a9a045c08500fe3ef47cf40878002262c04383af139d021e04080831f9d01ee000898a80c30ebc037405d8d56037a025c19b009600041e58b4700ba17745d6405daae62d72025c08f17362ef444d843d0896021a01ac3db181500ae1d983df01120a9a014c0cb03fa43140f0806f1435009609d8019829e1dacbb1802900c2000409f8461004a12148fc85a500ba174c31484c5003200ac073860f087a00ccbc6806b02a22efcabd88e9236a2f6c4a18c36805301840158029000204fc233807a805300040148061029e1dacbb184c7027e1184035803524ba078201ac375029e1552014c061029e1dacbb184c7098a009400c85a50ba6044c092802d000204fc2308467006a0b141ba8a03005209e201ac14f004a00643b5802b01ce07f404581d500d6497452a815113f60a1451e8353009600d434780d8811707f4b6e876b029e0094015849b06320dbc87e832524ba095c045863b021200cc053408b80d607f40458c671b2639f44678d41075a2f2a045c06b02a20cbc343804b046e0acc06b869f1dfe089416e9317103a3b7c76592a3015901ee019978c80c300040c3813e80970c3c072400d80221da474e890d00c227ec03d87232e9e022c33e868500961d140a7800d2979022e0308e9d121a27ec39186d72e9e549492e808b0066026418a83e92b520a8c403860f0c66195c33d8169015602fc5d2409980c2026405140bf97ae17ec5dc40a38146004404590db124d028e74e8061121a27ecba7808b0e5257d420d80bf01f600cc08283370002053c10183272e8e5172006c00d1555022e030829f155d0186030833300220a52044c023011602241eb892a802300048fc80a301c6004430480c280230f4c00840c3814601868fc80e30002004600880230156088403040a38186028c34240c38186028c9df40c3814647e400082212a2a030c0a28b4c8187548c06183af018a1edca8b40c5814a097a061c0c322ae050a061c79d188e455c69440a3818e11ac22c80c5018619944d580a2818711ac22c898d0ed224c40a785a506de174c12b863a814700ac06182430ed211ac22c898d0cca1d2406280a312d2542c564879a818700ac2358459131a031407680a301e2030c41b40f18ed20a2c52340c7818a03b40518769018e291a076c35f154103162358459131a0fa406296dd112225a412180a324f503161f783df077e00048fc84672a4611ac23187690e86279c330867b029e02ac2e9860f0c6618ec03c923911aa21344438a5505ae100c6ba8d7f1b3a16546b340c1818a031c06082fd07ce3f62075c17b1d59039e24a976304161752072cedd02ce40fa070c5a50d79037e000804481bb000404640db95725f24be64035806a40ca06ccf0302be410202dc05b045d034e4af8474819f0abc95440cd8606444ca0440cb80020e0205fce9d026502ee052877081731d64057d22911ba2a34097877081531d2c2819247015648a4ada40a3afde0ac2001c0fb000501160228c788133119c1aa4097a826036a04accb30ea2025455a877b069e324c5a98329075a31fa04ac3bb16a5024e052924c807f2824049803f087e025c04a8d58812f1eac5874095a35e00fe5878ddd0eaa0e0c01f819481270004613405f80be3fc2046c0331685021e9df803880f7121c171909c80ef000403b8b6b077605aa03bc3b316d501d6000816a80e301c47e34073876a0ea478b40678d4a1aa400a4065a18202aa028c6612be5007e02881712a96007a026cb4d1766048c981404b8d0a19f43318a58803f013400f804b2c6a56b432840639d0a0caa030c9dd00cd014600f80510c9d0156b95867e80a3012c02895d52696153416486290e190146a928001003e012c8fc862b0c4e18a43d7818d2a1a014439487230b0a018405f8063047a060c02a8fed02d5018e8fc862900c6014439187290b0a189c315806101ba0544086804b009a1ebc0c682d30dae000430796a107025d941d48221169a01940398d2f1a42323c6a584df151a50ecaec4073a5c2208c8da83230f11019672a8d5111261cb2031c04b08e90186314804b1392014602691f9031a189c315801f05d227ec1a089510156099c13490c502ce3cd2026c01f0af2013450796ed2be24fe402584e8809b) (q (ReplayFast.packedGroup 6 0x15042c78463010209f2015c005000e08342bb85c6803b3b8c2be86d48033001401883a9000a006406a80070cc254b4032899f0eb21d5cb1185e1195500660028231000a001c00c84f12fde169452c4019800e13c400286610ece00043a4831f0422465460c9762800f001c1d48019126e281a00cc385000f001400c80ab01220004110825f000d0066039800501560ea401b8767000219842ac826b00620742009c8eb00ad001e1988076800b0ed402d8007000a004c0608feb0da9004e0bd800105a21d2c923899f24525fac09b940b0a1d001e048800702f6088a003c01305ca53645ea876907be291c00383750069004e1d4802b000e00140758033025a00043b38012800f001423b83850086001456780412cb500161d983a9000e00640028937228a18a436a813d20c500663a5876d000a05ec00482d125cd001e002817b2b0900161ef942f070a021c0038019000a3fb200cc2e5014a22b40008019007a00740178433044e128c28e403d85ca0294243802f915a0dd48b784a522f50066052806b007a03bc1ba84871535001e1c294d905ca22b400087fd000e01ac01e80ef04d23072003d4d905920e143fe8087285e0f7c1728769115a001c0178317090e02247998f58800f0e141d4801900560b9400e848729b20b243fe83df0ed2291c00392d7009e03fc3634007882a001a00cd4d905920e143fe8087285e0f7c172876900e607345ff802b148e13c414c809d131a0224799821500320342044c1d30955021e1ef80e306ea0222009c5990025021600081d10a01020e5a98a85172e2b8c5c54081817a14d203fc17f012d01f63918a4b0f2901ee04a8be480ef01dc04685e714d2257c61440778e96024492388dd00ae20643b8406980662dda006c6610cfa01a4b9f954b0dea052433097ef003e1d9c28a800d0dde5dfc16683f308de0a444f14067828e02aa02dd1cf00af019c02d8057277e10f48698125287e02ec399872f014a49340009241141a31a2033c05b00ae50fc052924d2f2202dc00082210bda0314618405b8066016c052924d01761d5c458405b80b6029405d977701420d0c8a2405b80b6015c00f84770a19016e01980a501761d5c9268bd280af17ac01980bb0eae2ef2009c21300b6015c2dd40038006004a02fc0030f4100ae1ba802a80930b0c23a402d847609f2005c0b9248d00165f486e8800701ec05f88db01be02fc46d807b000601f401683ad1249000e016807b0006001403089a2800b000c4d3804900f6007c4d085e70bba26644af899a800702fc47d88db009201ec00183ff0eda1d643b8805f0792558c36b800b0d1e019cba8848301960012005c0bf0006213441880490d72002c05a80b30dda22ec965936301d20d1a033c07b017e236c3ac877110622e84347961b00cd017e03d80bf11b61d643b883910d52017c01683ad000601241ff89531266092c161405f80f602fc46d83911742012452b96c5128d00b603d802d00ee02fc46d89d3009201fc4e386f500be0e445d089be80ff01ec0168077132602fc46d807d8eb2039a03bc0bf11b6012403d8003010601dc3ac87810ee20b5c03e80ad00025d3c043898480fb020c03d800300ee02047c98221017e1d643c082d710625d1412483ff0eda08d203bc0bf11b601ec049800112ae539404180811f26088441f807b01aa16ac4d1402d817e236c03d802d249a01dc0408083000601ec3aa838f0dae02fc42692f705ae1c4c39189a680ef0204041800300f61d541c780bf11b620c402486b9001602d405997450f02029c926402d805a20f43f980bf11f6000c4c995630dae01ec03f807700963d544df807d121101fe05f88fb0006264cab186d711b601ec926807f00fa26fc35586af138e57544d9407d809219844be975100aa552caad807c80ff02fc46d807b0006264c92688fb2ac6213403789bf003e5a6c38989c6805b02fc46d807b0006264c92688fb2ac61b5c426804907fe00b403f866112fa5d4402a954b2ab601f44848ae32d3601dc389801f014501f603d807d132a17944dc407f80020362038c01f00190126063807b01be11d2001c04900060e42024c07100f6030c072817b13461d6406382f4800701c403d80c301ca05ec0018a6113461d6402480c70ee207fc354809e8007030c02480710006035c47d80e500f605ec51b80c7249a0e44354803f21f2210c36b9121148100b603d80c70059012602480c30766251a038c04900f601c403f822104fa02dc00a85e1145901fe000804900e22614061808101063e4c1d489c680e3000c061807b1dc643e4019807100fe029403691d123b24bb41c88b9f011501fe0618ee3006601c487c808500fe020c04c90c71f5631347e24099818643e477185412a4a00cc001807d010a020c4b9814b01da1404a86913480e301ec042807f01aa02ac342851325da3f12033c00112ed012603d80c701ce01c403d400381860ea403d80e500021d2c04080830006255c4ad830b1f71000e03d80c301ca05ec00180c700920dec03389bf148202642ee8125229a287a033c00301ca01ec033875901e2271ca7280af107503c6063807b01cf1dc4043c6a50721019e04080831f9e264a024c07b0102020c1c896110ee20244352806714ae271c043804881cb031c03d80df814a024e3b880718eae0e42016cba10721) (ReplayFast.packedGroup 6 0x82015c007009900a60038150804f001c1394023800e1eda00fc007129500760038a928037001c5d94019800e2f6a00bc007178100560038b808027001c5eb4011800e2f7a007c00716e100360038b628017001c5a64009800e2f6c5eb86db17bd001e004805b000e034c00c40098e96004c00680330022002c0048b5a801b0064019800d002a002c0074015800e003400583af0e96491c02d9229295a5642008c05b000e00647a48485002200cc00090d303960ed40f1806a801b5e44003c033003a001c19f8017135e0472003c00d014a001c48a400d80b6007400b83450239001e2f28007176a003403483a9002e00745a5800d00d20ed4000801b023a08843e08014801b2d2c00e800d0bda00145ab801d04fa08840628016801b198401580170eaa007c19f80af079220ec42788fd080a558ca7681d90dae183cba8897d0ca609ec8d8811d044208c4471800d00da349c03f91d0803b002c2f28baa802f0004005826d002e00b400c4017800217945a04015951a4b840314011a0120062006c755151a0074471400b8016016c0cd400b8016016c0bd400b8e96004c00a80110cda009c00b86ab001a002c5b04017802a081c4cf4015802e0052008c0110f5a008c46d88fb00ae006423a804b0afe023c0149611005e19345d0860f116205e43c2402f83ca439a014c00706f6026c08a97870a8a511c2db40278022016c01383b90271009e3b6805c8017002c5bf4023875e0042010c033179500662f68004802b016c025401180b601ba004c33f00de0044035822100120004a528c1280230cfc03780090eb200440008c13060617ac6c0801521a60494514929e80230cfc037800915be004400ac5e500d100466c8875920120014358877111b62094a0580011825002619f876d001200540038011003250fc0144019800e1aa48048004802300cc03582210eda00043a580190022574c01d401180d6088419f88e30021006600a833f0091005600a833f00de1d2c00c80150eb21d2c01088eb067e01bc3ac8771047e28a480482171cbd00863b68370803301ac11080012ba631a2004c7d1067e11d400a8023067e01bc7398a51067e01bc739800118c2001c3b6874b00124024bb8806a802b1d643a592e7067e000400c84750eda005401082d7004e00bc12487230dae00c4207402f86060b5c1e4951b1305009e19f806f0032000463040218e1e0f2435c833f00de1d64a3280212d36213c4198027057e586c63040278a721bb445d88ab0bda1aca00ac74b07360f2400a833f00de00043b6802e80330cfc01383c90eb21db4000801900425a6c36b884f11ba20cc92686a90d1e0014b0d95d50075006600c80050d521f4200cc2d700020f2400c833f00de1db49a5802f964e57ac022402787921d6403784750eda1f440138b1900022a9c01782490d1e518c20782d70063088411a402f86060f243ac85190c860cf2013c6a9000a009c0358221005e50744268825151a17ac06e402f80025714794402787924024000802715c6239c2ee884b0c2246d40b98e10804f023401c8a4f0262208c06691b50d1e1e0a00ec823104a46d442688b90f05006635283f6802b1c4c0c2400d979a1aac5ee400b8e9a1dec4169239106250241e4971902aa48f2002d1f90872009c00284390032016c21c40058872016c00086610872002c006801f0f5e01ec00280150172213ca888082802b063459f400b8872000400a8005001600740178007026a088411d8b3f172e238c2078713229d00be21c866100ca0004005801d04762cfc05495f31709007600b807a8017002c5a984390cc20004005807b000e08ec032400b887200043a5800b015608ec0ee8b3e801710e400080510e96002ca7b40058872000400286610e9654440058b3e800b01ec0028c92803300fc0308120800f009c00e802f000e1d9c000805b003200c4037808d0072334c72d8b191cae04c4352949a80631db401885dd01b500c6018806f05a22d22018c06f071100be017801d000a01d2017c9110cc21d9cbf7802f01620154aa589e2805f19843b397ef00aa19f44f1839925a500ae1208066804f016c23a401d875e001c02d804b003a009c02d84750f92016c01383bb08ea5fbc33080ab0ab213dc52c863302ed009e1dd802a803b0074013876d28a6036c35285dd1cb500ae3b68007003a016c025802b00b611d4bf78661000200bc3b393851fe25ebc9c3975104d61bfc8ca822701c22962017c05b08ea1d9c380802f02da5d42017c05b07761db4003801d009600ae01380db0bba2eea013c04b1595007602d836080331bd47f5807c802f005c0118a06802f016c8e7877127fa281a003c05b000e0ebc0028128800f016c0038475205a281a003c0010066001c02d801104aa000400f876d008a1a945a3401180de003e0008b44800f01ac11080c5000200cc0358475140e009c00b97ef048d00160198005000e006400782e507be5364038838500220dd446b95012866171a007c3a9000e24dc0078b230c524e542068a20801f0014003801d001e00ac231807909ad00ae00e8005000e01cc3b383a90032003c06480850061003e00e8005000e0ea449b807300320ed43b3800f005600bc018d21f01222602017c547010900ae23191950e8a014c44a401d800a001c1d48937003a0ed4039802b001e))) (q (ReplayFast.packedGroup 3 0x3c01780270036007c190875100220024923802b11d2490417f88a7087a011c8da8737060e0c241108395000e19c4221800300522194a9f94550d310036006802f0ea2003c0138f9080131c3c0048013005e003c00d80270052007400f8751070611f44f9930305fe0aac45b83070612011ca1083a90846005402f881325f2033c15c827e801f16642dc91f9006600040928021000249748698033004a04940074025875e434c01293be804746bc000802307660ea4007c00b27b6003a017c001001500b67a1800e804746bc1da94ad0002008a002c5e30009009602c80248043002cb16800c802700cc0094007800e) (q (ReplayFast.packedGroup 1 0xeec00d83bb075e00b2001c033075e003c00183a9002a006c00e801903be1714589884d08120b5c9a580048007000c0069697002e003c2ef801a8007) (ReplayFast.packedGroup 0 0x8fc800f00460004002800302d5001600080330016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40887 : (runProg 6 (evenMask 217) (s40887,get4 s40887 0) p40887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h107 h115 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s40887 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R Z7108 u28 28),(R u1 Z4 1)⟩,⟨(R Z809 u76 76),Z4500,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1614,(R Z5335 u115 115),Z1614,Z1614⟩,⟨Z2334,Z5740,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3735,Z7323,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u22 22),(R Z4921 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1766,Z5420,Z1766,Z1766⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5864 u115 115),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z3886,(R Z7589 u28 28),(R u71 Z367 71)⟩,⟨Z1235,Z5013,Z1235,Z1235⟩,⟨Z1923,Z5515,Z1923,Z1923⟩,⟨Z2866,(R Z6791 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z646,Z4298,Z7770,Z646⟩,⟨(R Z1443 u76 76),(R Z5245 u22 22),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2074,Z5632,Z2074,Z2074⟩,⟨(R (R Z3232 u61 61) u64 64),Z6923,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,Z7149,(R u65 Z26 65)⟩,⟨Z864,Z4568,Z864,Z864⟩,⟨(R u1 Z1663 1),Z5353,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2428 107),Z5772,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z293,Z3782,(R Z7386 u116 116),Z293⟩,⟨Z1108,Z4942,Z1108,Z1108⟩,⟨Z1821,Z5441,Z1821,Z1821⟩,⟨Z2668,(R Z6533 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z431 65),(R Z4191 u22 22),(R Z7645 u28 28),(R u65 Z431 65)⟩,⟨Z1288,Z5040,Z1288,Z1288⟩,⟨(R (R Z1975 u110 110) u118 118),Z5540,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6826,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z681 94),Z4343,(R Z7801 u116 116),(R u94 Z681 94)⟩,⟨Z1485,(R Z5264 u22 22),Z1485,Z1485⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5650,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,(R Z6969 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3608,Z7201,(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z4651,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1718,(R Z5377 u115 115),Z1718,Z1718⟩,⟨(R u44 Z2459 44),(R Z5818 u115 115),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u71 Z318 71),Z3825,(R Z7447 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z4964,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1837,Z5466,Z1837,Z1837⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6738 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4232 u22 22),(R Z7694 u28 28),(R Z490 u76 76)⟩,⟨Z1352,(R Z5198 u22 22),Z1352,Z1352⟩,⟨(R u71 Z2013 71),Z5575,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2957 121),Z6856,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4400,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,(R Z5296 u22 22),Z1554,Z1554⟩,⟨(R u107 Z2226 107),(R Z5682 u115 115),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3372,Z7021,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3647,Z7259,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),Z4691,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1749,(R Z5403 u115 115),Z1749,Z1749⟩,⟨(R u121 Z2538 121),(R Z5844 u115 115),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z335 7),Z3862,Z7495,(R u7 Z335 7)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z4986 u115 115),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z1893,Z5495,Z1893,Z1893⟩,⟨Z2832,Z6766,Z2832,Z2832⟩⟩,⟨⟨(R u12 Z557 12),Z4264,(R Z7742 u28 28),(R u12 Z557 12)⟩,⟨Z1385,(R Z5219 u22 22),Z1385,Z1385⟩,⟨Z2053,Z5597,Z2053,Z2053⟩,⟨(R u121 Z3045 121),Z6887,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4452 u115 115),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1588,Z5313,Z1588,Z1588⟩,⟨(R u44 Z2256 44),(R Z5698 u115 115),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3441,Z7067,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3503,Z7122,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4506,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5340,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5746 u115 115),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3750,Z7347,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,(R Z4927 u22 22),Z1058,Z1058⟩,⟨(R Z1787 u43 43),Z5425,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2617,(R Z5868 u115 115),Z2617,Z2617⟩⟩,⟨⟨Z386,Z4067,(R Z7594 u28 28),Z386⟩,⟨(R u57 Z1245 57),Z5018,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1931,Z5519,Z1931,Z1931⟩,⟨Z2875,Z6806,Z2875,Z2875⟩⟩,⟨⟨Z651,Z4306,Z7776,Z651⟩,⟨Z1464,(R Z5250 u22 22),Z1464,Z1464⟩,⟨Z2078,Z5636,Z2078,Z2078⟩,⟨(R Z3237 u61 61),Z6934,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R Z7161 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4576,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u1 Z1677 1),(R Z5358 u115 115),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u107 Z2433 107),Z5776,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨Z297,Z3789,Z7405,Z297⟩,⟨(R u94 Z1119 94),(R Z4947 u115 115),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1825,Z5448,Z1825,Z1825⟩,⟨Z2674,(R Z6665 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z446,(R Z4199 u22 22),(R (R Z7650 u28 28) u116 116),Z446⟩,⟨(R Z1312 u28 28),Z5045,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u7 Z1984 7),Z5549,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6833,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z692 94),Z4360,(R Z7830 u116 116),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5270 u22 22),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u121 Z2128 121),Z5659,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,Z6976,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R Z7217 u28 28),(R u65 Z62 65)⟩,⟨Z917,Z4662,Z917,Z917⟩,⟨Z1726,Z5381,Z1726,Z1726⟩,⟨(R (R Z2478 u46 46) u64 64),Z5826,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3829,Z7454,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z4969,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1851,Z5470,Z1851,Z1851⟩,⟨Z2761,Z6748,Z2761,Z2761⟩⟩,⟨⟨(R Z519 u43 43),(R Z4244 u22 22),Z7712,(R Z519 u43 43)⟩,⟨(R Z1363 u28 28),(R Z5204 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u71 Z2021 71),(R Z5580 u115 115),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6863,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z740 71),Z4412,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1560,(R Z5300 u22 22),Z1560,Z1560⟩,⟨(R u107 Z2233 107),Z5686,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3378,Z7038,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,Z7278,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4700 u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1753,Z5407,Z1753,Z1753⟩,⟨(R u121 Z2551 121),Z5850,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3873,(R (R Z7529 u28 28) u116 116),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),Z4990,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1898,(R Z5499 u115 115),Z1898,Z1898⟩,⟨Z2842,Z6772,Z2842,Z2842⟩⟩,⟨⟨Z599,Z4268,(R Z7748 u28 28),Z599⟩,⟨Z1390,(R Z5223 u22 22),Z1390,Z1390⟩,⟨Z2058,Z5609,Z2058,Z2058⟩,⟨(R u121 Z3057 121),(R Z6891 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u12 Z777 12),Z4463,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1592,Z5319,Z1592,Z1592⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5702,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3447,(R Z7072 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R Z7131 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4512,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,Z5345,Z1638,Z1638⟩,⟨Z2404,Z5762,Z2404,Z2404⟩⟩,⟨⟨Z265,Z3756,(R Z7357 u28 28),Z265⟩,⟨Z1067,(R Z4934 u22 22),Z1067,Z1067⟩,⟨(R Z1791 u43 43),Z5430,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2621,Z6005,Z2621,Z2621⟩⟩,⟨⟨(R u65 Z415 65),Z4084,Z7599,(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R Z5031 u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5525,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2884,Z6811,Z2884,Z2884⟩⟩,⟨⟨Z657,Z4313,Z7782,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5254 u22 22),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2082,Z5640,Z2082,Z2082⟩,⟨Z3257,Z6939,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7188,(R u65 Z34 65)⟩,⟨(R u84 Z894 84),Z4582,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),Z5362,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2438 107),(R Z5780 u115 115),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u7 Z306 7),Z3801,Z7426,(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),Z4952,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z1829 44),Z5452,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2683,Z6718,Z2683,Z2683⟩⟩,⟨⟨Z459,(R Z4206 u22 22),Z7673,Z459⟩,⟨(R u94 Z1320 94),(R Z5050 u115 115),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u7 Z1992 7),Z5566,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6843 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4374,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5274 u22 22),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u44 Z2151 44),Z5666,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3335,(R Z6993 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7229,(R u65 Z66 65)⟩,⟨Z943,(R Z4674 u115 115),Z943,Z943⟩,⟨Z1736,Z5395,Z1736,Z1736⟩,⟨(R (R Z2504 u110 110) u128 128),Z5833,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z3837,Z7462,(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z4976,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1867 u116 116),Z5486,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6752,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4248 u22 22),Z7722,(R u107 Z538 107)⟩,⟨Z1370,(R Z5209 u22 22),Z1370,Z1370⟩,⟨Z2031,Z5586,Z2031,Z2031⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6868,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4416,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R (R Z5305 u22 22) u115 115),Z1574,Z1574⟩,⟨(R (R u107 Z2237 107) u108 108),Z5690,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3385,Z7053,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3690,Z7296,(R u12 Z152 12)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4706 u115 115),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1758,(R Z5411 u115 115),Z1758,Z1758⟩,⟨Z2576,(R Z5855 u115 115),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z343 7),Z3877,Z7552,(R u7 Z343 7)⟩,⟨Z1222,(R Z4997 u115 115),Z1222,Z1222⟩,⟨Z1903,Z5504,Z1903,Z1903⟩,⟨Z2850,Z6781,Z2850,Z2850⟩⟩,⟨⟨Z623,Z4285,(R Z7753 u28 28),Z623⟩,⟨Z1421,(R Z5233 u22 22),Z1421,Z1421⟩,⟨Z2064,Z5613,Z2064,Z2064⟩,⟨(R (R Z3093 u28 28) u64 64),Z6895,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z794,Z4485,Z794,Z794⟩,⟨Z1598,Z5323,Z1598,Z1598⟩,⟨Z2295,Z5707,Z2295,Z2295⟩,⟨Z3454,Z7076,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,Z7138,(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4561,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u94 Z1646 94),Z5349,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2423 u43 43),Z5767,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R Z271 u22 22),Z3775,Z7371,(R Z271 u22 22)⟩,⟨Z1074,Z4938,Z1074,Z1074⟩,⟨(R Z1814 u115 115),Z5436,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2634,Z6325,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z424 65),Z4112,Z7620,(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5036,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1963,Z5529,Z1963,Z1963⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6819 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4323,(R Z7789 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1478 94),(R Z5258 u22 22),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5645 u115 115),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6961 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R Z7192 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z4628,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),Z5372,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2444 107),Z5784,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u7 Z314 7),Z3818,Z7438,(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z4956,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z1833 44),(R Z5459 u115 115),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2719,Z6725,Z2719,Z2719⟩⟩,⟨⟨Z486,(R Z4214 u22 22),(R Z7689 u28 28),Z486⟩,⟨Z1328,Z5054,Z1328,Z1328⟩,⟨(R u7 Z1997 7),Z5570,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6849,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4383,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5290 u22 22),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5670,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3352,Z7003,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,Z7242,(R u65 Z70 65)⟩,⟨(R Z969 u115 115),Z4684,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1741,Z5399,Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z5839,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z331 71),Z3858,Z7476,(R u71 Z331 71)⟩,⟨Z1191,Z4981,Z1191,Z1191⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨Z2826,Z6757,Z2826,Z2826⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z4256,(R Z7736 u28 28),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1377,(R Z5215 u22 22),Z1377,Z1377⟩,⟨Z2042,Z5592,Z2042,Z2042⟩,⟨(R u57 Z3022 57),(R Z6876 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z758,Z4424,Z758,Z758⟩,⟨Z1583,(R Z5309 u22 22),Z1583,Z1583⟩,⟨(R u107 Z2241 107),Z5694,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3425,Z7059,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3710,Z7300,(R u84 Z186 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4722,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1762,Z5415,Z1762,Z1762⟩,⟨(R Z2586 u54 54),Z5860,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3881,Z7572,(R u71 Z363 71)⟩,⟨(R u84 Z1226 84),Z5002,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1919,Z5509,Z1919,Z1919⟩,⟨Z2855,Z6785,Z2855,Z2855⟩⟩,⟨⟨Z635,Z4292,(R Z7758 u28 28),Z635⟩,⟨(R u84 Z1429 84),(R Z5241 u22 22),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2070,Z5626,Z2070,Z2070⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z6900,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z805 u76 76),Z4492,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1603,Z5328,Z1603,Z1603⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,Z7112,(R u1 Z5 1)⟩,⟨(R Z810 u76 76),Z4502,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5337,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2336,Z5741,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3737,Z7326,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u22 22),(R Z4924 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1768,Z5421,Z1768,Z1768⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5865 u115 115),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z3966,(R Z7590 u28 28),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5014,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1924,(R Z5516 u115 115),Z1924,Z1924⟩,⟨(R Z2872 u115 115),Z6792,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨Z647,Z4300,Z7771,Z647⟩,⟨Z1447,(R Z5246 u22 22),Z1447,Z1447⟩,⟨Z2075,(R Z5633 u115 115),Z2075,Z2075⟩,⟨(R (R Z3233 u61 61) u64 64),Z6924,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,Z7152,(R u65 Z27 65)⟩,⟨Z873,(R Z4570 u115 115),Z873,Z873⟩,⟨(R u1 Z1666 1),Z5355,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z5773,Z2429,Z2429⟩⟩,⟨⟨Z294,Z3783,(R Z7397 u116 116),Z294⟩,⟨(R u94 Z1110 94),Z4944,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1822,Z5442,Z1822,Z1822⟩,⟨Z2669,(R Z6545 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z436,(R Z4192 u22 22),(R Z7646 u28 28),Z436⟩,⟨Z1296,Z5041,Z1296,Z1296⟩,⟨(R (R Z1976 u110 110) u118 118),Z5544,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6828,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z684 94),Z4347,(R Z7817 u116 116),(R u94 Z684 94)⟩,⟨Z1487,(R Z5265 u22 22),Z1487,Z1487⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5652,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,Z6970,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,Z7204,(R u1 Z43 1)⟩,⟨Z909,Z4652,Z909,Z909⟩,⟨Z1720,Z5378,Z1720,Z1720⟩,⟨(R u44 Z2461 44),Z5821,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u71 Z319 71),Z3826,(R Z7450 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z4965,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z1838 44),Z5467,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6739,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z491,(R (R Z4236 u22 22) u115 115),(R (R Z7695 u28 28) u116 116),Z491⟩,⟨Z1358,(R Z5201 u22 22),Z1358,Z1358⟩,⟨(R u71 Z2016 71),Z5576,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),Z6857,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4403 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1556,(R Z5297 u22 22),Z1556,Z1556⟩,⟨(R u107 Z2228 107),Z5683,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3373,Z7022,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3649,Z7266,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),Z4692,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1750,Z5404,Z1750,Z1750⟩,⟨(R u121 Z2541 121),(R Z5845 u115 115),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3864,Z7506,(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),Z4987,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1894,Z5496,Z1894,Z1894⟩,⟨Z2834,(R Z6769 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z4265,(R Z7743 u28 28),(R u44 (R u12 Z559 12) 44)⟩,⟨Z1386,(R Z5220 u22 22),Z1386,Z1386⟩,⟨Z2055,Z5598,Z2055,Z2055⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6888,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z772,Z4456,Z772,Z772⟩,⟨Z1589,Z5314,Z1589,Z1589⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z5699 u115 115),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3443,Z7069,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3505,(R Z7128 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4507,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u94 Z1634 94),Z5341,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5748,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3752,(R Z7353 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,(R Z4930 u22 22),Z1060,Z1060⟩,⟨Z1788,(R Z5426 u115 115),Z1788,Z1788⟩,⟨Z2618,Z5869,Z2618,Z2618⟩⟩,⟨⟨Z387,Z4068,(R (R Z7595 u28 28) u116 116),Z387⟩,⟨(R u57 Z1248 57),Z5019,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1937,Z5520,Z1937,Z1937⟩,⟨(R Z2876 u115 115),(R Z6808 u28 28),(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨Z652,Z4307,Z7777,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5251 u22 22),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2079,Z5637,Z2079,Z2079⟩,⟨Z3254,(R Z6936 u28 28),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,Z7162,(R u65 Z31 65)⟩,⟨(R Z888 u20 20),Z4578,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1689 65),Z5359,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2434 107),Z5777,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z298,Z3795,(R Z7413 u28 28),Z298⟩,⟨(R Z1125 u118 118),Z4949,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z1826 44),(R Z5449 u115 115),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2677,Z6713,Z2677,Z2677⟩⟩,⟨⟨(R u12 Z452 12),(R Z4200 u22 22),Z7654,(R u12 Z452 12)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5046,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u7 Z1986 7),Z5550,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),(R Z6839 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u94 Z695 94),Z4362,Z7841,(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5271 u22 22),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨Z3328,(R Z6980 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7218,(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z4666,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1729,Z5390,Z1729,Z1729⟩,⟨Z2489,(R Z5829 u115 115),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z324 71),Z3830,Z7455,(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z4972,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1857,Z5471,Z1857,Z1857⟩,⟨Z2764,Z6749,Z2764,Z2764⟩⟩,⟨⟨Z531,(R Z4245 u22 22),Z7718,Z531⟩,⟨(R Z1364 u28 28),(R Z5205 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u71 Z2022 71),Z5582,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6864,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4413,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1562,(R Z5301 u22 22),Z1562,Z1562⟩,⟨(R u107 Z2234 107),Z5687,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3380,(R Z7043 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,Z7280,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4702 u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1754,(R Z5408 u115 115),Z1754,Z1754⟩,⟨(R Z2556 u115 115),Z5852,(R Z2556 u115 115),(R Z2556 u115 115)⟩⟩,⟨⟨(R u7 Z340 7),Z3874,Z7533,(R u7 Z340 7)⟩,⟨Z1217,Z4992,Z1217,Z1217⟩,⟨Z1899,(R Z5500 u115 115),Z1899,Z1899⟩,⟨Z2843,Z6773,Z2843,Z2843⟩⟩,⟨⟨Z609,Z4272,(R Z7749 u28 28),Z609⟩,⟨Z1391,(R Z5228 u22 22),Z1391,Z1391⟩,⟨Z2059,Z5610,Z2059,Z2059⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6892,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z778,Z4464,Z778,Z778⟩,⟨Z1594,Z5320,Z1594,Z1594⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5703,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3449,Z7073,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R Z7132 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4536 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1640,Z5346,Z1640,Z1640⟩,⟨Z2411,(R Z5763 u115 115),Z2411,Z2411⟩⟩,⟨⟨(R Z268 u22 22),Z3757,(R (R Z7360 u28 28) u116 116),(R Z268 u22 22)⟩,⟨Z1070,(R Z4935 u22 22),Z1070,Z1070⟩,⟨(R u107 Z1793 107),Z5431,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2622,Z6029,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z418 65),Z4100,Z7606,(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5032,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1951,Z5526,Z1951,Z1951⟩,⟨Z2885,Z6812,Z2885,Z2885⟩⟩,⟨⟨Z663,Z4315,Z7784,Z663⟩,⟨(R u94 Z1474 94),(R Z5255 u22 22),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2083,Z5641,Z2083,Z2083⟩,⟨(R (R Z3258 u125 125) u128 128),Z6940,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7189,Z35⟩,⟨Z897,Z4584,Z897,Z897⟩,⟨(R u65 Z1698 65),Z5366,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2439 107),(R Z5781 u115 115),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R u7 Z309 7),Z3803,Z7428,(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z4953,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1830,Z5453,Z1830,Z1830⟩,⟨(R Z2689 u20 20),(R Z6721 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z473,(R Z4207 u22 22),Z7675,Z473⟩,⟨Z1322,Z5051,Z1322,Z1322⟩,⟨(R u7 Z1993 7),(R Z5567 u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6845 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4375,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5275 u22 22),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R Z2161 u46 46),(R Z5667 u115 115),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3339,(R Z6995 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,Z7230,(R u65 Z67 65)⟩,⟨(R u84 Z944 84),(R Z4676 u115 115),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1738,Z5396,Z1738,Z1738⟩,⟨(R (R Z2505 u108 108) u128 128),Z5836,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z3839,Z7468,(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z4977,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5488,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6753,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4251 u22 22),(R Z7733 u28 28),(R Z540 u76 76)⟩,⟨Z1372,(R Z5210 u22 22),Z1372,Z1372⟩,⟨Z2033,Z5588,Z2033,Z2033⟩,⟨Z3018,Z6869,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z749 71),Z4419,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1577,(R (R Z5306 u22 22) u115 115),Z1577,Z1577⟩,⟨(R (R u107 Z2238 107) u108 108),Z5691,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3386,Z7055,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3691,(R Z7297 u28 28),(R Z164 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4708 u115 115),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1759,Z5412,Z1759,Z1759⟩,⟨(R Z2581 u54 54),(R Z5856 u115 115),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z344 7),Z3878,(R Z7555 u116 116),(R u7 Z344 7)⟩,⟨Z1223,Z4999,Z1223,Z1223⟩,⟨Z1905,Z5506,Z1905,Z1905⟩,⟨Z2851,Z6782,Z2851,Z2851⟩⟩,⟨⟨Z625,Z4286,(R Z7754 u28 28),Z625⟩,⟨(R u84 Z1422 84),(R Z5234 u22 22),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2067,Z5614,Z2067,Z2067⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z6896,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z799,Z4486,Z799,Z799⟩,⟨Z1600,Z5325,Z1600,Z1600⟩,⟨Z2310,(R Z5712 u115 115),Z2310,Z2310⟩,⟨Z3456,Z7081,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,Z7139,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4562,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1649,Z5350,Z1649,Z1649⟩,⟨Z2425,Z5768,Z2425,Z2425⟩⟩,⟨⟨(R Z272 u22 22),Z3776,Z7377,(R Z272 u22 22)⟩,⟨Z1075,Z4939,Z1075,Z1075⟩,⟨Z1818,Z5437,Z1818,Z1818⟩,⟨Z2635,(R Z6341 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z427 65),Z4114,(R Z7621 u116 116),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5037 u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5530,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6820,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4331,Z7790,(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1479 94),(R Z5261 u22 22),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u121 Z2115 121),(R Z5646 u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3263 u125 125),Z6962,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,Z7193,(R u1 Z39 1)⟩,⟨(R u84 Z903 84),(R Z4632 u115 115),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),Z5374,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2446 107),Z5786,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R Z7444 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z4960,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1834,Z5462,Z1834,Z1834⟩,⟨Z2735,Z6732,Z2735,Z2735⟩⟩,⟨⟨(R Z487 u76 76),(R Z4216 u22 22),(R Z7690 u28 28),(R Z487 u76 76)⟩,⟨(R u94 Z1331 94),Z5055,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u71 Z2007 71),Z5571,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6850,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z720 7),Z4384,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5292 u22 22),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5671,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3353,Z7010,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R Z7248 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z4686,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1743,Z5400,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z5840,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3859,(R Z7477 u116 116),(R u71 Z332 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4983,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z1873,Z5492,Z1873,Z1873⟩,⟨Z2827,Z6758,Z2827,Z2827⟩⟩,⟨⟨(R u12 Z551 12),Z4259,(R Z7738 u28 28),(R u12 Z551 12)⟩,⟨Z1379,(R Z5216 u22 22),Z1379,Z1379⟩,⟨Z2044,(R Z5593 u115 115),Z2044,Z2044⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z761,Z4440,Z761,Z761⟩,⟨Z1584,(R Z5310 u22 22),Z1584,Z1584⟩,⟨(R u44 Z2253 44),Z5695,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3427,Z7060,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3713,Z7301,(R Z189 u76 76)⟩,⟨Z1023,Z4724,Z1023,Z1023⟩,⟨Z1763,Z5417,Z1763,Z1763⟩,⟨Z2596,Z5861,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z364 71),Z3882,(R Z7578 u28 28),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),Z5009,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1920,Z5511,Z1920,Z1920⟩,⟨Z2859,Z6786,Z2859,Z2859⟩⟩,⟨⟨Z638,(R Z4293 u115 115),(R (R Z7761 u28 28) u116 116),Z638⟩,⟨(R u84 Z1431 84),(R (R Z5242 u22 22) u115 115),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2071,(R Z5627 u115 115),Z2071,Z2071⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6911,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4494 u115 115),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1604,Z5330,Z1604,Z1604⟩,⟨(R (R Z2319 u46 46) u61 61),Z5730,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3475,Z7098,Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R Z7118 u28 28),(R u1 Z6 1)⟩,⟨Z811,Z4504,Z811,Z811⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5338,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5744 u115 115),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3738,Z7337,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u22 22),(R Z4925 u22 22),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1771,Z5423,Z1771,Z1771⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5866 u115 115),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4056 u22 22),(R Z7591 u28 28),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),Z5015,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1925,Z5517,Z1925,Z1925⟩,⟨(R Z2873 u115 115),(R Z6796 u28 28),(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨Z649,Z4303,(R Z7774 u116 116),Z649⟩,⟨Z1459,(R Z5247 u22 22),Z1459,Z1459⟩,⟨Z2076,Z5634,Z2076,Z2076⟩,⟨(R (R Z3234 u61 61) u64 64),Z6925,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,Z7158,(R u65 Z28 65)⟩,⟨Z884,(R Z4571 u115 115),Z884,Z884⟩,⟨(R u1 Z1668 1),Z5356,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2430,(R Z5774 u115 115),Z2430,Z2430⟩⟩,⟨⟨Z295,Z3784,Z7399,Z295⟩,⟨Z1114,Z4945,Z1114,Z1114⟩,⟨(R u44 Z1823 44),Z5444,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2671,Z6597,Z2671,Z2671⟩⟩,⟨⟨Z440,(R Z4195 u22 22),(R Z7647 u28 28),Z440⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5042 u115 115),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z1977,(R Z5546 u115 115),Z1977,Z1977⟩,⟨(R (R Z2927 u116 116) u118 118),Z6830,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z689,(R Z4352 u115 115),Z7822,Z689⟩,⟨Z1490,(R Z5266 u22 22),Z1490,Z1490⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5655,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,(R Z6972 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,Z7206,(R u1 Z44 1)⟩,⟨Z910,(R Z4653 u115 115),Z910,Z910⟩,⟨Z1723,Z5379,Z1723,Z1723⟩,⟨Z2463,(R Z5823 u115 115),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z320 71),Z3827,(R (R Z7451 u28 28) u116 116),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z4966,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1845,(R Z5468 u115 115),Z1845,Z1845⟩,⟨Z2757,Z6741,Z2757,Z2757⟩⟩,⟨⟨(R Z492 u76 76),(R Z4240 u22 22),Z7699,(R Z492 u76 76)⟩,⟨Z1359,(R Z5202 u22 22),Z1359,Z1359⟩,⟨(R u71 Z2018 71),(R Z5578 u115 115),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z6858,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4404 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1557,(R (R Z5298 u22 22) u115 115),Z1557,Z1557⟩,⟨(R u107 Z2230 107),Z5684,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3375,(R Z7025 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,Z7272,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4696 u115 115),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1751,Z5405,Z1751,Z1751⟩,⟨(R u121 Z2542 121),(R Z5846 u115 115),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3866,Z7516,(R u7 Z337 7)⟩,⟨Z1212,Z4988,Z1212,Z1212⟩,⟨Z1895,Z5497,Z1895,Z1895⟩,⟨Z2836,Z6770,Z2836,Z2836⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z4266,(R Z7745 u28 28),(R u44 (R u12 Z561 12) 44)⟩,⟨Z1388,(R Z5221 u22 22),Z1388,Z1388⟩,⟨Z2056,(R Z5603 u115 115),Z2056,Z2056⟩,⟨(R u121 Z3048 121),Z6889,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z774,Z4459,Z774,Z774⟩,⟨Z1590,Z5315,Z1590,Z1590⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z5700 u115 115),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3445,Z7070,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3506,(R Z7129 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4508,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u94 Z1635 94),Z5342,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2347 u125 125),Z5750,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3753,(R Z7355 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,(R Z4931 u22 22),Z1062,Z1062⟩,⟨(R Z1789 u43 43),Z5428,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2619,Z5871,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z392 1),Z4072,(R Z7596 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),Z5020,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5522,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2877 u115 115),Z6809,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨Z653,Z4308,(R Z7780 u116 116),Z653⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5252 u22 22),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2080,(R Z5638 u115 115),Z2080,Z2080⟩,⟨Z3255,Z6937,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R Z7178 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z4579,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z5360,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,Z5778,Z2435,Z2435⟩⟩,⟨⟨(R u7 Z304 7),Z3799,Z7417,(R u7 Z304 7)⟩,⟨Z1129,Z4950,Z1129,Z1129⟩,⟨(R u44 Z1827 44),Z5450,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2678,Z6715,Z2678,Z2678⟩⟩,⟨⟨(R u12 Z453 12),(R Z4203 u22 22),Z7661,(R u12 Z453 12)⟩,⟨Z1317,(R Z5048 u115 115),Z1317,Z1317⟩,⟨(R u7 Z1987 7),(R Z5561 u115 115),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2937 57),(R Z6841 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z700 u110 110),Z4364,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5272 u22 22) u115 115),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u44 Z2138 44),Z5664,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3331,(R Z6982 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7221,(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z4668,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1734,Z5391,Z1734,Z1734⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5830 u115 115),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z3833,Z7458,(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R Z4974 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5472,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6750,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4246 u22 22),Z7720,(R u107 Z532 107)⟩,⟨(R Z1366 u28 28),(R Z5206 u22 22),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u71 Z2023 71),Z5584,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6866,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4414,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1563,(R Z5302 u22 22),Z1563,Z1563⟩,⟨(R u107 Z2235 107),(R Z5688 u115 115),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3382,Z7044,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3677,(R Z7281 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R Z4703 u115 115),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1755,(R Z5409 u115 115),Z1755,Z1755⟩,⟨Z2560,(R Z5853 u115 115),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z341 7),Z3875,Z7540,(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),Z4995,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1900,(R Z5501 u115 115),Z1900,Z1900⟩,⟨Z2848,Z6779,Z2848,Z2848⟩⟩,⟨⟨Z620,Z4276,(R Z7751 u28 28),Z620⟩,⟨Z1392,(R Z5229 u22 22),Z1392,Z1392⟩,⟨Z2061,Z5611,Z2061,Z2061⟩,⟨Z3071,Z6893,Z3071,Z3071⟩⟩,⟨⟨Z782,Z4468,Z782,Z782⟩,⟨Z1595,Z5321,Z1595,Z1595⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5705,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3451,Z7074,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R (R Z7135 u28 28) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4544,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u94 Z1643 94),(R Z5347 u115 115),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2415,Z5765,Z2415,Z2415⟩⟩,⟨⟨Z269,Z3759,Z7363,Z269⟩,⟨Z1072,(R Z4936 u22 22),Z1072,Z1072⟩,⟨(R u107 Z1796 107),Z5432,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2623,Z6077,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z421 65),(R Z4103 u115 115),Z7612,(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z5033,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1954,(R Z5527 u115 115),Z1954,Z1954⟩,⟨Z2888,Z6815,Z2888,Z2888⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4316,(R Z7785 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),(R Z5256 u22 22),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u57 Z2089 57),Z5642,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6953,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,Z7190,(R u1 Z36 1)⟩,⟨Z899,Z4586,Z899,Z899⟩,⟨(R u65 Z1700 65),(R Z5368 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2440 107),(R Z5782 u115 115),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u7 Z310 7),Z3805,(R Z7434 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z4954,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1831,Z5454,Z1831,Z1831⟩,⟨(R Z2691 u20 20),Z6722,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z476,(R Z4208 u22 22),(R Z7676 u116 116),Z476⟩,⟨(R u94 Z1325 94),Z5052,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u7 Z1995 7),Z5568,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4376,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5276 u22 22),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2171,Z5668,Z2171,Z2171⟩,⟨Z3341,(R Z6996 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7232,(R u65 Z68 65)⟩,⟨(R u84 Z945 84),Z4682,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1739,Z5397,Z1739,Z1739⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5837,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3841,(R Z7472 u116 116),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z4978,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5489 u115 115),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2771 u125 125),(R Z6754 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u12 Z547 12),(R Z4252 u22 22),(R Z7734 u28 28),(R u12 Z547 12)⟩,⟨Z1373,(R Z5211 u22 22),Z1373,Z1373⟩,⟨Z2036,Z5590,Z2036,Z2036⟩,⟨(R u57 Z3019 57),Z6871,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z751 71),Z4420,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1578,(R Z5307 u22 22),Z1578,Z1578⟩,⟨(R (R u107 Z2239 107) u108 108),Z5692,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3694,Z7298,(R u84 Z179 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4712,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1760,Z5413,Z1760,Z1760⟩,⟨(R Z2582 u54 54),Z5857,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 Z361 71),Z3879,(R Z7568 u28 28),(R u71 Z361 71)⟩,⟨Z1224,Z5000,Z1224,Z1224⟩,⟨Z1911,Z5507,Z1911,Z1911⟩,⟨Z2853,(R Z6783 u28 28),Z2853,Z2853⟩⟩,⟨⟨Z629,Z4287,(R Z7756 u28 28),Z629⟩,⟨(R u84 Z1425 84),(R Z5235 u22 22),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2068,Z5615,Z2068,Z2068⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6898,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z800,Z4488,Z800,Z800⟩,⟨Z1601,Z5326,Z1601,Z1601⟩,⟨Z2313,Z5713,Z2313,Z2313⟩,⟨Z3458,(R Z7085 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7140,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z4566,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1657 u128 128),Z5351,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2426 u43 43),(R Z5769 u115 115),(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨Z286,Z3778,Z7383,Z286⟩,⟨Z1103,Z4940,Z1103,Z1103⟩,⟨Z1819,(R Z5438 u115 115),Z1819,Z1819⟩,⟨Z2637,Z6377,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z428 65),Z4115,Z7622,(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5038,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z1973 u118 118),Z5531,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6822,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z679,Z4332,(R Z7796 u116 116),Z679⟩,⟨(R u94 Z1481 94),(R Z5262 u22 22),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u121 Z2117 121),Z5648,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,Z6964,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,Z7196,(R u1 Z40 1)⟩,⟨(R u84 Z904 84),Z4640,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1712,Z5375,Z1712,Z1712⟩,⟨Z2451,Z5787,Z2451,Z2451⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R Z7445 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),(R Z4961 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z1835 44),Z5463,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6733,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4224 u22 22),(R Z7691 u28 28),(R Z488 u76 76)⟩,⟨(R Z1338 u122 122),Z5056,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u71 Z2010 71),(R Z5572 u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2955 121),(R Z6854 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4396,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1547 94),(R (R Z5293 u22 22) u115 115),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5680,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3357,Z7016,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z87,Z3644,(R Z7251 u28 28),Z87⟩,⟨(R u84 Z998 84),Z4688,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1744,Z5401,Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z5841,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z333 71),Z3860,(R Z7491 u28 28),(R u71 Z333 71)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4984,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z1876,Z5493,Z1876,Z1876⟩,⟨Z2828,(R Z6762 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z4260,(R (R Z7739 u28 28) u116 116),(R u44 (R u12 Z553 12) 44)⟩,⟨Z1381,(R (R Z5217 u22 22) u115 115),Z1381,Z1381⟩,⟨Z2047,Z5594,Z2047,Z2047⟩,⟨(R u57 Z3031 57),Z6885,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z769 12),Z4442,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1585,(R Z5311 u22 22),Z1585,Z1585⟩,⟨(R u44 Z2254 44),Z5696,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3428,Z7061,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z194,Z3729,Z7314,Z194⟩,⟨Z1038,Z4730,Z1038,Z1038⟩,⟨Z1764,Z5418,Z1764,Z1764⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5862,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3883,Z7582,(R u71 Z365 71)⟩,⟨Z1228,Z5010,Z1228,Z1228⟩,⟨Z1921,Z5513,Z1921,Z1921⟩,⟨Z2860,Z6787,Z2860,Z2860⟩⟩,⟨⟨Z641,(R Z4295 u115 115),(R (R Z7766 u28 28) u116 116),Z641⟩,⟨(R u84 Z1435 84),(R Z5243 u22 22),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2072,Z5628,Z2072,Z2072⟩,⟨Z3211,Z6920,Z3211,Z3211⟩⟩,⟨⟨(R Z807 u76 76),(R Z4496 u115 115),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1605,Z5333,Z1605,Z1605⟩,⟨(R (R Z2320 u46 46) u61 61),Z5736,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3488,Z7101,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,Z7119,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4505,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5339,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5745 u115 115),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3739,(R Z7343 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,(R Z4926 u22 22),Z1049,Z1049⟩,⟨Z1777,Z5424,Z1777,Z1777⟩,⟨Z2616,(R Z5867 u115 115),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z370 71),Z4060,(R Z7592 u28 28),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),(R Z5016 u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1928,Z5518,Z1928,Z1928⟩,⟨(R Z2874 u115 115),Z6800,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨Z650,Z4304,Z7775,Z650⟩,⟨Z1461,(R Z5248 u22 22),Z1461,Z1461⟩,⟨Z2077,Z5635,Z2077,Z2077⟩,⟨(R (R Z3235 u61 61) u64 64),Z6926,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,Z7160,(R u65 Z29 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4572 u115 115),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u1 Z1672 1),Z5357,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2432 107),Z5775,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z296,Z3787,Z7403,Z296⟩,⟨(R u94 Z1116 94),Z4946,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1824,Z5447,Z1824,Z1824⟩,⟨Z2672,Z6653,Z2672,Z2672⟩⟩,⟨⟨(R u12 Z441 12),(R Z4196 u22 22),(R Z7649 u28 28),(R u12 Z441 12)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5044,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u7 Z1981 7),Z5548,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6831,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u94 Z690 94),Z4359,(R Z7825 u116 116),(R u94 Z690 94)⟩,⟨(R Z1499 u125 125),(R Z5267 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2126 121),(R Z5658 u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6975,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3611,Z7209,(R u1 Z45 1)⟩,⟨Z915,(R Z4654 u115 115),Z915,Z915⟩,⟨Z1724,Z5380,Z1724,Z1724⟩,⟨(R u44 Z2472 44),Z5825,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 Z321 71),Z3828,(R Z7452 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z4967,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1848,Z5469,Z1848,Z1848⟩,⟨Z2758,Z6742,Z2758,Z2758⟩⟩,⟨⟨Z493,(R Z4243 u22 22),Z7706,Z493⟩,⟨(R Z1362 u28 28),(R (R Z5203 u22 22) u115 115),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u71 Z2019 71),(R Z5579 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),(R Z6861 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4411,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1559,(R Z5299 u22 22),Z1559,Z1559⟩,⟨(R u107 Z2232 107),Z5685,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3376,(R Z7036 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R Z7276 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4698 u115 115),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1752,Z5406,Z1752,Z1752⟩,⟨(R u121 Z2550 121),Z5848,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3868,(R Z7525 u28 28),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),Z4989,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1897,Z5498,Z1897,Z1897⟩,⟨Z2838,Z6771,Z2838,Z2838⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z4267,(R (R Z7746 u28 28) u116 116),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1389,(R Z5222 u22 22),Z1389,Z1389⟩,⟨Z2057,Z5606,Z2057,Z2057⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6890,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u12 Z775 12),Z4462,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1591,Z5317,Z1591,Z1591⟩,⟨(R u44 Z2259 44),(R Z5701 u115 115),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3446,Z7071,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R Z7130 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4510,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,Z5344,Z1637,Z1637⟩,⟨Z2401,Z5752,Z2401,Z2401⟩⟩,⟨⟨Z247,Z3754,(R Z7356 u28 28),Z247⟩,⟨Z1064,(R Z4933 u22 22),Z1064,Z1064⟩,⟨(R Z1790 u43 43),Z5429,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2620,Z5872,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z398 1),Z4076,Z7598,(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5030,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5524,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2878,Z6810,Z2878,Z2878⟩⟩,⟨⟨Z654,Z4311,Z7781,Z654⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5253 u22 22) u115 115),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2081,Z5639,Z2081,Z2081⟩,⟨Z3256,Z6938,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z7182,(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z4580,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z5361,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2437,(R Z5779 u115 115),Z2437,Z2437⟩⟩,⟨⟨(R u7 Z305 7),Z3800,(R Z7424 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),Z4951,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1828,Z5451,Z1828,Z1828⟩,⟨Z2680,Z6716,Z2680,Z2680⟩⟩,⟨⟨(R u12 Z456 12),(R Z4204 u22 22),Z7667,(R u12 Z456 12)⟩,⟨(R u94 Z1319 94),(R Z5049 u115 115),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u7 Z1990 7),Z5564,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z6842 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z705,Z4372,Z705,Z705⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5273 u22 22),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u44 Z2140 44),Z5665,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3333,Z6986,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7227,(R u65 Z65 65)⟩,⟨(R Z942 u20 20),Z4670,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1735,(R Z5392 u115 115),Z1735,Z1735⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5831 u115 115),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z3835,(R Z7459 u116 116),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z4975,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1866 u108 108),(R Z5483 u115 115),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6751,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4247 u22 22),(R Z7721 u116 116),(R u107 Z535 107)⟩,⟨Z1368,(R Z5208 u22 22),Z1368,Z1368⟩,⟨Z2030,Z5585,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6867 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4415,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,(R (R Z5304 u22 22) u115 115),Z1566,Z1566⟩,⟨(R (R u107 Z2236 107) u108 108),Z5689,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3384,Z7047,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3689,Z7295,Z141⟩,⟨(R u84 Z1017 84),(R Z4704 u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1757,(R Z5410 u115 115),Z1757,Z1757⟩,⟨Z2564,(R Z5854 u115 115),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z342 7),Z3876,Z7546,(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z4996,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1902,(R Z5502 u115 115),Z1902,Z1902⟩,⟨Z2849,Z6780,Z2849,Z2849⟩⟩,⟨⟨Z621,Z4284,(R (R Z7752 u28 28) u116 116),Z621⟩,⟨Z1393,(R Z5232 u22 22),Z1393,Z1393⟩,⟨Z2062,(R Z5612 u115 115),Z2062,Z2062⟩,⟨(R u44 Z3079 44),Z6894,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z788,Z4474,Z788,Z788⟩,⟨Z1597,(R Z5322 u115 115),Z1597,Z1597⟩,⟨(R u44 (R Z2263 u43 43) 44),Z5706,(R u44 (R Z2263 u43 43) 44),(R u44 (R Z2263 u43 43) 44)⟩,⟨Z3452,Z7075,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7136 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4548,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u94 Z1644 94),Z5348,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2417,Z5766,Z2417,Z2417⟩⟩,⟨⟨(R Z270 u22 22),Z3763,Z7364,(R Z270 u22 22)⟩,⟨Z1073,Z4937,Z1073,Z1073⟩,⟨(R u107 Z1802 107),Z5433,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2632,Z6313,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z422 65),(R Z4104 u115 115),Z7618,(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5035,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1957,Z5528,Z1957,Z1957⟩,⟨Z2897,Z6817,Z2897,Z2897⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4322,Z7786,(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),(R Z5257 u22 22),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2100 57),(R Z5644 u115 115),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6959,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7191,(R u1 Z37 1)⟩,⟨(R u84 Z901 84),Z4627,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),Z5371,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2443,Z5783,Z2443,Z2443⟩⟩,⟨⟨(R u7 Z312 7),Z3806,Z7436,(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),Z4955,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z1832 44),Z5457,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2692 u20 20),Z6724,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z485,(R Z4212 u22 22),(R Z7688 u28 28),Z485⟩,⟨(R u94 Z1326 94),Z5053,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u7 Z1996 7),Z5569,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6848,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4382,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5289 u22 22),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5669,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3351,(R (R Z6999 u28 28) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,Z7240,(R u65 Z69 65)⟩,⟨(R u84 Z948 84),Z4683,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1740,(R Z5398 u115 115),Z1740,Z1740⟩,⟨Z2507,(R Z5838 u115 115),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z330 71),Z3854,Z7474,(R u71 Z330 71)⟩,⟨Z1182,Z4979,Z1182,Z1182⟩,⟨(R (R Z1870 u108 108) u116 116),Z5490,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2825,Z6755,Z2825,Z2825⟩⟩,⟨⟨(R u12 Z548 12),Z4255,(R Z7735 u28 28),(R u12 Z548 12)⟩,⟨Z1375,(R Z5212 u22 22),Z1375,Z1375⟩,⟨Z2041,Z5591,Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z6873,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z754,Z4422,Z754,Z754⟩,⟨Z1579,(R Z5308 u22 22),Z1579,Z1579⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z5693 u115 115),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3390,(R Z7058 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3696,Z7299,(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4716,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1761,Z5414,Z1761,Z1761⟩,⟨(R Z2585 u54 54),Z5858,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z362 71),Z3880,Z7569,(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),Z5001,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1914,Z5508,Z1914,Z1914⟩,⟨Z2854,Z6784,Z2854,Z2854⟩⟩,⟨⟨Z632,Z4291,(R (R Z7757 u28 28) u116 116),Z632⟩,⟨Z1427,(R Z5237 u22 22),Z1427,Z1427⟩,⟨Z2069,Z5616,Z2069,Z2069⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z6899 u116 116),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z804,Z4490,Z804,Z804⟩,⟨Z1602,Z5327,Z1602,Z1602⟩,⟨(R (R Z2316 u46 46) u61 61),Z5714,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,Z7089,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,Z7144,(R u65 Z25 65)⟩,⟨Z859,Z4567,Z859,Z859⟩,⟨Z1659,Z5352,Z1659,Z1659⟩,⟨(R Z2427 u43 43),Z5771,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨Z289,Z3780,Z7385,Z289⟩,⟨(R u94 Z1107 94),Z4941,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u44 Z1820 44),Z5440,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2667,Z6425,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z430 65),Z4116,Z7637,(R u65 Z430 65)⟩,⟨Z1282,Z5039,Z1282,Z1282⟩,⟨(R (R Z1974 u110 110) u118 118),Z5532,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2914,Z6823,Z2914,Z2914⟩⟩,⟨⟨Z680,Z4342,Z7798,Z680⟩,⟨Z1484,(R (R Z5263 u22 22) u115 115),Z1484,Z1484⟩,⟨(R u121 Z2119 121),Z5649,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R Z7200 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),Z4644,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1713,Z5376,Z1713,Z1713⟩,⟨Z2454,Z5788,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R Z7446 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z4962,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z1836 44),Z5465,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6735,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4228 u22 22),(R Z7692 u28 28),(R Z489 u76 76)⟩,⟨Z1341,(R Z5196 u22 22),Z1341,Z1341⟩,⟨(R u71 Z2012 71),Z5574,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2956 121),Z6855,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4399,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,(R Z5294 u22 22),Z1553,Z1553⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5681,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3359,(R Z7020 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,Z7258,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4690,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1746,Z5402,Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z5842,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z334,Z3861,Z7492,Z334⟩,⟨(R Z1207 u20 20),Z4985,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1879,(R Z5494 u115 115),Z1879,Z1879⟩,⟨Z2830,Z6764,Z2830,Z2830⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z4262,(R Z7740 u28 28),(R u44 (R u12 Z555 12) 44)⟩,⟨Z1384,(R Z5218 u22 22),Z1384,Z1384⟩,⟨Z2052,Z5596,Z2052,Z2052⟩,⟨(R u57 Z3033 57),Z6886,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z770 12),Z4448,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1586,(R Z5312 u22 22),Z1586,Z1586⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5697,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3430,Z7062,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3733,(R Z7322 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,Z4732,Z1041,Z1041⟩,⟨Z1765,Z5419,Z1765,Z1765⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z5863 u115 115),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z3884,(R Z7588 u28 28),(R u71 Z366 71)⟩,⟨Z1232,Z5011,Z1232,Z1232⟩,⟨Z1922,Z5514,Z1922,Z1922⟩,⟨Z2865,Z6788,Z2865,Z2865⟩⟩,⟨⟨Z644,(R Z4296 u115 115),Z7769,Z644⟩,⟨(R u84 Z1438 84),(R Z5244 u22 22),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2073,Z5630,Z2073,Z2073⟩,⟨Z3231,(R Z6922 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z808,Z4498,Z808,Z808⟩,⟨Z1606,Z5334,Z1606,Z1606⟩,⟨Z2332,(R Z5738 u115 115),Z2332,Z2332⟩,⟨Z3489,Z7106,Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40887 ok40887)
