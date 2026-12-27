import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s42346 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 11543756844) (lf 15100813465) (lf 15100813465)) (node (lf 864796144299327646) (lf 9150593984532266614870) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709890896033) (lf 138004280049768) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1269899) (lf 837768496066019380) (lf 1269899) (lf 1269899)) (node (lf 15637880999) (lf 8412670160794827784246) (lf 15637880999) (lf 15637880999)) (node (lf 8412670172896167501956) (lf 138001058430984) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638241481) (lf 909828288926007304) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403094675) (lf 7895981166252251250712) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 9150611983537613340730) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 1130494776270176282) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1044936280431722544) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404369013426501148682) (lf 9150611964845915668504) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16577388711) (lf 123158724952160) (lf 16577388711) (lf 16577388711)) (node (lf 8120868889) (lf 1130507971215212582) (lf 8120868889) (lf 8120868889)) (lf 3277077))) (node (node (node (lf 1335435) (lf 3162463) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 109963243405364) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 125358956118106) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504007331) (lf 134703328313412) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 1008908580441292858) (lf 139275) (lf 139275)) (node (lf 1044936280432230536) (lf 123157516910646) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127557309112456) (lf 1103463281961631756) (lf 127557309112456) (lf 127557309112456)) (node (lf 61030076833871) (lf 7674512144379207122956) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369121227842879504) (lf 7896161332227578953792) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123709085573321) (lf 1130494776672829472) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105589) (lf 999913478834339920) (lf 2105589) (lf 2105589))) (node (node (lf 14832328853) (lf 819749697295401004) (lf 14832328853) (lf 14832328853)) (node (lf 12953526425) (lf 8043744298613848326220) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675210) (lf 1130500274902138922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 98964503085108) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161584323) (lf 15033417824) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867796758692) (lf 134706147213382) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1302667) (lf 1116998270033264704) (lf 1302667) (lf 1302667)) (node (lf 837765199746654346) (lf 8043645209526441345082) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8043708269824413548682) (lf 1103489670241091596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056437) (lf 8781695091172493295628) (lf 2056437) (lf 2056437))) (node (node (lf 12282175635) (lf 1035937875659374616) (lf 12282175635) (lf 12282175635)) (node (lf 12550840499) (lf 1008911878103760960) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 1103509462792863776) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 4228128799) (lf 8043699245025388494892) (lf 4228128799) (lf 4228128799)) (node (lf 9224227824150620029082) (lf 8265105231896812109908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 1103512761998884906) (lf 53332690034775) (lf 53332690034775)) (lf 3326257))) (node (node (node (lf 9739988966106397196292) (lf 3383707) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 105565330604086) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182403) (lf 1103458883646619656) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 1103512765488545886) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5436088337) (lf 119856096591962) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123812) (lf 954865382698156090) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 1103478675661520916) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007269) (lf 828755801064947750) (lf 2007269) (lf 2007269))) (node (node (lf 2214797321) (lf 8043744270026546003992) (lf 2214797321) (lf 2214797321)) (node (lf 9002857885867424759956) (lf 1008922878186094676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 1103492970386636836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326217)) (node (node (lf 53330676293663) (lf 117659287601196) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244511) (lf 9150621005030519259220) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245099679) (lf 1103509463866605616) (lf 122610245099679) (lf 122610245099679)) (lf 3408193)))) (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 106113677861009) (lf 7084387492795500675124) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 9150621006130030886998) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 1130511271360757822) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9887652990688889487364) (lf 1008905281906409524) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637815461) (lf 8043744286519220420662) (lf 15637815461) (lf 15637815461)) (node (lf 12027736546106338197510) (lf 134699301781512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960491) (lf 8781695088973470040072) (lf 7449960491) (lf 7449960491))) (node (node (lf 1466515) (lf 8486276976612030644248) (lf 1466515) (lf 1466515)) (node (lf 11745452199) (lf 12483117114) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 138001058578458) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 936853188446388286) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14698143899) (lf 10201415704) (lf 14698143899) (lf 14698143899)) (node (lf 101717107974297) (lf 1035953272043389028) (lf 101717107974297) (lf 101717107974297)) (node (lf 1549304248285167640) (lf 137999849930790) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3244315))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 116560312827956) (lf 12013887651) (lf 12013887651)) (node (lf 141300197630113) (lf 14630600794) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047258181) (lf 1130525565414785092) (lf 7047258181) (lf 7047258181))) (node (node (lf 647185) (lf 12482723847) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 9150611981338590085174) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 1130491476795719692) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291503) (lf 828750301761896460) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283283) (lf 837753100688637976) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460911) (lf 954868682575216704) (lf 12953460911) (lf 12953460911)) (node (lf 123709085524113) (lf 134702523744288) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007229) (lf 1071984267011932264) (lf 2007229) (lf 2007229))) (node (node (lf 12684894349) (lf 7527109346167288709164) (lf 12684894349) (lf 12684894349)) (node (lf 9150449853405433594008) (lf 981896876067078220) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9224371956382669815962) (lf 1103489672254357546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 7822257256844736544822) (lf 12148056197) (lf 12148056197)) (node (lf 1017928978064244931) (lf 1117018059967381604) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731273252903) (lf 1130525565817438282) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 112159515033676) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 9150449853951027707962) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982089117834) (lf 1103492968776024076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 828753601639006240) (lf 2056439) (lf 2056439))) (node (node (lf 14429905049) (lf 109961364357144) (lf 14429905049) (lf 14429905049)) (node (lf 12282388643) (lf 1035933474525855808) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1130494776941264932) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 6375858207) (lf 918828890439909420) (lf 6375858207) (lf 6375858207)) (node (lf 12953559227) (lf 117661971955796) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 1103486374122078256) (lf 69825364451415) (lf 69825364451415)) (lf 3506485))) (node (node (node (lf 1188963496839159814) (lf 3539327) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12282355879) (lf 1008916279908368438) (lf 12282355879) (lf 12282355879)) (node (lf 125908377215173) (lf 1130488177992351752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 5460866824533992112136) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 126453166194790) (lf 11879456909) (lf 11879456909)) (node (lf 846773498580074636) (lf 8043744288718243676218) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990904631520952460) (lf 1103486372243030036) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147495) (lf 882806693175001126) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780617) (lf 117657945423896) (lf 10805780617) (lf 10805780617)) (node (lf 1499191) (lf 1117009269243183188) (lf 1499191) (lf 1499191)) (node (lf 6376054855) (lf 1103503965503078436) (lf 6376054855) (lf 6376054855)) (lf 3260685)) (node (node (lf 10625756950164884619280) (lf 119858310889516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216705567) (lf 136353669906516) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 134702926594110) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 864790091615698996) (lf 1335331) (lf 1335331)) (node (lf 175926222913568) (lf 14362329174) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 1130514569895690302) (lf 1859683) (lf 1859683))) (node (node (lf 11611021453) (lf 1008906381418037302) (lf 11611021453) (lf 11611021453)) (node (lf 12416589961) (lf 963870384271835190) (lf 12416589961) (lf 12416589961)) (node (lf 128107132035269) (lf 1103496267042521096) (lf 128107132035269) (lf 128107132035269)) (node (lf 876645) (lf 6124985642184786214924) (lf 876645) (lf 876645))) (node (node (lf 1220629) (lf 7896017195049270280216) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 1116994970625966138) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1130514567479771162) (lf 1712209) (lf 1712209)) (node (lf 1153058410315284664) (lf 936856486981271620) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120409073868947) (lf 10201579544) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416639129) (lf 15436677222) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 1130517866820010022) (lf 52232909840411) (lf 52232909840411)) (lf 3178785))) (node (node (node (lf 1409359877) (lf 3457383) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275619) (lf 119858847760436) (lf 55528894275619) (lf 55528894275619)) (node (lf 9445602264933595480224) (lf 1117012562812010586) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13134550210374361710628) (lf 134703730999366) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 385055) (lf 954868683447631936) (lf 385055) (lf 385055)) (node (lf 90068884478223274941366282) (lf 100064014712886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 1130494775330652172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 8560081960708442816524) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516071190661) (lf 8412580072309605793816) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460881) (lf 963875881829974080) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322190992) (lf 1130511269347491872) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884563640414) (lf 8781695128555888640080) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 846764701211852940) (lf 7822284272944942678060) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1414164371814629402) (lf 123158993305676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810651) (lf 1103492970789290026) (lf 1810651) (lf 1810651)) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 837769593363054646) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512599404548) (lf 1117018060370149476) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407277777123) (lf 1130534361910591562) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 1140957193) (lf 1140957193)) (node (lf 26941055082509) (lf 13423296570) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1103509461450686476) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 936849888300892192) (lf 2056419) (lf 2056419))) (node (node (lf 117658348617874) (lf 918817895323631640) (lf 117658348617874) (lf 117658348617874)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (node (lf 5704933397) (lf 1130500274499485732) (lf 5704933397) (lf 5704933397)) (lf 3350935)) (node (node (lf 14966595743) (lf 8412670155297269645356) (lf 14966595743) (lf 14966595743)) (node (lf 12953559221) (lf 123159530176596) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664121374) (lf 134701986136112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522871))) (node (node (node (lf 13490069641) (lf 810742500255236140) (lf 13490069641) (lf 13490069641)) (node (lf 11879637157) (lf 1117002670965456950) (lf 11879637157) (lf 11879637157)) (node (lf 117111747289221) (lf 1130493675550572552) (lf 117111747289221) (lf 117111747289221)) (node (lf 197920146923622) (lf 828750301493461000) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 14026940553) (lf 1138794) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 8412697184591615311930) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1130517865612050452) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 999900283486847014) (lf 8523800663) (lf 8523800663))) (node (node (lf 101715631349909) (lf 981868288764755992) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639155) (lf 117661166813270) (lf 12416639155) (lf 12416639155)) (node (lf 6510272597) (lf 1130534359360454692) (lf 6510272597) (lf 6510272597)) (lf 3211535)) (node (node (lf 10625756967207516176400) (lf 9150593961442522431532) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115691405487) (lf 8412697199984778100822) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338129) (lf 16845832262) (lf 6510338129) (lf 6510338129)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 1008916279774150708) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389089) (lf 123159932829786) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 1103509464806129726) (lf 15504023779) (lf 15504023779))) (node (node (lf 13758472325) (lf 864793387331960839) (lf 13758472325) (lf 13758472325)) (node (lf 828759099600830600) (lf 119858981978166) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127557309112516) (lf 1103509461182251016) (lf 127557309112516) (lf 127557309112516)) (node (lf 827437) (lf 7010429357724455305228) (lf 827437) (lf 827437))) (node (node (lf 10182836929063844724740) (lf 7084369463003828371480) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737416622125) (lf 13423345728) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292496) (lf 1130534358689366042) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056379) (lf 127555697705030) (lf 2056379) (lf 2056379))) (node (node (lf 12684894363) (lf 98967589650476) (lf 12684894363) (lf 12684894363)) (node (lf 106115288703129) (lf 8043735291414593568844) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245066955) (lf 1130531060959739942) (lf 122610245066955) (lf 122610245066955)) (lf 3326241))) (node (node (node (lf 2483134469) (lf 3391851) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 123157382692916) (lf 11611185315) (lf 11611185315)) (node (lf 4765294659) (lf 1035951066711900256) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 134705073340486) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1187979) (lf 1008911878976176192) (lf 1187979) (lf 1187979)) (node (lf 102815948431523) (lf 900825491073138746) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 134702523580428) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407076245678) (lf 909828289194442764) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295408773) (lf 963880281621315608) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 119859653066816) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 1130514567882424352) (lf 6107619411) (lf 6107619411)) (lf 17249018049)) (node (node (lf 990895282450497676) (lf 954873083708735532) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911276699) (lf 13691076684) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832804045) (lf 1103503965905731626) (lf 14832804045) (lf 14832804045)) (lf 3211569))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 7896071254737473241142) (lf 1368103) (lf 1368103)) (node (lf 117111478853827) (lf 16643981418) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805324288167) (lf 1103512764549021776) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731785) (lf 119856096428122) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 918836585679126586) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 1103469879568367636) (lf 5436448781) (lf 5436448781)) (node (lf 1859763) (lf 8560054952304818077732) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 8486457120597125791768) (lf 1253401) (lf 1253401)) (node (lf 1387137825643986964) (lf 112163608674380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 121510330671253) (lf 1130507971080994852) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 1564831) (lf 9150539918246993887276) (lf 1564831) (lf 1564831)) (node (lf 1548469) (lf 125358553464916) (lf 1548469) (lf 1548469)) (node (lf 123710025195727) (lf 1103496269726875696) (lf 123710025195727) (lf 123710025195727)) (lf 3244351))) (node (node (node (lf 221195) (lf 94567328989228) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 8412634131997808754742) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 1130496974085505032) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16712016103) (lf 828753600028393480) (lf 16712016103) (lf 16712016103))) (node (node (lf 7674638256168252833928) (lf 1032199) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 9150566947541339553850) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 1103512760522489876) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 855785095679164458) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738740763) (lf 123155503644696) (lf 50031738740763) (lf 50031738740763)) (node (lf 16577405111) (lf 1008926176720978010) (lf 16577405111) (lf 16577405111)) (node (lf 6510272537) (lf 1130500274633703462) (lf 6510272537) (lf 6510272537)) (lf 3326223)) (node (node (lf 106113677910169) (lf 11543593004) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911309487) (lf 8412724221582542372950) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025212113) (lf 138002669437008) (lf 123710025212113) (lf 123710025212113)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 12953329809) (lf 7084369478396991160372) (lf 12953329809) (lf 12953329809)) (node (lf 864796144299262110) (lf 125358687682646) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345375905) (lf 134706147819630) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1400971) (lf 918833289358835764) (lf 1400971) (lf 1400971)) (node (lf 15637733513) (lf 954863183674900534) (lf 15637733513) (lf 15637733513)) (node (lf 56630687883331) (lf 1103486371437723656) (lf 56630687883331) (lf 56630687883331)) (node (lf 16712016073) (lf 936849886690279432) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013707411) (lf 8043555118842196099096) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 1035930175990972474) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 1130496975293464602) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 1071957878195994672) (lf 16577650871) (lf 16577650871))) (node (node (lf 85232590957989897410068490) (lf 1026904286380720152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651925158) (lf 15034024032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120967193) (lf 1103489671985922086) (lf 8120967193) (lf 8120967193)) (lf 3326229))) (node (node (node (lf 1597579) (lf 3211615) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 918833287144243252) (lf 11476983971) (lf 11476983971)) (node (lf 106115557105825) (lf 1035947768177016922) (lf 106115557105825) (lf 106115557105825)) (node (lf 1035953273856082082) (lf 138001863196740) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 139271) (lf 102261695397895) (lf 139271) (lf 139271)) (node (lf 1044936280432214152) (lf 1008906380545622070) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1044949476249731208) (lf 1130484879725854732) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324303) (lf 8191020978444014092300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108257235091) (lf 819738703521300504) (lf 117108257235091) (lf 117108257235091)) (node (lf 1369129474381430800) (lf 8265096213702441074752) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556937) (lf 1130496975696117792) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105565) (lf 1071971072872398928) (lf 2105565) (lf 2105565))) (node (node (lf 10805747853) (lf 100067101294636) (lf 10805747853) (lf 10805747853)) (node (lf 16711688377) (lf 117661435084876) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 134702523826218) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 136351522422836) (lf 12148121765) (lf 12148121765)) (node (lf 15235326147) (lf 1117015861346893920) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 138004682096710) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 105561572507659) (lf 1433739) (lf 1433739)) (node (lf 837764100167843978) (lf 8265006138411358617658) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 927853687049044106) (lf 1130511268005314572) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 828753600833699860) (lf 2007267) (lf 2007267))) (node (node (lf 14429659283) (lf 109961364193304) (lf 14429659283) (lf 14429659283)) (node (lf 12148170915) (lf 1026926275271098432) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 1130531060557086752) (lf 14698602707) (lf 14698602707)) (lf 3195139)) (node (node (lf 6375612447) (lf 8265060173910305767468) (lf 6375612447) (lf 6375612447)) (node (lf 9224227824150619963546) (lf 8412679184486756958292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701915) (lf 1130534359763107882) (lf 69825498701915) (lf 69825498701915)) (lf 3375413))) (node (node (node (lf 9739988966106397196292) (lf 3408255) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 9150449851752004452406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 1130480481410842632) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 1130534363252768862) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5436219409) (lf 15301640203) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 116560715481146) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724033677) (lf 1130500273425743892) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253))) (node (node (lf 10805780629) (lf 8265105198911463276568) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 1026937276695609428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269653250196) (lf 1130514568150859812) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178765)) (node (node (lf 35736342700049) (lf 9150548925446248644652) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823350956091) (lf 14227947604) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973774) (lf 1130531061630828592) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440961)))) (node (node (node (node (lf 286731) (lf 3260753) (lf 286731) (lf 286731)) (node (lf 123705863905425) (lf 900822192135553076) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356162593) (lf 14362165334) (lf 35738356162593) (lf 35738356162593)) (node (lf 9445746397716005126304) (lf 134702925660222) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 9887797105876965343236) (lf 1116991672963498036) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416491657) (lf 8412679167994082541622) (lf 12416491657) (lf 12416491657)) (node (lf 12027736550504384708614) (lf 137997836664840) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 5682263784414951669772) (lf 7181262891) (lf 7181262891))) (node (node (lf 1728659) (lf 94568200896536) (lf 1728659) (lf 1728659)) (node (lf 12819226795) (lf 1116994970223198266) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1130507970409906202) (lf 16040714443) (lf 16040714443)) (node (lf 141303956185273) (lf 1044939579503476798) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627475) (lf 1116976278525526040) (lf 12550627475) (lf 12550627475)) (node (lf 12953526455) (lf 15302459492) (lf 12953526455) (lf 12953526455)) (node (lf 1549304248956272664) (lf 1103492970520854566) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3277083))) (node (node (node (lf 873787397950750852) (lf 3342687) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15235113123) (lf 9150539922645040398388) (lf 15235113123) (lf 15235113123)) (node (lf 7121298999747529801888) (lf 119855224012890) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047258149) (lf 1103509465208782916) (lf 7047258149) (lf 7047258149))) (node (node (lf 385035) (lf 1116994971498381370) (lf 385035) (lf 385035)) (node (lf 32438747488291) (lf 126456051843126) (lf 32438747488291) (lf 32438747488291)) (node (lf 58829979639883) (lf 1103472078054785036) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 8560027917512914272268) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268876933) (lf 102264782405656) (lf 10268876933) (lf 10268876933)) (node (lf 12953460909) (lf 8265105220901695832128) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322191048) (lf 138001058627616) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1810621) (lf 8781695121958818873412) (lf 1810621) (lf 1810621))) (node (node (lf 14832377997) (lf 8043618180232095678508) (lf 14832377997) (lf 14832377997)) (node (lf 1531963) (lf 981896877409255500) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1130511270018580522) (lf 15101305051) (lf 15101305051)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 7896044233139708969014) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 125352782151780) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1103509465611436106) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 13690830855) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 864793391492759610) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1130514566540247052) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 855785095008075808) (lf 2023651) (lf 2023651))) (node (node (lf 14429905043) (lf 8043699234030272217112) (lf 14429905043) (lf 14429905043)) (node (lf 12282388627) (lf 126456722931776) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1103475378200330276) (lf 14698569875) (lf 14698569875)) (lf 3285391)) (node (node (lf 10805829787) (lf 7896161321232462676012) (lf 10805829787) (lf 10805829787)) (node (lf 12685107381) (lf 9150548947436481200212) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451407) (lf 1130507971886301232) (lf 69825364451407) (lf 69825364451407)) (lf 3359031))) (node (node (node (lf 10268778629) (lf 864774695634010119) (lf 10268778629) (lf 10268778629)) (node (lf 15503581351) (lf 1026930678417883190) (lf 15503581351) (lf 15503581351)) (node (lf 117111478853765) (lf 1103469878763061256) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 6051162634893771505672) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 126452293746699) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 990906280989720716) (lf 1103489670777962516) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147479) (lf 101166210400294) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416458905) (lf 9150548914451132366872) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544503578662) (lf 116561655349332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038163) (lf 1130525563267301412) (lf 14967038163) (lf 14967038163)) (lf 3293453)) (node (node (lf 10625756967207516225560) (lf 981879285223211052) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96111964126363120197550110) (lf 14228111444) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926440472734) (lf 138001461477438) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 105565196386356) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421873) (lf 1117010363788755030) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 1103496270666399806) (lf 6913040483) (lf 6913040483))) (node (node (lf 13758505101) (lf 100062672109579) (lf 13758505101) (lf 13758505101)) (node (lf 15637881009) (lf 8265123229802647207990) (lf 15637881009) (lf 15637881009)) (node (lf 114912455598217) (lf 1130517864806744072) (lf 114912455598217) (lf 114912455598217)) (node (lf 876621) (lf 6272559594774731063308) (lf 876621) (lf 876621))) (node (node (lf 29138736029715) (lf 8264952076524132401176) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 954873085050912832) (lf 16040583343) (lf 16040583343)) (node (lf 1513262256791076940) (lf 1130517866014703642) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1121531563521933496) (lf 1044942878038360132) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618172539877081226) (lf 900818893063749676) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622839) (lf 1638506) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275530) (lf 1103503965637296166) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211553))) (node (node (node (lf 2483101701) (lf 3228009) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 9150566944242804670516) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933327044768) (lf 1026943867457142880) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474425541) (lf 138002265882694) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 647199) (lf 981890277923356679) (lf 647199) (lf 647199)) (node (lf 90068884532267570048622602) (lf 136351656640566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 1130496974353940492) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 855785093665898508) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108257235077) (lf 105563317338136) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544912) (lf 8265123235300205346880) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 134700912394272) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1720444884563640382)) (node (node (lf 990879889287708812) (lf 864785693569187884) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1414162721943142426) (lf 9150593979034708475980) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 1130514568553513002) (lf 15101305045) (lf 15101305045)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 9150422830154240180278) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565910645915652) (lf 15435907174) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 128108608643239) (lf 1130525566220091472) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 2214731789) (lf 1117009265149542484) (lf 2214731789) (lf 2214731789)) (node (lf 3288703013) (lf 109963646058554) (lf 3288703013) (lf 3288703013)) (node (lf 42336231399437) (lf 1103512759985618956) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 1044936279357980704) (lf 2056403) (lf 2056403))) (node (node (lf 117659959230610) (lf 7896161310237346398232) (lf 117659959230610) (lf 117659959230610)) (node (lf 29140480991253) (lf 12885934144) (lf 29140480991253) (lf 29140480991253)) (node (lf 5704818709) (lf 134702523777060) (lf 5704818709) (lf 5704818709)) (lf 3449251)) (node (node (lf 1302683) (lf 8486457131592242069548) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 9150593983432754987092) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 138000521019440) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359035))) (node (node (node (lf 13490135177) (lf 837764092583575559) (lf 13490135177) (lf 13490135177)) (node (lf 12416508069) (lf 109963377623094) (lf 12416508069) (lf 12416508069)) (node (lf 125907840311429) (lf 1103473177297993736) (lf 125907840311429) (lf 125907840311429)) (node (lf 136904835916005) (lf 7674566185375712411656) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 136348770959466) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 8486484160886587736122) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 1130525562193559572) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 1044936279760633894) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715631349897) (lf 119856968712216) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015777091751) (lf 14362935382) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120885333) (lf 1103475378334548006) (lf 8120885333) (lf 8120885333)) (lf 3244303)) (node (node (lf 10805829785) (lf 125355869110316) (lf 10805829785) (lf 10805829785)) (node (lf 106115691405471) (lf 8486484176279750525014) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510338081) (lf 134703731900490) (lf 6510338081) (lf 6510338081)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3342681) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 109963243241524) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744825) (lf 9150593986731289870426) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 1130531062570352702) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552835717) (lf 864793392365174842) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044936280432230564) (lf 981884782781349942) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114362699776136) (lf 1130531058946473992) (lf 114362699776136) (lf 114362699776136)) (node (lf 630829) (lf 7231790286609372577804) (lf 630829) (lf 630829))) (node (node (lf 10182981044251920580612) (lf 7527091320773662916632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737416605713) (lf 109964048711744) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513262256791076880) (lf 1103472079396962336) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2105595) (lf 130854232637510) (lf 2105595) (lf 2105595))) (node (node (lf 14832378011) (lf 9150395803058917769260) (lf 14832378011) (lf 14832378011)) (node (lf 136902151184565) (lf 8265096220299510841420) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066907) (lf 1103512761730449446) (lf 122610245066907) (lf 122610245066907)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3162479) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 125356405981236) (lf 12148056227) (lf 12148056227)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867797004452) (lf 138003608223814) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1302673) (lf 105560230330379) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 7527136375461634375738) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410282221763) (lf 138001058463756) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 14295670933) (lf 981894680130830360) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 981890280339488832) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 1103496268653133856) (lf 14430150867) (lf 14430150867)) (lf 17248821441)) (node (node (lf 990895282853150860) (lf 1035937877001551916) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 105015911211163) (lf 1117004865827848268) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 1130525563669954602) (lf 1810645) (lf 1810645)) (lf 3244337))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 10846928735012479320070) (lf 8043645207327418089526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907571876035) (lf 1032298) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 1130534362313244752) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 14630871130) (lf 3288473609) (lf 3288473609)) (node (lf 103915460059277) (lf 112162668904506) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167947789) (lf 1103472078591655956) (lf 5167947789) (lf 5167947789)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328347742228) (lf 13691846732) (lf 169328347742228) (lf 169328347742228)) (node (lf 1098999269653364932) (lf 1103489671851704356) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3227913)) (node (node (lf 1826975) (lf 954857687458938924) (lf 1826975) (lf 1826975)) (node (lf 1548461) (lf 9150611997831264501844) (lf 1548461) (lf 1548461)) (node (lf 123710025195679) (lf 1130517867491098672) (lf 123710025195679) (lf 123710025195679)) (lf 3277119))) (node (node (node (lf 352267) (lf 11543085067) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 918834386655871030) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 1103478674856214536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 6494019600652427411464) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 981886981804605498) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1130534358286712852) (lf 7449731147) (lf 7449731147)) (node (lf 16712130775) (lf 909828291207708714) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738707987) (lf 9150593950447406153752) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819292339) (lf 1035947774485250138) (lf 12819292339) (lf 12819292339)) (node (lf 8120885273) (lf 134702523793446) (lf 8120885273) (lf 8120885273)) (lf 3178773)) (node (node (lf 123705863954585) (lf 1116987273641803820) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015911309471) (lf 8486511197877514797142) (lf 105015911309471) (lf 105015911309471)) (node (lf 141302345490641) (lf 134705074077790) (lf 141302345490641) (lf 141302345490641)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 819754095341912116) (lf 15100813457) (lf 15100813457)) (node (lf 864796144030826654) (lf 9150611998930776129622) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942032) (lf 138004682702958) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1663115) (lf 954862086377865268) (lf 1663115) (lf 1663115)) (node (lf 12416589989) (lf 116560447045686) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 1130507969201946632) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117020816129425608) (lf 1044936277747367944) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161191059) (lf 8264916047727113371672) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 126456320278586) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 1103478676064174106) (lf 14966989007) (lf 14966989007)) (node (lf 1117028512710705334) (lf 104465953243198) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10671579283) (lf 126454038577176) (lf 10671579283) (lf 10671579283)) (node (lf 106115288719541) (lf 1117015866312949856) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549304248956272724) (lf 1130511269750145062) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 3162395))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 112162266251316) (lf 12013854883) (lf 12013854883)) (node (lf 106115288670369) (lf 126458467762266) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 1103492972534120516) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 102261695397899) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 1026920777712959542) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1130488178260787212) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 8559955859918876213260) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147925139) (lf 7084387477402337886232) (lf 12147925139) (lf 12147925139)) (node (lf 1369129474381414416) (lf 116561118134336) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912724066449) (lf 1103478676466827296) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105533) (lf 1044957171689521246) (lf 2105533) (lf 2105533))) (node (node (lf 12684894357) (lf 819749698637578284) (lf 12684894357) (lf 12684894357)) (node (lf 136902151184537) (lf 9150548943038434689100) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029609626) (lf 138001058709546) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3359091) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 12080627764) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 126459138850916) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1103496271471706186) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 123158725222496) (lf 1695883) (lf 1695883)) (node (lf 837765199679471754) (lf 864793390150582330) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982156300426) (lf 134699570216972) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007251) (lf 936849887495585812) (lf 2007251) (lf 2007251))) (node (node (lf 12282224793) (lf 13423018008) (lf 12282224793) (lf 12282224793)) (node (lf 12148170899) (lf 125357211287616) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1130534359092019232) (lf 14430134467) (lf 14430134467)) (lf 3219847)) (node (node (lf 4228112411) (lf 112161729380396) (lf 4228112411) (lf 4228112411)) (node (lf 9224218816401005428890) (lf 8486466160781729382484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701911) (lf 134702523875376) (lf 69825498701911) (lf 69825498701911)) (lf 3391797))) (node (node (node (lf 1188959098322862084) (lf 3441023) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12282290339) (lf 918844287360794678) (lf 12282290339) (lf 12282290339)) (node (lf 125907840344261) (lf 1103463281693196296) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108013067185963174) (lf 1103512766159634536) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 9731940489) (lf 15301959780) (lf 9731940489) (lf 9731940489)) (node (lf 846773498580123788) (lf 9150539925943575281722) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769924) (lf 134702523645972) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007221) (lf 8781442903887011250214) (lf 2007221) (lf 2007221))) (node (node (lf 10268876937) (lf 8412679151501408124952) (lf 10268876937) (lf 10268876937)) (node (lf 9002857884217955877012) (lf 116561655185492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1103496268921569316) (lf 1761367) (lf 1761367)) (lf 3195149)) (node (node (lf 53330676293657) (lf 8412697176895033917484) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823350956087) (lf 1117009263874359380) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265145767599913156766) (lf 1103512762401538096) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522881)))) (node (node (node (node (lf 548875) (lf 3293521) (lf 548875) (lf 548875)) (node (lf 123708011454609) (lf 837768493851426868) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 1117010363385987158) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564843680) (lf 138001460543550) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 81000834017446539126980612) (lf 837769595577647158) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880997) (lf 963870382929657910) (lf 15637880997) (lf 15637880997)) (node (lf 12027736550504854511622) (lf 1103492968507588616) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 9150359763266782461976) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 102263037968442) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 1130511268944838682) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315284712) (lf 1071961177267748926) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111123) (lf 83571340296216) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719513) (lf 1117018065336205412) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794139) (lf 1130514568285077542) (lf 1794139) (lf 1794139)) (lf 3293467))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 8265105214304626065460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545776) (lf 136354072559706) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 57731139018789) (lf 1103512763743715396) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 253959) (lf 102263910547514) (lf 253959) (lf 253959)) (node (lf 58827831894059) (lf 1035927978309894198) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 1130493675819008012) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 828753600296828940) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12147957909) (lf 837753102030815256) (lf 12147957909) (lf 12147957909)) (node (lf 11879686289) (lf 8412679173491640680512) (lf 11879686289) (lf 11879686289)) (node (lf 8265082710607389065360) (lf 1130507970812559392) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153058959936684220) (lf 1071984262045827142) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12684796045) (lf 837764095804915756) (lf 12684796045) (lf 12684796045)) (node (lf 34638576050203) (lf 8412724216084984234060) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853205) (lf 134701583482922) (lf 14832853205) (lf 14832853205)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 8043618185729653817398) (lf 15369281669) (lf 15369281669)) (node (lf 46734412128261) (lf 136354743648356) (lf 46734412128261) (lf 46734412128261)) (node (lf 108203214782563847118798918) (lf 1130531063375659082) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 927837191354318986) (lf 13690830859) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3288703019) (lf 981894682412531770) (lf 3288703019) (lf 3288703019)) (node (lf 44535388921925) (lf 1130517865075179532) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 101165807747104) (lf 2023635) (lf 2023635))) (node (node (lf 14429905055) (lf 112160387203096) (lf 14429905055) (lf 14429905055)) (node (lf 12550824099) (lf 12885770304) (lf 12550824099) (lf 12550824099)) (node (lf 8043744303020015894674) (lf 1130496975964553252) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293443)) (node (node (lf 1319071) (lf 8043735273822407524396) (lf 1319071) (lf 1319071)) (node (lf 12685107373) (lf 119860995244116) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451359) (lf 1103489672657010736) (lf 69825364451359) (lf 69825364451359)) (lf 3408183))) (node (node (node (lf 13490004101) (lf 109961364463640) (lf 13490004101) (lf 13490004101)) (node (lf 15503646887) (lf 109963377459254) (lf 15503646887) (lf 15503646887)) (node (lf 125907571875973) (lf 1130491476527284232) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755045) (lf 6272523563778688778248) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715081) (lf 868359) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 963872583295090746) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 134700107087892) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 909828290939273254) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416393353) (lf 963853891597418520) (lf 12416393353) (lf 12416393353)) (node (lf 1396180759832092722) (lf 981902379933450326) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16577716439) (lf 1103509463061299236) (lf 16577716439) (lf 16577716439)) (lf 3326221)) (node (node (lf 10625756967207516225552) (lf 1008900881645305900) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96114251522628260181950494) (lf 1117009264277127252) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1004422578034032798) (lf 134703329247300) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 864790092957876276) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 8412724223781565628506) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181475939) (lf 1130517868430622782) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 12214951990) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815433) (lf 8412697182392592056374) (lf 15637815433) (lf 15637815433)) (node (lf 128106595131529) (lf 1103503963624030216) (lf 128106595131529) (lf 128106595131529)) (node (lf 876589) (lf 6493920523659648335884) (lf 876589) (lf 876589))) (node (node (lf 29138736029701) (lf 98966247473176) (lf 29138736029701) (lf 29138736029701)) (node (lf 8781505959783715651750) (lf 963880284305670208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502292496) (lf 1130525562596212762) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058410180968632) (lf 111063023042630) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10805797013) (lf 7527082324569524437036) (lf 10805797013) (lf 10805797013)) (node (lf 136901614297241) (lf 16644636792) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558297154224275482) (lf 1130525563401519142) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244321))) (node (node (node (lf 4630585349) (lf 3309929) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 8412724202890844700724) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602263833815416992) (lf 125359358771296) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 125909316706469) (lf 134704133701702) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647215) (lf 1008911876090232839) (lf 647215) (lf 647215)) (node (lf 90068884532267569981440010) (lf 12214845494) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1103478675124649996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 882806691430170636) (lf 16040706222) (lf 16040706222))) (node (node (lf 117110136316053) (lf 864774699795087384) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 8412697187890150195264) (lf 1466419) (lf 1466419)) (node (lf 1008921229187940496) (lf 137999447277600) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 1720444884563509310)) (node (node (lf 990895282853200020) (lf 105564659515436) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105016045559979) (lf 125358016593996) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305037) (lf 1103496269324222506) (lf 15101305037) (lf 15101305037)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436549) (lf 900825490804703286) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565911115702276) (lf 136354877866086) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135805726957799) (lf 1103509466014089296) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 3288473613) (lf 1008926169741606919) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 8043699252721969889338) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996941) (lf 1130534357749841932) (lf 5167996941) (lf 5167996941)) (node (lf 2056371) (lf 1071957877122252832) (lf 2056371) (lf 2056371))) (node (node (lf 117659959279768) (lf 8265096191712208519192) (lf 117659959279768) (lf 117659959279768)) (node (lf 169328347856932) (lf 1116998269160849472) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531270608053633044) (lf 138001058660388) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3547567)) (node (node (lf 12819095707) (lf 954857686116761644) (lf 12819095707) (lf 12819095707)) (node (lf 1581245) (lf 1008922873220038740) (lf 1581245) (lf 1581245)) (node (lf 105785658223678075989245982) (lf 1103492971191943216) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391803))) (node (node (node (lf 900803498022609028) (lf 918828891312324652) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11208532105) (lf 8043699250522946633782) (lf 11208532105) (lf 11208532105)) (node (lf 125908377182341) (lf 1130494775062216712) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608659657) (lf 6272631650169745866760) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14027071633) (lf 8456585227) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 981886980462428218) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 1103509461987557396) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 1071957877524906022) (lf 7986798647) (lf 7986798647))) (node (node (lf 828750302635262088) (lf 981868290106933272) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12819308727) (lf 1117010368754810966) (lf 12819308727) (lf 12819308727)) (node (lf 5839167513) (lf 1130496976098770982) (lf 5839167513) (lf 5839167513)) (lf 3260687)) (node (node (lf 12953329823) (lf 9150611975841031946284) (lf 12953329823) (lf 12953329823)) (node (lf 106115691372719) (lf 119861129461846) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 138002266783818) (lf 53332689952801) (lf 53332689952801)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 13423247412) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 1008926171754922074) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1103512763341062206) (lf 15369789603) (lf 15369789603))) (node (node (lf 13758734477) (lf 954865384912748602) (lf 13758734477) (lf 13758734477)) (node (lf 1044931881714614408) (lf 8412724203990356328502) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1044949476249731208) (lf 1103512759717183496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1957999) (lf 666609715362562060) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 8412535036313332006936) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11215908654132681342992) (lf 8412634137495366893632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 114912858317001) (lf 1130493677161185312) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056413) (lf 936859785516154954) (lf 2056413) (lf 2056413))) (node (node (lf 10403094669) (lf 6863008545114027376684) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 116561923440716) (lf 12416622745) (lf 12416622745)) (node (lf 122610245001371) (lf 1130534359494672422) (lf 122610245001371) (lf 122610245001371)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 15369281699) (lf 126455917625396) (lf 15369281699) (lf 15369281699)) (node (lf 5033746499) (lf 15033253984) (lf 5033746499) (lf 5033746499)) (node (lf 9003056068993060733092) (lf 134705744511046) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1433745) (lf 105562445267008) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 7822284280641524072506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410416439491) (lf 1103486371706159116) (lf 120410416439491) (lf 120410416439491)) (node (lf 1666396739890462770) (lf 1044936278015803404) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117110136283269) (lf 1008916277895102488) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840803) (lf 8412724209487914467392) (lf 3959840803) (lf 3959840803)) (node (lf 14698586323) (lf 1130517866417356832) (lf 14698586323) (lf 14698586323)) (lf 141303889002688)) (node (node (lf 1302559) (lf 109962706370604) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 136353133035596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810637) (lf 1103509463463952426) (lf 1810637) (lf 1810637)) (lf 3260721))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 10847144907794593103878) (lf 8265006136212335362102) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289283) (lf 136347898544234) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 1103509466953613406) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 1117012563684425818) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 918836587021303866) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1103473178103300116) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056518695862450) (lf 936849888569327652) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 9150539907251877609496) (lf 2214797333) (lf 2214797333)) (node (lf 101716973625493) (lf 1117004871196672076) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 134701180829732) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260681)) (node (node (lf 14966841503) (lf 8043744281021662281772) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 1026937271729553492) (lf 1564735) (lf 1564735)) (node (lf 123710025162959) (lf 1103503966308384816) (lf 123710025162959) (lf 123710025162959)) (lf 3350935))) (node (node (node (lf 614411) (lf 11543863340) (lf 614411) (lf 614411)) (node (lf 15637815463) (lf 112162400469046) (lf 15637815463) (lf 15637815463)) (node (lf 8412670170696942895236) (lf 1130500272620437512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899593) (lf 855785093397463048) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 900814493674995736) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1008908579568877626) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 1130491477735243802) (lf 6375989319) (lf 6375989319)) (node (lf 16712130743) (lf 1044936280029069354) (lf 16712130743) (lf 16712130743))) (node (node (lf 10404224882845061103626) (lf 1008889887871205400) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819292327) (lf 14631370842) (lf 12819292327) (lf 12819292327)) (node (lf 8120967253) (lf 138001058676774) (lf 8120967253) (lf 8120967253)) (lf 3195157)) (node (node (lf 10805780625) (lf 94566456573996) (lf 10805780625) (lf 10805780625)) (node (lf 7084410014100092207262) (lf 1008923971389489238) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025113761) (lf 138003608961118) (lf 123710025113761) (lf 123710025113761)) (lf 3162443))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 15101075617) (lf 100067638165556) (lf 15101075617) (lf 15101075617)) (node (lf 860289795624386718) (lf 126458199326806) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1013431976714698912) (lf 1103489673596534846) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1155085) (lf 963869285632622644) (lf 1155085) (lf 1155085)) (node (lf 11879620745) (lf 954863185017077814) (lf 11879620745) (lf 11879620745)) (node (lf 12027664488512300269574) (lf 1103489669972656136) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960523) (lf 1071957875511640072) (lf 7449960523) (lf 7449960523))) (node (node (lf 1269907) (lf 8412490000317058220056) (lf 1269907) (lf 1269907)) (node (lf 16040468655) (lf 1035930177333149754) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 1130500273828397082) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 909831590682116158) (lf 2039929) (lf 2039929))) (node (node (lf 12550660251) (lf 9150620972045170425880) (lf 12550660251) (lf 12550660251)) (node (lf 12416639157) (lf 123158725116000) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054145634328) (lf 134701315047462) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3195163))) (node (node (node (lf 1597587) (lf 3293535) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 7896161325630509187124) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 1035947769519194202) (lf 141300197695649) (lf 141300197695649)) (node (lf 57731139264549) (lf 1130517868833275972) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 385041) (lf 102263910383674) (lf 385041) (lf 385041)) (node (lf 32438747504683) (lf 125356540198966) (lf 32438747504683) (lf 32438747504683)) (node (lf 50032947060803) (lf 1103469879031496716) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438291535) (lf 8781316788803793485836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14295408787) (lf 8043618169236979400728) (lf 14295408787) (lf 14295408787)) (node (lf 11879702701) (lf 9150539929242110165056) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556881) (lf 1130500274231050272) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007261) (lf 1071978769453793374) (lf 2007261) (lf 2007261))) (node (node (lf 14832378005) (lf 7084387488397454164012) (lf 14832378005) (lf 14832378005)) (node (lf 16711622809) (lf 8412697194487219961932) (lf 16711622809) (lf 16711622809)) (node (lf 9224362949183415074970) (lf 1130507971483648042) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3391859) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 900822192269770806) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 15301689444) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130517869235929162) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433759) (lf 1638539) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (node (lf 981896882577490058) (lf 137998105100300) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 828753601236353050) (lf 2007219) (lf 2007219))) (node (node (lf 14429708441) (lf 1117002668952191000) (lf 14429708441) (lf 14429708441)) (node (lf 12550856883) (lf 9150611986836148224064) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 1103473179177041956) (lf 14430134419) (lf 14430134419)) (lf 3227907)) (node (node (lf 6375596059) (lf 9150503889449974857772) (lf 6375596059) (lf 6375596059)) (node (lf 9224227823600260169882) (lf 963886875604074580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701903) (lf 138001058758704) (lf 69825498701903) (lf 69825498701903)) (lf 3424565))) (node (node (node (lf 1188963496369373188) (lf 3506559) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15503515811) (lf 954873084379824182) (lf 15503515811) (lf 15503515811)) (node (lf 112713432342661) (lf 1130484879457419272) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365787996326) (lf 1130534363923857512) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10805715085) (lf 125353654730852) (lf 10805715085) (lf 10805715085)) (node (lf 846771849111306380) (lf 954865384040333370) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990906280989769868) (lf 138001058529300) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8523817079) (lf 855785095410728998) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416393365) (lf 8486466127796380549144) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424645268) (lf 14228717652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376054867) (lf 1130517866685792292) (lf 6376054867) (lf 6376054867)) (lf 3244301)) (node (node (lf 10625612834976808763408) (lf 981879283881033772) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823216705591) (lf 116556689129556) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973726) (lf 1130534360165761072) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 8265006124671624741008) (lf 7896071253637961613364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 175926223028256) (lf 136353804124246) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214430625952) (lf 1103492972131467326) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9887797121270329483274) (lf 954863185889493046) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 15637717129) (lf 117659958689846) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821735768159698950) (lf 1130514566271811592) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164155175485482) (lf 6051198665889813790732) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161240211) (lf 774702707247513624) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 12483280954) (lf 12819226791) (lf 12819226791)) (node (lf 1071978771065200842) (lf 137999044624410) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9445854497302812360888) (lf 909834889216999492) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 136349643374616) (lf 14698373275) (lf 14698373275)) (node (lf 136902151184567) (lf 126457259835494) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 1103496269055787046) (lf 52232909905947) (lf 52232909905947)) (lf 3326235))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 117659824472116) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 14630764634) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6778560549) (lf 1130534361507938372) (lf 6778560549) (lf 6778560549))) (node (node (lf 385031) (lf 109964048203783) (lf 385031) (lf 385031)) (node (lf 90067113590792198824411146) (lf 12214681654) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 1103473177566429196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 8560054939110678544396) (lf 16040902862) (lf 16040902862))) (node (node (lf 14295441557) (lf 8043645190834743672856) (lf 14295441557) (lf 14295441557)) (node (lf 106114751766673) (lf 117660629778496) (lf 106114751766673) (lf 106114751766673)) (node (lf 941365585509941392) (lf 1103489671583268896) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 69826438225983) (lf 8781695125257353756746) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14832279693) (lf 837764097147093036) (lf 14832279693) (lf 14832279693)) (node (lf 1414164371814629418) (lf 1008918473831350348) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 138000118366250) (lf 14832853197) (lf 14832853197)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 8264979114614571089974) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868503918561476612) (lf 15301853284) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 108203214782563847118798886) (lf 1103512764146368586) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 13691347020) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 1035937877941076026) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448843) (lf 1130525561656688652) (lf 5436448843) (lf 5436448843)) (node (lf 2023603) (lf 909828290536620064) (lf 2023603) (lf 2023603))) (node (node (lf 100066162573458) (lf 9150503878454858579992) (lf 100066162573458) (lf 100066162573458)) (node (lf 12550824083) (lf 105561572851776) (lf 12550824083) (lf 12550824083)) (node (lf 1744981) (lf 1103478676735262756) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 12819112095) (lf 8265096202707324796972) (lf 12819112095) (lf 12819112095)) (node (lf 1548475) (lf 8412724220483030745172) (lf 1548475) (lf 1548475)) (node (lf 105784551419033653416149022) (lf 1130511270421233712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424567))) (node (node (node (lf 110511187435657) (lf 1008889888743620632) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981531652258) (lf 13423263798) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377247941) (lf 1103472077786349576) (lf 125908377247941) (lf 125908377247941)) (node (lf 197919140266084) (lf 6493884492663606050824) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11879456905) (lf 868363) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 8265123232001670463546) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 1130514567077117972) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 936849888703545382) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954912905) (lf 8265123213309972791320) (lf 88520954912905) (lf 88520954912905)) (node (lf 1396180759362289702) (lf 1008923977697722454) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 135254830145746) (lf 1103512761596231716) (lf 135254830145746) (lf 135254830145746)) (lf 3162383)) (node (node (lf 87046201075363972919787536) (lf 123156845821996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691405495) (lf 8265123247394833252438) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843297) (lf 16443179078) (lf 1843297) (lf 1843297)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3227993) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 954873084245606452) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 1008926170412744794) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323))) (node (node (lf 11610988677) (lf 1116992772475125814) (lf 11610988677) (lf 11610988677)) (node (lf 15637880969) (lf 981884781439172662) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035209) (lf 1130525561388253192) (lf 128107132035209) (lf 128107132035209)) (node (lf 827469) (lf 828743704692031500) (lf 827469) (lf 827469))) (node (node (lf 46732801155093) (lf 6863008534118911098904) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 1008916280579457088) (lf 1450033) (lf 1450033)) (node (lf 1513254010252525584) (lf 1130531060154433562) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056411) (lf 114361557975110) (lf 2056411) (lf 2056411))) (node (node (lf 10805797005) (lf 810742498040643628) (lf 10805797005) (lf 10805797005)) (node (lf 12953526453) (lf 1638526) (lf 12953526453) (lf 12953526453)) (node (lf 1558295504352788506) (lf 1103509463195516966) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277089))) (node (node (node (lf 1409392645) (lf 3342697) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927598900822020) (lf 1008905279691817012) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1597507) (lf 9150612004428334268512) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 138002668585030) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590002182) (lf 1008911876090232843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082665643) (lf 1116992771602710582) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813212455107) (lf 1130500272888872972) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 101164465569804) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12147925125) (lf 954873082366558232) (lf 12147925125) (lf 12147925125)) (node (lf 3691421747) (lf 981890278997311552) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 1103492970118201376) (lf 6107603027) (lf 6107603027)) (lf 17249018081)) (node (node (lf 990895282853200012) (lf 918844286689706028) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911276715) (lf 126457528238156) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 1130517867088445482) (lf 1843421) (lf 1843421)) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412526040113556504708) (lf 7822284278442500816950) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342723) (lf 15436071014) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 1130531063778312272) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 1035947770391609434) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 8486421110491804434490) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1130488178797658132) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 828753601907441700) (lf 1859795) (lf 1859795))) (node (node (lf 117659959279762) (lf 8412670144302153367576) (lf 117659959279762) (lf 117659959279762)) (node (lf 169328347856916) (lf 954875284611039308) (lf 169328347856916) (lf 169328347856916)) (node (lf 117112149942421) (lf 1103486373316771876) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 14966579355) (lf 116559775957036) (lf 14966579355) (lf 14966579355)) (node (lf 12685058221) (lf 1026937270387376212) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 1130514568956166192) (lf 123710025195735) (lf 123710025195735)) (lf 3211583))) (node (node (node (lf 106507) (lf 981879282806915079) (lf 106507) (lf 106507)) (node (lf 15637733541) (lf 8265060179407863906358) (lf 15637733541) (lf 15637733541)) (node (lf 8412670172896167502018) (lf 1103475376321282056) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257893) (lf 6493992579054663139336) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027202705) (lf 9329164394) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 119859250413626) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1130531059751780372) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 8560081977201117233194) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 8412724187497681911832) (lf 1269787) (lf 1269787)) (node (lf 12416639143) (lf 117661166977110) (lf 12416639143) (lf 12416639143)) (node (lf 8120967255) (lf 1103478676869480486) (lf 8120967255) (lf 8120967255)) (lf 3293455)) (node (node (lf 15100813471) (lf 126455380754476) (lf 15100813471) (lf 15100813471)) (node (lf 106115691372703) (lf 9150566962934502342742) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510223393) (lf 134704134553680) (lf 6510223393) (lf 6510223393)) (lf 3260743)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1117002670831239220) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 1026940568922259546) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007363) (lf 1130534361105285182) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 981886982677020730) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044936279761125512) (lf 1008906379203444790) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 127556839309448) (lf 1130534357481406472) (lf 127556839309448) (lf 127556839309448)) (node (lf 69826438324327) (lf 7453151215494289850380) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268876947) (lf 819738702179123224) (lf 10268876947) (lf 10268876947)) (node (lf 1369129474381430828) (lf 112163071557696) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709085573325) (lf 1103473178908606496) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056381) (lf 1044946176573243466) (lf 2056381) (lf 2056381))) (node (node (lf 12684845205) (lf 8043600165833586163756) (lf 12684845205) (lf 12684845205)) (node (lf 16711622837) (lf 9150539935839179931724) (lf 16711622837) (lf 16711622837)) (node (lf 120410684874907) (lf 1103478677137915946) (lf 120410684874907) (lf 120410684874907)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 12080463924) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 136354475212896) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 138004279394374) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695889) (lf 12886040640) (lf 1695889) (lf 1695889)) (node (lf 783720904639398026) (lf 7896071256936496496698) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982156300482) (lf 1130507969470382092) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023669) (lf 1071957875780075532) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 1026930676404617240) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 1130525562998865952) (lf 14295916739) (lf 14295916739)) (lf 3162371)) (node (node (lf 2214846491) (lf 13423181868) (lf 2214846491) (lf 2214846491)) (node (lf 9224227824150620029098) (lf 13691240524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1130531061228175402) (lf 1826911) (lf 1826911)) (lf 3309873))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 10847144912192639614982) (lf 864791191127326774) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311491) (lf 16644030584) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996386) (lf 1130531064717836382) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 3288604689) (lf 119855223881735) (lf 3288604689) (lf 3288604689)) (node (lf 103915460010125) (lf 8043735281518988918842) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1130494775867523092) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 1044936279626416164) (lf 2040053) (lf 2040053))) (node (node (lf 1677893641) (lf 954846692342661144) (lf 1677893641) (lf 1677893641)) (node (lf 9002857885867424759972) (lf 963886881912307796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 137999715713060) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293449)) (node (node (lf 1318945) (lf 8265105209906579554348) (lf 1318945) (lf 1318945)) (node (lf 35738356244535) (lf 126458065109076) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025162911) (lf 1130525564072607792) (lf 123710025162911) (lf 123710025162911)) (lf 3375425))) (node (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 12416508041) (lf 8043735279319965663286) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172895966150788) (lf 134702523547656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016101) (lf 101164197134344) (lf 16712016101) (lf 16712016101))) (node (node (lf 1220755) (lf 7822194189957278826520) (lf 1220755) (lf 1220755)) (node (lf 7449600047) (lf 1026922976736215098) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 1130493676758532122) (lf 7449731143) (lf 7449731143)) (node (lf 16577781975) (lf 936849889374634032) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404368998033136959498) (lf 125354526933016) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16577454263) (lf 119860190232666) (lf 16577454263) (lf 16577454263)) (node (lf 6510256153) (lf 1103486373450989606) (lf 6510256153) (lf 6510256153)) (lf 3227925)) (node (node (lf 12953329817) (lf 136350985551916) (lf 12953329817) (lf 12953329817)) (node (lf 864796144299327662) (lf 123159664394326) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345490593) (lf 134705745166440) (lf 141302345490593) (lf 141302345490593)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p42346 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25615680951bce076418287190656100a04ac4011ae23674109900700fe0ab4163871f0e320c5c170830b058a00947fd8d1900f2025480580df1a8a4044702502f8ade054204ac30b200e01fc04a84ed1fba03340ee8e62a0170bbc02d8719016e3fa43b984090e920ffc3d1836904b510060ec84009fdf3fc4204836907fd279e4f3879e880310047f78d450e32402c1ff4fef9fde40cc64f4fefa00e0ab4817830f1b3a0b746f3871908020ffc2048feea0670a2c7024f8b863a3e2c12d503190b21e7a817c1df200e0ab416e871f0e361c642038403205b0e2c21a502b90b61e1a803c2ad204e0c1438c9007205307642015007855a401c813c71f0e320b9417480830616408a04ac2ad0e3e1c6405c80bb017a100c197809505ca40961749023843a0b1204ac2ad0e3202ec05e8403065e379c2048fdb017e02e4163871f0e361c5c04a80eb01ce03942628e5b1a8a10d464f8e511fe60dcc02c807d1b3a0bbc7f14f5f89961c5c27084df1c8638bc72d805d09e210e480f8e630a1217a42f685ef0aca3d7a810c8590fe1407e278805d038e02dc3b787730e821d2440287f50a2a1704243501d8f0e216c3b8501b839e1c64182841d08050ab61568e04a0331e440f45001a0021dda80bcfe50f21405638f871b0e320ffc809c407060a10d2808c719039e106420142ad855a403e0ec90038e320dd42034ffb83aa3f4a156c2ad200a370c38c80c7061e0c146ce8de7059235c41ba83ff081210646a28fef0516327a7f7cfef02b2056c67d8ff781fe053a7f7c0df1fe6016c0f387950e921d6c03449e790b21d5a43bc7930e97216c3be42ad8e3207647f78409200a370c38b87191ff626ac4f382ad10ee3fdc03d86d30d92400c065830507ea379c7f1874b1cb635147a98e631fba3fa406d8c9f02d240362b78154a01710647024ffba00a3fec6e15007882e3812802c7191ff3020c7fc4ffb9ff610240ec8ff70e2e01ec8038e632016032c175830f060a36746f3805b2009402e03d84091fee1c64203836906ea0df46ce805b042e0bd412d879f0f461d043a487b70ee640346f3900b063940367fb8331083a351480680cd09da141405b80e11cb5403638f871d00fe02040db500780f63fec20481d91fee1c647ee9007080e0da41ba837d1b3a016c10b82f504b61e8c3a48773016e033c805841d1a8a034c0708cd51cb601fc7f680cd1a32140c2c88e50a017033c204871f0e36379c21a8fe301aa036c72d8cd5193e01fc021816900ea033428e809ea00f3f7438b80c301960bac18783051fda36746f38d1900b63fa42c88fe301aa401c728500989be1312803c4c51cb6137c66a50058e963f8c6a28f531cb5400e38c90029ef702147bd5003880e0e2c702500184b63ffe3a787a69073217441c4ffd8f4e02dc3a787769ff71c647f74ff986160b027fbcff31a8a38147fac71906ea10641ff4ff3837a1c6438b81bf1a323fae0408fea815b02c40568ff1842e096a7f7c40107fd3fb638c87171fd7041c0c94fe9863a3f9e05b87b71fcb21643b74fe381c60c743db87410ede02dc2788e428e971c5c06f831d0f6e1ef43a0874b0ede1e5c05b8fdd1cc63f862f48fdf8bde07b27eec4fd1c853f6e38c8fd9817602f42034fd7886a100a7eac24b1f293f4e38c87171fa302040c94f3f8dce3cfa200c3751c090ffe20080c707fd3f3e38c83130d72032420147d18dc6118c2dc855a8eab1d543e84fb39f661f4a7e6c6e30e21089611282270db93e8e1ea85bd1f453f2e04984ea9f931b9c39a4fad9f5a1f4a7e3c3571f8b213c3e2c85d0f893f0e3728fc28ea721443a987e308193f0e19f83609f831bf436f8739071e1c427dfcf7d00553ef637987349f7707942074fb9881e0db43ef87cb90c21f2a7dbc6e30a7616ec097855c8f8f1f1c20787530fc53ed642f8fb390c21f0a7d8c33706ad3ebe03984a09f5b21844264fab840e183a7d4c7530f9e0db27d3c71907820f0c1a682be9f4b214c3e34fa38406024c0db4f498da21b0c7a44fa187aa1cb27cfc30b057914d618482be8a5714ac05f85349f3b1b8431c4f9b8de60f941b54f99843e08747c34f9787823e1c041821d06160afa7cac6e5072e0f441af4f93976a3e465de866d176d1c5639b87149f1f001c00082ef04ba3e361908f8b8f3e3e2642c87b6878b1c641e683c49f0f1c641e24f8587a61cb27c1c0ed02de01d27c0c3cb06820d7a7bfc0c500553df610f82210db93dee28484c89ef31bec2f14f778a1a03327bac5b509cd3dce28281d10bc93dc639c87149edf1be4389451989de14627b6c58d1ea63d3a410c85910413dae2da84ea9ed31b7c38a4f678bfa3d9628285329ec71c645864f6181e60cca7afc4871ebb14543f88f5b90b220127acc3070d6d3d5e38d871d0c1d17ee30186010e5917e62fd85f90e593d562828533017617a27a7cc8f0b22325a2f3c085087e3d3a2f1c5e70192178a7a9c1d10bfa14142f44f5181e2124c03a4f4f89ba140c260424184aa09040154f4d8da61b147a5c5bd07b61cb27a4c3d51e8f16f43964f4584460af2417c85d105d3d0e082810f03693d06290852901993cfe3848733109a3cf6430885e9e773cec5e8857317fd3cee2bb857d17913ce629f854100553cde19d83df075d3cd6111830904dd3cce2e085390b252c5e58a8577162d) (q (ReplayFast.packedGroup 6 0x14141308dbb0f46071c84cc749212f1dcc05b508b80fe076438c830b0582101c16c83750531422681d82f30e321c5c81e8d031b5e31e427f8c25160a05e481fc0b70ede1dcc3a087490eae1fd47abd03f00c9028e81c86c90da219a40ec905f055a028403980a3211a422c8448f56a12b02dc24487732127212c3fa509186163692834c1d920be1c64201840708120da419187b70e821dbc3cf80b704c241a27abc07f0e323d5c14d8da50616423e16c82c09eaf076438c87170da61b241ba8ff5080e05547ab80cb0bd215ba844c073130a1c7436986c1092a1a0c2ad9088a11701cc24b84930d921c6c360870d0e3a1b4c2ad908aa11b1b2436886690e3a1c6c36986c1210a125c249855b0e1a422e4c2908997be160462a50878f4e20a43fc5085a1061b24368866905e63fb484290150f3e1d043db871918a62c141548320a10b01ec17987191b2234046ca84f5038e314c58280b705521ddc8208320a107016c02e8d889fdb01ec17987190e2e3fb427a8c53184a2c1415483210f6e1d043b7879f016e4054834c1791a013fb638b8d911c6e405427f90848147039403f90390d921b4433481d9055a02841798717014602a406f80e31fda41a48418d911c6e4054842c7a70e9e1fe4244848d087a159472385090bd9420e38b85051ea6402469c906f8d1a314a834c1d90e2e41a42828f53019a0c2c691506983b21c646db8d911c6e0c2c20380cd06d214241308e470f4e10f43a787f909113fb607180df014601fc179871920b641a47f6906f1b6e3644185907584ba41ce10882c4a0df01cc02181d90e3e1b5436986d10d921b0424b84930c7215bc0aa815106d20dd401280ff04c20a6c1b08d7505b2095a834c07f0e3236ec69f8e5306160b047fa849705b20a6a82dc0df20b6417669f8ff51bf9416e06f80a305e63fb480a8d211fea35f280ac21704b93fb606f80a901461e9c3a787f920de34d47fa8df0814340e41568d7900b60bf4835905d1fda028406781d920e6368410b907520d240546ed905b1bbe41b412e87a70e9e1fe46e9906f8ad2123282dc1d905fa016c82d87f90e9e1e9c837505ba0d6016c82d85091ba6375c840c64b20cf10f424450158086085c0ec905f1a0e01fc17e90150f421e9c3a2874f20ce1fe46ef907f8a0a41ac02d87172012375c83ec5ed0aca374c325907b887a123a80ac1d905fa016c830825d06d2191c80a8de302d241e624b8074a0eb35e40ec90731b42085c82f8d07019e028417e805b0e2e31f406c80dd1a4e376c7fa8f530532377c02690670e8a1e84837506780fe41ac3d687ff20ce40246eb868d0b220ac425982c70996027a804c07f0e2e4022834cd791b42085c83582fd00b61c7c38c86d10d920a5c14586611bc60b84323825d0f461d2441e89f70d560aa45824fed83b2417403f90391af20ab483490731b4241d4065821705fa016c7f6906ea0ef16446144feda0be341c83582fd00b61c5c3d187a70e921d3c3b987f9016e3fb40e38d271bbe3d4c82d8ddaa0eb40e46bc82ad20ba41cc6d0821700fe41a483582fd00b61c6438b86d10d92100c203838b06d23f5c12d80cd20be1e8c68387490ee602dc0e38ddf0a1219a46e98dd70c961a345818179184541ce03f906b1af20bf402d871f0e361c6418582c105b2100c20382c507160da400d82111fae10d414c829b04b605a43d380750e9e12543fc8dcf1ba610e4838c64b091141a638c807900f6341c6d08fd30616418e01282c4a0c3016c38c825b1fe208446d0830b05894176156906b207235e417e805b0e32409c65b900500ee3684830906920e2418c05b840701863fb4693821705fa016c38b905f1a0e374c0e3864b1bbe09747a9905d1bb53fb60df8fed1a0d41c610b82fd00b61dcc3a487a320df0974836c64b1ba541a6830871907fe32dc0698d270832371a830d0391af2409c8028da1042e32dc156906b05fa016c1b4825b0f461d243b9906120c701dc0de81cf016e034c6935061a0c2376c6bc9027200a368410b82fd00b60da412d87a30e921dcc65b807720d6418c05b80d320d2349a835c4ff1ba541a665b80770e2e3d4c6ef8501016e034463e81690e2e3d4c82f871f0e3a1b4c36481b901fe40ba833c5010a06375c6e990658d1a10f42c884b4a0c71c5c82f8d07038e06fc6ef8f531a4d41866bc9027200a368410b82fd00b60da412d87a30e921dcc65b807701ae13d405b81bd20be341c0e3905d1bbd417e0408feca0bb016c03b84f505fa1e8c3a4877301ae02dc0de87a70e9e1fe43d087450ffe416c2848dd71ba61a34268843d0961416e27a805b0e2e17b42b28dd30c96123282cc98513221a7c4c4505786fa0ffa82ac4ff1c75414e07184f51fd14146044831d209f1d94826c85b0f71412e04290498a060332823cb53169a1a7c5a5504590961dca821c719206d41063a787bea07f0024244503d80f201ec681503b81c6036c6495039861e1c640ec903786fa101a81ac0611fcb02dc7f28756a00f20fc3c54fd78e3e1c6c38c80bb01ce3f5a200c719206d0ab638f8719055a401c03f8401012a0c3c81a82e1206f088c1625035812a3fcc7025033a0421e427f9c719082e0dcc1ff4095880235c46ce821300b60ab4163871f0e32025405280b1037a3fcc6a2901b1bce0b841858407080640461b484091f15) (ReplayFast.packedGroup 6 0xc0418684c919fe34046838d191a220b4402d825b00fa13ec65287a7013e20a42658777100212c421d8d0d09c6344c07180b707d2316a153c2a720be43ec62d83e3140a342487b8273050a31a46808d0700b2036c7f8879f168721643db8322942300d40324a0599fe0b246838d090d821b44149863b1422297c5528233140928461c58387142208cc5a150fba0be0f74163871f0d821b4438d836907ce0f7c47b8b4f21f634241468285072e0e846838431148226341658ca5039a053c073804d0346009404f8cd704ae045c31c846f17cd43ee36086d50da233fc7ca82c91482341c1198c4b0c760a4c68450f987ce316a87bc2910516341c1648cfea1eb342c82fc1d320bd28161c58397140943ce18990f1860a0282877d003086943b60ea905ea1d70cec1f383b0a1d30c4c873c5070d69217e430885f1f911df63be885b0eb14396681868d1a213d3e7a78c68a1c713b428585070a1a438c7f480e31ca6391c2c88d12a1c705e42e68d14a1b7143435a50d3a1a60c5c38f871b0e32028418990db07fe101c0e78434a1b740148698fcf062e0284189871906d20764201840920be40f486f908321b6033c05480d501c6438c35a80c50a16141c286903b1b2233346898e531c8e38dc7f88043013e10f42c887a7099620a440084aea1c732cc6db807f21c3141c06650df85da0bbc6ba50dba0be436a6a6d0831aea36bc130825b0c92084c6df828f1a99436e18e87bb10961e8c841903d21b6098486ec6430d61436e8418d010d6a13b42868fe9038e36527e7c31701420c4c38f871b0e323f3c21a81cf080e09b435850d9887a00527e7c71907fe09b47e750d789fa362286ac1011ff5434e86690d18626400c867c0c90d69432e0ec90caa19b0c5c05050cb86ea053a7d9c3391f6543260de8d23037e417c68150bb90b21eaa7c1d0bb1f0632ca805c08306161c6416082c5058e084480550c788120c8a862c717098a42ac265802f0115430e10b864b04c5428e02d8ff121460982860d0451fe142fe42587a2a17b036c06a8c62a1770b441658d4ca1731e543adc84b0eb542de3468d8ca16b038c05b4fb386aa3ecc1d84e3f8c8e192c71f50ab8e2e02142628cc709be38da7f7c4ff1b111d1606f80db18d91d0610b805b0e320ac43d587ad0e821d143db87a11fde0c72854cfc50e114296291820ea0ef1eb482683209f8f191c6294f83859232b23a4c0451f05028e7e38708814340e4156871903b2028c050830b080e0dd46f8864b1af90c7e6c6864b1c65028605181d920be0ab405082f3207240f48529077215e0c7c6c690831b1213fc85487490d3e42aa827d04f011942ce42d8764a1571c6438b8c2f161e0aa40bc8fe79fce0c823a4d039014242a41568d890c8a1d246cc50a981c603544f5cd911eda32c23a4c2ad20721c5c6c484ff21060284179874906421edc3a090ab18511d261648d49051a35f218fc2ad2072076482f80a320ee42bc852903d063d1a861468df4863f0ab4325821700b6028417987191c661d2418f82ad0c96028438c87170d421a7c8598f6d204e331c4f589af01aa42a2859c0a10e321c5c71b8c2f161e038c854c17920151d26156864b0c8e38fc05082f30e320b241658d5f198e0a3c7b68e37207613d43a4869f05522c3a3a4c21700b61c6438b8c29161242a40bc8741016e1edc3b983230e9210243d183ff21630da47f8507783b2417c0519039055a41dc857cd01214f192c6875077855a429434684fb03b2417c81e80a301420bcc81c90a720ee36548418d890c8a10f46cc82cd215a0c843db87410ffa42ac25a50ad8e2e037c0718d211ea6364283bc71720ed42ae3b787ab05620acc10a81791a9202dc14780db18e9429e15690a503b2417c81e80a1059a429a854c76f0f5602dc0bc82b4a14f085c02d868d05e61c6418fc2b10f561eb43a087450f6e1e847f8836907fe102418f50a581460ab481c8d752147192c6d750a180f6016c10b9015213f0ac43d0909b90b61eb2822d0450f4542461038434a11b016c80a508b837e02dc04590858ede21643b1506981aa0b44190505b8e3e1c747fa807502d205940da4ff58e3e1c743a7c043008a06e2051c0a320721b2436886691721028e81c90830d921b4433481d920be0ab405082f30e3e1c7438c87170146409c802903d0e9e32cc6d780d509fe3094582906921223fd40db5009805e3d5c032825d0eae004c3a087f109111d3e0ec905f0146409c81c86c90da219a415680a105e61d3c804905b210a0b2c4fb5085a10632c46638c63202a13fc7ab505b80e64232804c71701be03546548f5320b51d3e84280e301aa3332051d0390d921b4433481d920be028415680a3211640f484d874f207642123a7c74f1edb140c804474f85e61c5c84e874f01be036c6368c69191e3db43468c22a13b13ec27f8e328e9f420c38c87170e9e36246878e33202a1a343d18b0318461d240bc90968e9f427480a87a71eae1d3c64787f920cd427638c87171a023634346843d1606308c24481790ea31fec05b87510ef13d5e3cf87a70e821d3c3ab87f91ead426e81c908b00fe420c36486d10cd2076482f82ad01420bcc6ba8daf18f213fc06d908901d6426c06590091b6610f424487f10ff21d043a787570f4e0194003825ca137076482f8d03207a1c6420380cd06d2))) (q (ReplayFast.packedGroup 6 0x452c696514d839a07640ed905f018e1c5c38c80d901b6034406e8cfd1a5a34fc6a28d27195234f48298f6d1a46452e69c83ad0d1a164457a4ffd9ffa0972259c2b10d3612ca8a4c4ff1a69451e3468da6a28b0bf402c80db168702dc5a1876ea287032406386b4a2831a74050484790ba211c35e513f842e0eb416382ae949b1c5c38c8a4d07be0f9457d4a5b8e2e1c6452d8b3b07ce2b02899c05922650fae1d683eaa27b1d6c3dd513b858e44c2153c0c701821c641088217054d44e606c913780b201a289ac5650bde178a899c03300c144c60178088a25f190c35c512d9b862cdc6b8512b8d72379a894c0891961449e17b82ed1b95449617b8e0ca24713dc71d51218d1a392288fc2ff1b8544762058322a23717d428d46578cae1ae288cc0c701821c647f8825b20e6348a822c5011fb92a6e8228260949b1c5c38c8a9b07c6293288bcd23166e347280bc0b7202e07ba88ac4f9016d44463bb82af221f20a43d950238e3235446d08083204543b68768d18966f087459b510b8fea121a876c3ad1b85438e2648dd68fdb212c3f650a1843a0b9284fc3011ae942163ee87faa0a701fc38c82d70581407618386b49f13421405b4cd78ee202da62ec3ad016e40740be4c4b816e146c7ad876e97cf36841d68dca969f020c4524b378e32020c16a82c2961742e40f34aff95560f9c62b4ab18da21b243324a9780b20344044806314bf1d6c3b34a51875a0aba520c07b055d28367e98101037527f61f1840c93670c0416248a58e3222924d0c85d0fa9263640788f58fba1db23b5c7b310521daa45ed01b1a0d22ee3e987e2914b088c18482c4912720fc3ba48518dce1c2240ec8631023217440e47d390a621423a6c777016d1d0680d90268d4f417c68444a790ba2042200c33906ad044e82f811287c30a5c70d42a7858a369a08ac4090e320a9a089c7410e32342c08a811308120a9e52f910f1ec5044e15387411a16045425391111a0e0bc438f871b080210b40898d03207a22941708d010516085c63482b101b61eac7c4831c82271c6c38f91110e82342c08a8401086210b41d083970226031c68382a70e3a1b043698309061a340468c805b22161a9c520898d029e03fc1f08cd68d4f0bc438b83e707d21cbc4498d1520a63d4c68944018e321a9a08ac1132222341c3a08d0b05e20a9c36a86c906d209a4680838300b60e2c1c38391022a0a941868d19080233f40e0840b01be22ec7f484ff1a1d100668c8d0705e21c5c8858401169e0fa43978d151ea6344c45d905288031c7436086d307c629044c6833907661f4c43087c306ae04441f0c1170aba2f9a08ac05b1a0640f410b909f1fe1044e3a09111054e1c7c38d83e11a02044c08a81cd08610f8668583e10e3e1c6c38c8401114a1d344d689fd07c626cc1c5842c8e9b1c7c3a648a59a161c7c253874d85c209cc68446a794be2b12253c719134226b208ac2a722220f843a0871f0e3609640898409085a10c41c583a3074204521f0c71f010601fc1728878822b016c8888d070e82342c17882a70e2e04541f08ab111262a5c868879f10b21edc18e80cf01c6033468990e31ea634643978d1487c304548888d070e82342c17882a70e3e1c641f389fd18ba053c01282c51a060b84850828d048e345c3368c4a822b444468387411a160bc4153871f0e3226b4585814f004a0b1468182e121420a341238d170cda2bfa089cd0100b6444468387411a160bc4153871f0e2e1c643538cfd07c23d8c57a89ad114e229456283e514a2434468487a70f460e1c1c8882910962834494874d0f5e0acc68182c50052084410e82e90346027466b84c715b204540898d11094e00521f0c6a719fa2cdc3a08d012222341c68582a70daa1b2452f838307220f8406780db01c603541078c691a26329482d807f1e810f8652f836900b60bc445e83e307c223dc86887a710521ddc87688f5016d43b627680cd0d6a03d468c84f51a25434602d871921a122f602d8719117a0c743dd884b0f4643467f8825b20e6340a353c7411a02016c8888d071a160bc415387190382102c06f8ac511762d3c18e8fe907ce1eec276884b0f46098435a86a71a312cde59b8fcf839a33f259bc1bd1a02016c8888d070e82342c17882a70e2e102c06f88bb166e2d3c7f485cb03b634523a0d1110e3243cc0508741219e100a3a0d111054e43b46838fcf1a020bbc02d90d3204e01fc05090f30e3e1c6c38c840921a23f5c21a81cf080e03341b4850b0a0e3444689807d01c61d0418e8d030f760b1442582110f46096a7e7d0d3204e01fc879871f08023f3c13982e0a227105c6845111854e44441539113205343cc38c9028a227442c82f8d0b22260f8c62d49a193fa0f9c4d04a5f94be0f7c1f38b4e94bf2ac41f18a5ea2272d34888c32b13f1443e1f28a50a21b09c41c142a7854e442e38c8b08a213081c2185107856a1ebc42587a3220b4054881c6430d5d0a9e82f82a71a11440637885c50e690a9e15390f3201d0a9e15390f4a1ff0ce41aa50fd9bd609cc13c8d590592372a87dd0ab1c2143e670884fb1c3d20060408719100143de38c90f3140b075420342a7a1f20a9a400c2c3058200940638fd2854f0a9c82f82c70e32340c400808304220b0a400c2c70e2e1c64681808305860b0400d8029043a088c05e80cb05d6) (q (ReplayFast.packedGroup 6 0xbe470f4cc3998644ac8a1905f054e2d3c81e81bd00b207648a68da71c3e0be405b877110b61ffc8b690651c2145b682f82a7169e40f489581bd00b2330c8a18e1f1b4e0be405b80c901821c5c8b5c4c922b210fc7044cc3a256450c82f82a7169e40f40de8059223e02dc8b181cd198545a605b91678ede21643ab8064a2c7450c82f80c901821c5c8af84c922b210fc6864cc39986417c1538b4f207a44ac0de80592286447c05b8775107e20948b18dc31b6e348c8b381db1b761cbc2fa85d0a2cf330c82f82a7169e40f489581bd00b2450c88f80b70ede216440280c901821c5c6db8d2303b636ec2c885f51b6614548b2c4cb0989455626585149987417c1538b4f207a44ac0de80592286447c05b877110b61ffc661915f22ca370c6d9843d03b636ec2c89154a2cb450c661915f22c70eb482f82a7169e40f489581bd00b2450c88f80b70ee2216c3c3876f10b21d5c032800502f9458602c802d00c9457e1538b4f20be457608990e51a31456e34684b4a23f0bdc88f4cc3a256450c82f82a7169e40f40de80c90182016438b84c509ba3db42658cc31b8636ac17f9159016d330e895905f054e2d3c81e81bd00b20bdc05b91591a1a330c017908b039a34c28acc76f10b21d5c02c8a10a2af1c7c38e81b6a257450c27f84fd03b6398a87ec5f51895438e3ad88089ec73d8c87181d91b95438e7b180c9018e438c83586b51bcd438e7b190e31ba543ee159869b096112b617b83ad0022004c0c184ad0569438e82f82a7169e40f47b18da105ee06f402c80b70ee6212c3fa80c901821c5c87d8de321fa122421b843d21c543f606480c70c86191489550fb9ec60a9c1408dc69ec7032406386b51ec540fe02c903e9ec743ec7b181cd1a893d8e02c905f054e43ec81c8b4f20aa43f47b1868922ad3d8e81e81131ec6455e0e68d229ec706f41d68f630e5e455c3d6885b0ee202dc8a484ff03a238ea8abc2cd056543f60e68d2ca1f71c6c38f81df054e032406386b5207210c45a7871921f643f45a98ac7169a0aa46e18da70e5e076c6dd50fd969e102c87e8da6a1f70a9c5a780c9018e1ad481c90550e361c7c0ef843120be06f402c871d22ae43ec04381b6a2af40f438c8fe916a62b1c5a686a321da387a87dc0c90816387c8ab84f509f613fc87d5157a0be0a9c5a7903d037a01647f3509da13a390c27b8e50a29b076c70b51458ede02da88bcf6d1c21429e0038064934f102c1d689a6a0ab449c1788da6854f032406386b5054d3f7610b8ffc9b0b13f468748c3875a2bba153c1d9054e12ce25982fd05fe3602259cd9d05f6387a153d14d039a07640ed905f037a031c06080590e320a9c68c8d451c3e398c7ee8079016e1dbc42c87570966370c162821d1ae2058489944b3a0be346403c81bd00b23f7405b877110b61e1c06480c10e2e0eb40be8181002200142c88e51098a390c265908b19aa3db480f8e5a854f45340ec81db20be0a9c6ca8e171a2a12cc6dd83ad20aa12cc6dd821720be345403c81bd0192030402c8717016e1dc43b9885b10961eb43fa82b50d1a39242648e3b086e41c2259d05f1a2a01e40de80c9018e030402c87170e320b1401482110992392427d8ffd0c9638ea153d14d039a07640de80590e3e1c5c38d8501214e10c425988c300f202dc3b9884b0fea36141538d211b0236346bc872f22890a9e88b871b0e3e07640e68431018e030438b87190422084c15382c520461cbc6918db3228b102c2c88b3aa22f14040de805900f202dc3b9884b0f461c6c38f81d9039a10c47fe825b0c960da4706872f222e451469c85911499445e39791450816445c526514580f2140438b8b3b228a445e2c88dd691871c6c38f81d9039a10c4280905f037a34046858cfd1a0e1cbc20588c3228912ce0ec81cd214e140482f81bd00f612cc6808d0b19fa341c2059144a14f14048a6905f037a032406080590e2e445c0898d01214e40f487280b709921dcc8578d0f086e212c88cc7f50911429e82f81bd018e030402c8719058a414c1088ca500ee429c7fe51178a0245340e681d9037a031c06080590e3201e405b876f0ee61dd442c884b107e1d5c3fa87a3104a12cc6c291571a4234b469c8d23222e1cbc2c882c522661754012911902b215941b48152a2af14048a681bd00b201e405b877310961fd42598d850eea20fc412876f10b21d8c0ec80c701821c648ac872f22ae16446d982c120a60b1c8988ccaa2b301e406380c10e32369c1609053058e44c465f5157837a17cc2e851558d0e12d28a8c7171b4e36cc3978591184d361606480c70182016438b8719099200a421b82c51aea41c46d744b38a0245340de805900f202dc3b9884b0f461dc442d87ff0f5a1dbc42c876303b2032406087170da21b2425984c5099219a42659151087e14447b68d8522aa43126c2c0791b0a32c401a808aa2ab01648a9c64b2029454606080c90e2e07640e68501037a016403c80b70ee2216c3d687ff0966132421b877310961fd48a88d2120e234d28a8c1db039a1c6c38e860b01821c5c06481d90a0206f402c8079016e1dc442d87ad0ffe12cc26284cb0ede216440287630e32454439783ad160e2bf42fa90c50c9636428a8ce150bea1452259c0790a02453c6c082a71c22164434684b2a29f1c6439783ad0d122c328a5c7170e32) (ReplayFast.packedGroup 6 0x447c05b876f10b220146e1872f18b646ae3498516a34f021415380cf01b6034406e914b019a140c6ed9053199946660bd83dd09661c5c7ee8085208a071c03c80590e3202dc3b788590ec646648d082c1058a00a48d384c6a35300bc04651a789960b1c8d2c059016e1dbc42c8763011e02746588cc72347192c81f51a18e5e05ec8228079038e0f742598059016e1ddc41488411b5e35d48cec64b0d5946660428079054e1c5c38c8dc305820b141638029043a131c6b884cb1ebe00cc0468cd49fbb16447ee91990b2246746d9817b1c51467e2b28154a33b05ec8228079038e3f7417580590b220c046eb80db01862294728830b1c221cbc18f914f816e1ddc41488410d593f760bd85911ca23f746d982f9208a071c03c8059233a02dc06c80db1a72375c80d914f1c2146760bd85911ca23f746d982f9054e1c643b9884b0f4638a4708840706d23f5c81c8d8ca3371cbc38c8b0ea30f394436886c90e32461a7eec17b0b22394482281c700f23f7406d80d11bae414c6655199a1e638428c3c669063e2c1a883d187055d3f7602c8719010622941628d8d04220bf418f8ffc9faf01647f84e29a29e39420bdc07900b21c5c0bd8fd71fba0214285917b099238ec6dd843f1c5200d48838e531eda333c068918305d60c1c1888ddf1b2a0b2c10b82af00ca46563ad87aea20f01e402c80dd09e21ad417583131c2e07148b44fdd9fae05ec03c80591c923f74283919505d60c1c1888313061a377c6ca8e171b76036c10b81c5233212ac88351998a0e465e02c9188a32b439c7ee518f81b613dc81f4fdd9fae392403c80591ca603742778fdd01960bac1888313061a365470b8dbb042e07148c44fdd9fba1ad2833c4ef00b2419a86cc05909113f767eb8e491ca63f7486c8e16a2ff3fc486e8f56a233105c6fe4fdd9fae38ec21e80c509de037403c8059038a3f746dd82f7213302dc3b9884b0fea43742444fdd80b21c6445282c51b2a087417d8cc31ad53f5e7eb851122fe0c34188830705d6032c0618591038e05ec03c8717231e3db426484372322464c02c86af0c8642647ee8d88a133016427e90992231464e06d80d1196d446602c9118a323071c03c8059229636bc068802f09fa45a28c7c30d06220c1c17580cb00b236cc6eb8d8d01b63f728c5c0db09fa192481f4fdd842e1c6435786431ffa172c5874fd7a2fe0c4c17580cb0186164438b8fd71c1a384470a84c50992132c21b901e9faf45fc188830705d6032c0618591038e01e438b8fd72316131426484cb086e440c7ee518d900a145a7eec1c700f23f746ed8e3701b613f481f4fdd838e01e402c80dd09e6407c7ee8d88a31701647238d8d01ba13cc10b9189a2063ff28c3c695056945fe35a91870b22142c8bf5187a1ce461a4d3cccb05ca0b2c4d3517d8e3e1c6404182c1058a033410e917ca30f05ec7eb82f7230601e42c88e4701ba071c02c84f3016e1dcc42587f50ee2216c3c3876f10b21d5c1538e3302fa461607d8011000a45c6243806322cf1594853c15902a1422e02c90a69faf16440e380791fae45ec6d7916721153f5e72384f322bd0aae16490d282f705ec0bc82ab1fae385c18990d9a01e37f27ebc0790e320eb46dd8083114a0c348bd82c51b2a3924108821d05f635ac0198fd721ce394a7ebc05901ba13bc05b877110b61d0c86c8e3a855745c41558e0d06264612155d1710b2205ec0bc807900b21c5c27e8fd7230e144428390e9222e3844068802f010a131426484cb086e022c3b387651096216c3a38771002a0aac05b51878b2245c438e871722fe021428584c50992132c21b843f09d6021c8c282eb0626407c88b51858b2245fc8c1c50b0d6945fe708831322fd400680080b69faf3f5c28391751b4e460618986b49faf0a9c38e87172302021428584c522f613246d3843f0626403c27580cd01d23f5a8c0cdb31c220c2c8bfd00f1be945c62c883ad22e236bc8bd8e32a2fb03ac174517b8e32020c18682c500521c5c28584c8a2f3190c7fe5171875a16440bc8079054e016438b84fd2116459c28880f50a0e45d46d9914b010a1314068802f019a132c04582eb1f11459e27e859100f20a9c38e871722be021428584c50992132c0148437087e13ac8b880e7203e03341868db6a2bf016438c8db31c8e020c452830d01ba457a845c4fd0b2201e402c871722ce144428391751b66348c8a58085098a036401784cb211645de17586b4a2eb141c8b9c30d0d69459e27e859100f20a9c38e87170e32459c042850b098a13242658029086e10fc275808722e2407c8a5830d0589407e03c80dd203d45c638c82eb05e2033416280e91b41459e02c87191a7236cc06c8083114a0c348afc2c51b1a087417d8d63198702dc0199166854f031c064905f1986034406e82a7194a344c7b686b522bd0a9e0e682a6a2df333c7b68e52a2db33547b68e5aa22f385c70a8cbf0b22445a8a5cdbb196636dc2c88f6d1b650a9e66180db01b20a9c693914b1fe634aa8a5ccc301b2034465480dd1a7a3db41538b4f1a46450c6a2914b03b634fa8b1c3ad030544ae7f98da49ec71de405b4cc399863d8c89582a6a29b0eb487dc68d095a43ea895c2791be144968928b4f1b5d419688f90649987417c1538b4f207a06f402c91432256330c68c8d0322c60be405b50659b4e)))) (q (q (ReplayFast.packedGroup 6 0x16405b877310961fd43d18dab1b5e417483ac30d225d417602c87191b1236bc041830d20e936ae38b82a70a1a17b42b2805913d610f424349eb9b6645d48af43ed8a1a40720bdc17b07da27ac71d8dab22de46bc70b90f1037e4172878ce6321e20be427f807900b246d610b91b18c963ff28d7d16f00f207141d691aea2df034406e916ea35f398c17c8e3b09fe40fc587c719161e469e34f8b08a33b131c8a6c4cb0a2d44ee2b2806302b205526d5c17b07da398c4f58e3b09fe021403c8dbb114a365417e864b229a36ac70b81c5227545361f68dbb13d6036c8d383011bbd44ee81f8e3a93d705ec1f68e630da21b2438c8e4913d6036406d80d11a7e377c667901b1c2e403c6dd868d075a38ec89d865f1cbe1914581513b852637f288ccd951cc61b4436487191c76445e33490538c962c0a807c30120a527ae1f68e4913d6403c70b50f1a0723652807c17b07da02847eec2a70e320c1488c84029b5701e415380590e32020c452830b200a3654162840708060b1c17e821106d2102412d87a70f3e20a442c87770f6e02dc18e81bf1bbe406c69f49eb82f60fb473184fb00f201640e282ff016e1dc442d87870f5a1ffc4f58b4f229a36ea4f5c17b07da398c27d8079038a016417f80b70ee2216c3d68d9513d636ec34683ad042e0ad24f5c3ed02f6398c27d8079038a016417f80b713d6377c04182ff0e323f9c16382c3043a0b4c6b549eb81061dbc42c876307da01e438c830120a60b0489d8cce87db05ec7ee8dab13d60fb480780d101ba40e488b500f9b5605ec7ee89eb07da387c17c8085208a071c03c80590e2e02dc3b7877310b2212c3b188050fea403c81c8dcb1c1a2c1c70a90f1222d1f6e16587daa01f05ec8228dab1fba27ac1f6900f1c3d2c1e0428059160d466604280590e2e4662807c2a7060646cc03c81c705f2403c70a8ff31bf1403e1818059016e1dbc42c8791054e46ec02c80b70ede2164402877310961fd40428b078e2e146c28b85c10996121c21b84c687db071c03c83ad07da0c0c8d883ed0606403a1f6c085054e0fb406780db01a20374066916d0a061cbc6ed8b0701ba0a9c04280cf019a140c71b80db1bb6466e322827d1cad2c1e36886c90e322c1c13e865e87db0bdc1f6900fa336403a8ccd0d9091a10dc2e09155a2aa131a807d04505ee016405b877310961fd43b78859100a1d8c38c8e431bce46648078b0ea333021438b916d1cb643c616585030fb745948d443eda3360a9c8d9904500b202dc3ba883f0fb61dcc42587f50ede216440287571c86396c80783ed06d240fc321826f043635c4838c03300c927ae6d58fdd02f646744f5907101b6034406e9117060a46ba838c17b1fba36ac8ce89eb010a1c5c06584c9086e0bac82281c700f2016405b877310961fd4878817b1c3e016470690711b0127ae04287170196132421b82eb0d921b4433482a5208a071c03c80590e320f741d68315233202dc06880dd215645b43978b070c9627aa8ccc71923721dcc42587f50d921b44334904500b2367472191990b92121a8cecfdd054e46d48ce80d901b6034406e9117235e46f68d9901b1a7946766d5817b236a46748de904500f2071c70f82f900b202dc3b9884b0f46454c0508d80a37b0284706519d82f6411403c81c71b5646d470f82f900b202dc3b9884b0f461fd43b78859100a3f7415391b3237a471c03c81c705f2016405b919d2381471e1538719201e471670691c38806105c6f851bda37a38da8cec76f10b21e44153919d237738348dd901b0bea34d28e0c2a70e32453e6c0914f080546763bb882910820be48ce51bf86d2101a8d9c085236546f617c82a700b21c646c88e15042e192c203836904c546ee38c8e0d0806406c20481ed1a6946d60bd8fdd1b56071c03c8719075a46d48dcc72f161d46de21f80e909d546d68da80d101ba45b28dacd9d042e0bdc36487170da219a4042904500b202dc3b787710ee6216442d884b0eae20143d687f5055e46d46f38a11059610fc66a84e1098d46d67218085208a0a9c8cc900f1cb646ce28191a581ee0332807c059201d466638c8b072323192473382931c09403e04287170b92170c2438515086e132c2634dab9b56403c80fcb4f2072369a807c17b1b56387c82281c700f2403c80f82eb06160c047068d811b96192c8acc0db207d407e807817b1b56387c7ee82a70e32469c80f84b305e60bf42018d79229f105c6be501f8e2e021438c82c50052131c26582c1058e41140e380792349387e1568e1ea01f36ac6d3900f02f6370c6ba82fd1b5e3f7404287170196131426484cb086e407c8c8500fa01e36926d5cfdd010a05ec82281c700f2016438b915901960bac264843f229e2d3c1818dab1b4200d406d9168a29f3f74042871722b2032c264802905d61c648cc83010586453c8d8c0db01ba46be8c98f6d1bb5453e163817b0e2e3f7404284c9087e131482281c700f2016405b876f10b21d5c508872f235e14447b6807900b202dc3b788590ec6021438b84c50996023c8628cb10c96453a8d7c71d234302742754a1180b2284471751999fba021438b91590196132421b84c509960bac0bd8daf1b86407c8d080d1229545667ee817b208a071c03c80590e2e469c8cc8b4f223e02dc8d685e722b236aa8d6cb4f1b6e411403c81c700b2) (q (ReplayFast.packedGroup 6 0x143470f850909da36cc6c68cad85fa32b23b2c02f087a134404587670eca212c42d87f5100e36aa350c17b0e2e1a8406c80dd1abe473a8b6c5051c6d357e0bd86a101b2034406e91dd00fe036c88b90c5075a033c153805f0e2e1b4436487191abe477c80e91d122da19a47b684c51b221384325849b159d477e18180cc9abf05ec2848d5ea3bb1c5c6668f531951474638b86d10d921c6480e866923363d4c69c8d451a421a34829519b9c8e396c34687aaa22f1c5c6938f531bb5431638b8e271ea6348c8078ca89c4f33348078db699ab370c8078cd49abf1a8406e80d101b602a40bd80590a0a14347178e471bb6333421e900f1b6e0eb434687ab114e216c3f9919b0911229e3c387ad0ffe229a3d5c6d10d921c6488b8d908d4305ec153871f0e2e1c646af82a505ee0eb435085090bd2431471387ab2276374c88390ab2376474404382cb1c861a8c17289aea20f13d48dd8e428f57021438b817b0a12132421f8e2300f2362410b803500b201943ab88590f56441a7afc695055d389e862817b0d4214246af82f709fe13c47af91bb19e3021438b8509099210fc21b802719e23db47a9871f0e3a05dc0db4cf185ee01e415380591b22389c10b803500ca1d5c42c873f0f3e00547f880fd06d233c40a781671bf13d7e042871702f6142415384c500f205dc38f871d1ebe447c72d513b810a1c5c264843f098a0c0c8d980cd01d23daa862c6a1010a1c5c0bd850909920a9c2f484c5099610dc2f685651abe0bdc03c81c500b202dc3b78859100a1dcc42587f522761d8c2f7851521891a860bd86a122f238cc0bd8d5f0d4245e41d684ef095613b48e891dba03a42728e8c3dd0e3e1c5c38d87191c6e374c7a98d35086247362058ac4a2f31c5c15384ed0bd217bc0e2805909ee13c484e8e471ea6439c69c830702c2375c205908b80d242e40f746a19abe0bdc0e2807900b202dc3b8885b0f0e1eb43ff86a12116229c719508b8d4205ec8458e43237645e28d5c3030d6945e60bd908b1abe0bdc03c81c51b12085c8cb8e42a2c301648bc508b8a1a390a350cd5f05ee01e40e28059016e1dcc42587f50ee2216c1d6817b054e1c5c350908b0bda159424387ad00f2004c34482b4a117357c17b8079038a016405b877110b61e1c3d687ff0d42229c3b78859100a1d5c1d6817b0a0a391c84591ab056944d602c90fb80120192827c5ef0a35229e1d682f7038a01e487d46a182f61a844538e511ac714348dd46a1a09e357c17b8079038a016405b877310961e8c3b8885b0f5a0eb489a8d8d1bae085c1579015059219246b186a11c99413e0bd91cd0606229c86d8e50914f357c17b8079038a016405b877310961fd43b8885b0f5a1e1c3b78859100a1d5c1d6817b054e1c5c38c84ad209e36ac24384cb095213442b29161114e0acc2f682c7017e143404f8cd4a39b05ec89a83ed1ca144d66af82f700f2071402c80b70ee6212c3fa877110b61eb43c3876f10b220141d6817b095a413c15380590e2e36ac24384a90aca0ad42f682170a1a3672827c2a700b21c5c8e68e2f8a0a143472d4dab80b21c5c24391350a29357e0e2817b00f21c5c38c8dab010a142426284c9099600a421f8d5f23b245ec16282c306020b1c7178e431ba6388c27a80352156413c8e84e2f89fe13c4717916d142200d452f808ca3b31c5c0bb871f0e3a36bc2788db7238f3db488fcf53036d357e38b82a70a1217b42b28085099210fc21b802907ba016438c911f114a45ec16284b3060202dc3b7877310b2212c3ab87f5142244ec6af8d88a2770164243511f8e2e142404284c9086e01646d791cb0fea212c3b980b705d6460c88f4dab82f636ac84e91c705fe07140bd807900b202dc3b7877310b2212c40287f522762d3c6d98daf23af2d3c02c8717087a472c2828db723ab146c89a8486a3970a9c02c8717239944ee8e382ff038a05ec8e58cad2276071403c8d8905fe016405b8d5f81061dcc42587a30ede21643db875705fe0a9c02c87191ba6474416382c3004a084410e825b1abe0da489991d382b2053a8e8c2ff0641473e69a8f531c6d44ee17f8079038a016405b877310961e8c3fa876f10b21d5c15391291b1a0c7c12e82610026001c1b4913b091d44a603c8059016e1dcc42587f5054e1c5c21e912920e2032c8e6c5ed0aca121a838c0830ede21643ab80590e320b1410e90711a9144a621e808300b202dc3b9884b0fea0a9c38b87190c96123c2b285ed01960b141088ffc995b020c03c8059016e1c641808b37201e0b0416282c7042232b43b788590ec601e46af8cc700660222656c07900b202dc3b788590ec632b40199129226301648d84cad8ede21643b18079226232b28e5c2ff00f2071402c80b70ee6212c3fa8db31aea36bc8e4c2a700b21c5c21e864b091e419c2b28db70a0a17b28e3c17b1b56394484e8dc3010622941ee84b3038a01e402c80b70ede1dcc42c884b0eae1fd4721908f887a020c15380590e2e1c6424380650aca00bc01985ed19aa35c4065908ea25b1dcc42587a30ede21643ab8dc3010622946ce83dd09660a9c02c8719225a0c041099133058a096c0ac802506d2053a6d5c50d1b5646ee18886b49b570fb48788dab237345bc7198daf09de45d471b516f89ee13c46d991751c8d43c617882fb1af136ae28681c500f2) (ReplayFast.packedGroup 6 0x1fec47ad0dd20cd1fee3f987f510b6212c3ff8773095e02dc26882f5197e403c6d346a189e2144403c82a700b207143fd84b30a1e02dc3b787710ee6216442d884b0eae20143c387f515b2159435088f502b2058c03180090062436467d864b19bd23d6062871702a223d401385ef22a91a860bd8177054e1c7c38e86d50d921a840ab81510706059c0da4ad98ee6212c3fa877110b61e1c0e284f102f601e402c848713d700440bf47fb838a13c403c80590ff62b6405b82fb0ad2365247ac0bf0daa1b240aa820f084a0e0a3fdc50b038a032c06284f100f2016438c9141016e0bdc17d89eb1aea10f480782c1090e32c416387fb09a223d48d4514180b21dc43b9885b10961e1c3fa84bf090d2b6628580cb09e21dc43b9885b10961e1c3fa84bf21ba4362350c1c500f203ec0bf44bf838a05ec03c8011087a060c1d689ea82f70a9c0bd86a1097e033c06c80db01a20374587911723ba0c1480d807f1a7a1eae28280cc897f474425f9141097e1eac0bd82a715b21a840bb871f0e3a447c8a7830501ee4756066807f036d474656c86a11c3e460425f50ef9c3e0c4c153871908061c5c38f871b1ea643ba3d5c51102f60a9c56c87ab097e02848a7c7170bd21c7438d901b0c1d12fe25f86a11c191eae3508ad9097e460470644bf82f61c5c1538ad90bda1594350807900b21eac25f914f2376387c81c84ff1b962c3c17981bf02c2470605b876f0ee6216442587570fea018c0048486a29f12fc3d58ad90d4205ec03c8059229e387c27f91c5195a1fd44258773016e06fc0508b0f8e2e2c3a8a7cad9097e45dc8a784f702f61c5c35081770e3e1c7435a83131c2a46f68e38e10a29f12fc0bd8717054e2b642f6856500f201648a790fb816e1dbc3b9885910961d5c3fa90fb090d453e350817b0e2e06fc35a8313161f38547a98d2c897f1c5c0bd82a715b217a42f785ed0aca1a8403c805909e212fc5a791bb1c3e40e46d382f90a362024407884b0fba1fd43bc848d016e05e458744bf89e21eac38b817b054e2b642f485ef0bda1594350807900b244ac70f8cad229e05e405b901f097d453e58791c0a25713c402c86b505d60c4c1868da71b02085c7f98487086e10f48e78e109fe71fe441487a7220609723d5c71702f60a9c56c85e90bda1a8403c80590e321eac89d83031fe6447c8d58e1f213a44ac17c91c9016e46f48a751c98e3206fc81b8d2ca37b10f42b280590ee6212c885512b969e1c6481b8da69fe71eac18182a70e2e05ec56c85e922761a8438c914f00b22b640bd8717054e17b42b285e90bde13c47f951298c8644aa3d5cad90d4205ec03c82a700b2407470f84ff225247248e287f510961dcc05b81bf0f56447c69c8d2d060a46f288fc7171ea6406c70a47ab8d422b6480e8e1f09fe01e41539129239201640bd91c50fea212c3b980b702f206fc3f888590ec605dc38f871d0e2e12948e890c5010e00bc04584a9223e1eaa8e2c4ff0e2e0a9c2f6856500b2471421b843d239e0c7c24651cf8e2e472e04284c8a3930bac17c82fd1aea364404191a4a38b13fc8e551298d422b6480e8e1f09fe1c5c0bd82a70bd217bc2f6856500f2016489484bf2392192c8e28d8105f2406c05b81bf1a41472602c8ad902f61c5c15385ed0aca17a42f786a1203a470470f51c58e2e1c6418f864b010a13246ba80291365470627f912b9fda123225fc4ff0e2e1dbc3b98859109620143fa8515090e12342658437097e0c7a894c6a115b2407470f84ff0e2e05ec15385e90bde17b42b280591fe710f42438fed8fe22164402851a95b31a840bd850d15b2383405082a701961c6435091c515b31a840bd850d0a0a2b6470a80a1054e032c38c86a102f6141456c8e150806105c6fc4ad98d4205ec2868e1f0a1213b403c80590e322b6417c8fed207238443468b0902f202dc3b78859100a133c28b4fed82f614342828ff30d42387c56c82f90a1213b403c817700b21b4436487190cd23fb4346901f016e05e45844fed854e01646eb831f1fd9407e3b9884b0fea1dbc42c880500b244a27f9c6a102f6142480f912b1c223fcc6fa512ba2561a840bd850d1c3e2b6438c91bf8d1a2c22895d01f02f6142406586a1054e1c64895914fa06e3842895c4ed00f21a840bd850d1c3e2b6417c805902f202dc3b9884b0fea1dbc42c880522531c5c21e91d4a03f1a840bd8ad90a12032c1538719203e44a47088403082e37d2894c17b0a1a1b2436886690d42387c06582a70e321a34581864b229d407e350817b0a1a387c56c82f90a1213b40658079054e016438c8179016e1dcc42587f50f46470410b864b20ce098c8df8e1095b31a8480f817b0a1a141456c86a11c3e142427680cb018a05dc36886c90e3219a465482c1058e357c0bc90c9961e422638c8b049abf32b403c805922523f9c6eb4cad85e60bf46bc4ca980b2017c6d08d750c96422256cc6a115b22d3c8958da695b31a840bd850d1c3e142428284ed00f2016436886c90cd2357c56e8ad91952403c6d38d7520360bf48e490c90ea132a63508cbf195a406c0df8ca895b31c7404384d109ce2b6256ec719063e2c1256cc71915b22b7434f8ad69abf1a840bd84ed019601e4153871902f2357c3b28cad201e369c20184171b4932b6350817b0a1a387c2768cb3195a32c26afc6a102f6))) (q (ReplayFast.packedGroup 6 0x3f7613c8dea997701e402c80b70ee2216c3c3817b227e14448d68262863f098c5a7817b0e2e1c64286850b11ae0c7c46cce0d1b5e36ac71948d7838a071c70b431f80f2016446b80b7063e236417b8dea91b3098c5a7831f1b49235e2858263060612fe86e82ac863f09e413142ad8ee6212c3fa877110b61e1c83390d9097e3842131c2a7063e098c27688d7203a0c1415684ff1c6e46cc84e48d789da1444278914f23b9098e18f8305054e05ec38b82631976235c6c880f7236640740668d8d055a020c46c868d1ae9235e18f8719060a0a9c20184171be232ec131831f0e320c141538403082e05ec38b86d10d92407415686690c9637e446b91a49977098c18f82a7203605ec38e87170e3614448a7860b197634846ca85f5183132ee80d8cbb060a0f747ee86b51c3d098e131831f0e320c1415391c29fbb451c28882a7060a1c64203836920361c7438d860b213e3f728a3c2a7060a1c642018417203634aa84fc07900b20bf40bd87170bea307460b869f1535098e18f82a7060a1c6420184172036098c0df8d2a84c7098c18f82ad0e320c141538403082e35f4153831f060a1c64203836900f2016417e864b1535098e153831f060a1c6420184170a0e098c6fc4a9b953602da131c31f2036143465d8719060a0a9c201841704c637c265dc1c7037e34fa131c31f0e320c141538403082e098c6be448385ea3fc2131c31f0a161c6418282a70806105c03c826305ea43746fa843d20ce1c6418282a70806105c0bd80790fe6216c3ff84af09a236948078cba84c70a9c1828719080e0da402c80b70ee6212c3fa87a309064364009826289070c1486e431f890605ec18f901d19be3832711c7170106451c46c4cdf9c3e360438b86d10d92388a18fc31f090638546c0817b0e2e1b4436485071c1a19a47148e1e89070c7c0bd848309da337c80e909f238f1c5c0bb871f0e3a42748e38e36a13f1c5c27682a70bd205ec0bb871909fe427472d8085098a46cc291830121da2b3266fd09f208a398c27f8cdea13f13b480e448389060c7c84f81c500f20164153901d096602dc3b9884b0fea1fec8e2876f10b21e4438b85e90bde38dc7a98d3523c705840f447fb8e2e0a9c2f6856500b21fec721509f82f61c5c36886c90a0a1434717916d1b22388e3348e2889070c7c0bd82a70e2e1c64241901d1c4636546c88d9d0e5e03dc57d88e1019a0eb484f4e23838a01e402c8483203a12cc71180b6a13303dc8a05073899614c2711c4b302f61c5c36886c90cd2337c7118e298c963092711c77110b61eb40bd80790e2e1c6489683ad042e3d7c57a4483863e120c2598e23038a01e402c80b70eea20fc412817b0da21b243348e291b2a36747f6c5690ba938a60e2807900b202dc3b9884b0f46032c062817b0e2e1c64714864b15e6309c1d683e70e5e36ec83982629c53071403c8059016e05ec38b87191cc6396c89685031c5236ae1d6868b15e9120e06581c5063e01e402c850b0a0e391c6c88e37087a0bec84c431f9b56120c6c0831f054e1c5c8f185ed0bd240742b285ef1c1a3fb435051e382f601e428685091c1a387c708864b087a419c8aa91e18fe6468e42d87fe8907120c6d5c4ed09e213d480e8e4289070c7c241901d096636aa8a0c083060203326d5c717054e17b42b2901d00f2071402c80b70ee6212c3fa86a10ee2216c3ff876f10b220143ab85e90bde390c28a84cb1b5638cc89ac085098936ae0bd8079226a13448ad8cc7201e36ba350c0590ff5120e0e2831f02f601e402c850d0a1212cc05b876f0ee21dcc42c885b109620143ff87f5090636246c68d9d087a45046d5448380f2071402c80b70ee2216c3ff87ad0ede21643ab850d0a1205ec3508e33090644d425746a180f2071402c80b70ee6212c3fa877110b61e1c3b788590eae05ec15386a1075a46168c281828d4301e40e28059016e468c896431f863e1a8470651dd89e638ea350c6a1063e05ec80e8cdea3a3016405b876f10b21d5c03280071ff91a8618f86a11c1945568ad84af1b4e13448078cbe8d430c7c02c817b0d42388a89fc3ad0301175639785d49c4705ec66fc7171c76390c4f5c72f185d1a860e284ed0196031403c87190a1638cc6c482fb016e1dbc3b8885910b61d8c3c387ad0ffe120c2578009095a36bc80782c1198e0b1c046448385f602fc0628079099613342688e23198e403c0278daf227e027a18fc17b00f2016438b86d10d9213c4350901d096619a418f8e171b02387c0e3864b016e309c3b7877310b2212c40287f50a3617143fd431f8d42407425984f100f20a9c02c87170daa1b240e280b70ee6212c3fa87fb0aca27ac18f80850992009c0ab815102d60e0a18fc77310961fd43b8885b0ffe1b24368866909e205ec03c848321b2337c18f864b095e45068ad84d11aea403c6584cdf8ad2398a241c717087a120c7248e5115b31cbc61349eba03a1dcc42587f50ee2216c3c3876f10b220140e288c309e227ac86c864b1b2a446c69048c38a221c6c38e860b02f61c5c38c8e631a8a44b42fa88c293d705ec03c89ea8ff7121c2468437087a473c18f8e508d4313c40bd807900b21c5c36886c90d42385c6c081c70ff6387c25986690c9602dc613876f0ee6216442588050fea146c2e2848c8ff7032c278817b00f201642858e11087a) (q (ReplayFast.packedGroup 6 0x372c6bc8de71bbe330e397864b184d0ab618f9181063e46ec1538717055a071446b85ed0aca44aa156c26300f20a9c02c82ad224e02dc3b787710ee6216442d884b0eae1e1c3fa87a3195a0eb46c08ff100ca01a41b4800902b2467c24344bf80f201641319127016e1dcc42587f50ee2216c3c3876f10b21d5c152817b054e2f9c8c242ad84c612fc15690f105de3602156c31f00f2016405b876522f60c3489782ac8ecb01e46ba910323a112fe1318dcb1b4245ec892431f82f61c5c18f8b4f097e40e43b281c511ae387c6d385091c221a34614476582f60c7c5a784bf2072419403c80590e2e02dc3b787710ee6216442d884b0eae1e1c3fa8765195a0eb470f8689185132b60bd807900b246923b2c7171b4e370c6178c290e5e1a7c6dd90670a1236ca25fc31f01960a9c38c850d097e40dc46b44bf863e032c1538719206e142c065826300f2016480d850b063e2d3c065826300f201646d38da105e212fa18fc17b0da21b2418f86690eca2b760e28e1f11eb1c5c6178c290d3e30923b2c263063e0284131831f11ea1d94152807900b202dc36486d10cd2330c6568d951b02367428483ad203e2b72661c2a504c623d40bd8cad1b02427c6ce4cad80f2016405b877110b61e1c3b788590eae05ec0bb91d100ca192c0028e1f21da060a654cdcb213e379a47ac4b3195a02523b2c2630196031438c81770a220c7c3b282c1058a0b1c014807900b202dc3b7877310b2212c3ab88050fea23d42878d5f211e394247ac71723391d9636486d10cd232a46e1431f8196098c15380590e32143418f80b1038e235c6ca8ddf0806101c20483690eca45fc6dd47658196031438c82c5058208441638f8a863f1434065826300f20a9c02c87190eca101c1b4831f1b2a377c17780b72182330a18fc263063e0a9447a90df05ea35e247ac31f054e032c38c8765080e0da4285807900b202dc3b9884b0f4623d47eb8d8c91eb01e402c80b70ee6212c3fa88f4863f1c6406587650a160314131807900b20c7c162821d1986408c1778d8d1a9200cc032875710b21fc447a50238196098c02c8dd7204610f401980650eae21643f88569090d330e06580c50e320a9c2018409063e0b041638059016e1dcc42587a31fd20a9c0658719080e0da406290611af10c7e6d08d7505de0c7a3b2c50b01960314131807900b21c6488f8765058a08748928d811b9635641778cc2a24b1444131817b00f20164878915f016e10f43b8885b0ffe12d434984aea23f142c065826300f2016480dd127097f12fc05b47658196098c03c8da11b4e35d4178831fa1ba4742131c2a704c60c0c18f84ed0eca406c35a90452087471c71d501b8eca13b418184f709fa388c8d991da9c471c5c7298e47227617a23b2c4ed0e2e13c427791dd0bd244ec719431f84c60c0c153831f0eca07148e4901b223e235a3b2c26306060a9c38c90370eca0c7c1318303169e05ec153912d0d6a388c892904311c1388e70a8e1f01ee46cc71180cca0871c5c38c904291c31c5c6e18da71b6e1cbc07b88e1019944b68b68daf1b56383471d909f8e2e1c641d6872f15f536ae72188c38a0e38da3b2c26306060a9c38c9037063e098c1818b4f02f601e415380590eca1ad483280b70ee2216c3ff8dab213e01e402c8263169e0c0c18f87650d6a419405b817b054e1c5c38c88c320870eb457d889f0e5e033407b8e5a8ecb0c7c1318b4f00f201643b28c2b20ca02dc8218e150a0a385a821c77110b61ffc18f8c2b04c62d3c0bd8079229e46b428285091c5e3f747234c2b8a1a141c7294765863e098c1818b4f02f601e415380590eca419405b877110b61ffc6158dab9b4e385470f91b31fba3842615c07900b202dc3b8885b0f5a1e1c0bd87170e32230c1d68af50306003c7af48c3863e098c1818b4f02f60a9c38b912d1b6e1cbc8d98c2b0d0e36ca3b2c7170e32142c2838e471c2a36ac6db431f84c60c0c03c82a7063e230c0e291c9203603cc46b80cd00fe02147068cbf0eca3842461d043063e098c8aa88c3237644947064e239c463842892cb4f02f60a9c38b87191c7617a4721913b1b5e0eb457a868d1c65230e03c805904c6455489280b72356230c7065155863e098c5a7817b00f20a9c02c871722d6455483280b70ee2216c3ff909f1b4e387c70b8fdd0bd244ec708509f8ee6212c3fa877110b61ffc3c38263169e05ec03c82a700b21c5c8d685ed0bd2159489d8487213e00448b151ad82f601e47318dbb235e3f74724516b863e098c5a7817b00f2016438b91ab20ca02dc3b8885b0ffe230c6d38e1f1fba3844042916a91870c7c1318303169e05ec0bb82a70e2e1c6446180f3019a227c470872f21d9230e3ba883f104a16fc1318b4f02f61c5c38c88c30e5e2bec2e883ad0bea348a8d5c31f22ab46ac131431f863e410e13182a70606410a7eec43d22b52ba638b871915f62bbc2e28ae899770714706431f863e38341318b4f063e2bde0bd87170e3236bc1d68af6863f098c18f81c51fb90c7e1318b4f063e41940bd807900b202dc65d877110b61ffc8d68e171c3e1424708843d22a946b61318b4f063e419403c8059016e1dc442d87870ede21643ab8cbb02f6453c1d691a583060014032514f969e36ec284909f8ee6212c3fa876f10b220145a791d71b6532ee18f82631976) (ReplayFast.packedGroup 6 0x13b48dd806909ee13f47238cf11ca524be04a84ed2376098c6e58765125e374a526ca4d14b524be04a806904c613dc27e8dd719e2377a3b2c09500d2098c0bd8765208a1f6c508892f09fe410a566c40b14b524be38f87170daa1b2438d8e1f1b86398c04188a51ea610c46a2840b02c2296c49783910705284604a904500d2396c72988db89fe471a3edd06b1bcd1d9604a86a11b5e13f48b791d91b751a862769172855b376c6d0830d22f902561318095014202541898069054e1c6420382ad21ce0df46c842ad855a1a8417682a7012a1c64189840706d201a403c80591fe21e9c4148777016e071c61586b48d430ab40348095062643a41538719080e0da4201840900b236dc04188a5200a0b146c882c704220bbc7c54095855a01a4131817b00f2016456e8095169e415405b877110b61e1c46d86a11c1a2b743b246a191b61a840348add00f201641568263012a2d3c82a80b70ee2216c3ff876f10b21d8c0bd87171422385470f8fdd1c2202147b685030fb632fa508c8db00d22b7403c8059055a098c04a8b4f20aa32ea46dc095169e36946d78095169e01a46db8da70d42370c56e807900b20ab41319055016e1dd441f88250ee2216c3ff817b054e1c7c38b871b06ee293452d84311ea646b40b5919f0ba91a860348add00f201641568263012a2d3c82a80b70ee2216c3c383110d42236c70a85070d72190c81f8e0c91b705ec3b2c079227d1a861888b4f1b6e141c35c8643207e36ba04ac06915ba0ab403c8059012a12cc05b876f0ee21dcc42c885b10961d5c3c387ad0f461d943508e0d02f601a4152912d09662b7403c87170e320eb457a8183001e0abc16590ab11b642dc6ce48db80d22b7403c817b075a060c00280fb054e01647f8806111870da48e946a18eca38343b28d890eca01a456e807900b2025425980b70ede21643db82ad02f61c5c46187fb1c8630bc38b87190d3e1a8457a48c38eca36ba3fdc083016e1dbc42c87b70e322a6c7fe83690422293416182c706391d960348add00f2016404a84b3016e1dcc42587a30ee2216c3c387650ff60eb46c091531c3d1fee0bd807903011d9604a84b300d22b74156807900b21c643b28d811b4e387c041864b1ffa084416182c71fcd1d960bd8069012a2b7403c8059096602dc3ba883f104a1dcc42587f50eca36746ba87fb238a3fb46ca47fb819641c23b2c17b04c601a404a87650d921b443348add00f2016425980b70ee6212c3d182a71186236c8be80bd0d921b44334817b11ea05ec034876500f2016405b877310961fd43b8885b0ffe1dbc42c8757055a1c5c3fd8a111cc6179c8c58e511cce10f42488cac91b71c5c38c8dc32146192c57983e7184d230e0bd8069012a1d9436486d10cd22b7403c8059096602dc3b8885b0ffe0ab438c80c50196141428188c3058a2b3416048c39b8646b432591508ecb1b2436886690e2e36447148e5a812b01a456e826300f2236c4618765224e357c04a8d809abf01e402c8cbb816e1dc442d878702f644fa56ec1c5037e2c3c46b48db8eca236c131912702f601e402c80b70ee2216c3c38add227e360256ec77310961e8c28380592209236e1319127055a01a40bd807900b21c7c38b86d50d921c6c38c8d911c2a085c0e283ad11b63ff416486491ace395c1468383085a2934560476595ba141c8ba91771b4e07143b24cad895e2bde265852e95bb0ab403487191b2236dc70a82fb01060c3416282c1038a2b3610882c711b50ab613182ad01420ab4034826321d2376a156c263055a374a25fc661184d0ab61318dcb038a01e402c84bf1bce0bfc05b877310961fd4034817b159a2d3c1564acd9bce376c6a48505238912fe1318dd304c6372c0e280691bb645d4156c4bf1b4101a603484ed09e213d47219107230213c427a8e4309da1ad41868daf0d5e05ec38b86d10d921c647068665075a19ec566406984c60ab405080688d430f8c191406980d21a847068b4f00d22bda350c2ad00d205ec35048db80f2016405b877310961e8c0bd8fe904b60da452648d98e2e27aa350c6d10d920c7c72142ad80d20a9c38c82ad0626101c35083731be11a861318dd323020a9c38c8313080e0da403c80590a1a362471d82ef038e402c05b90c11b5d0ab6034817b0e2e1c641568b4f2376142c46c42ad80d232ec03482ad0d4201e446d8d8122e60bbc04a8da691b701e402c8069055a0bc405b877110b61e1c350817b0d5e236c1d68183001e45846c448db80d21a84357864300f2016405b877310961e8c82e46a180f20164065850d11ae362470682fb016e1dcc42587a321ba362402c901520b90ab61318dd2812b085c8cb406982f61b4436482ad00d240e404a831f8cd223d2034c2ad063e05ec15380590e2e01a40e288d71c3e17b42f488f50aca17bc8944069855a01a45a7906502f60c7c03c80590e2e02dc3b7877110b2216c40287ff0d42387c6d38fdd11b6145c8b28e108d430ab40348b4f20ca01e402c80b70ee2216c3c3876f10b220143ab817b063e0a9c35083ad19591a8638b8dc3185e146c39785ef0bd236ea034c2ad063e05ec03c80590da21b24259866900d22b7405b40698d921b4433484b30ede1dcc42c884b0eae1fd43d186a111ea159415380591b3a0194034800702b2096c1b481549a931b2436886690e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc03480591a32341c68090af09fe036c8e88f5700160972259c069054e0164285917b239e009c21f8fd31a1a341c6808d03006a036c032875710b21e7c88240a7925e029c2598b4f20be296a3a8c40b03cd13266eb8da10d1a379a259c0a7012a12cc82f86c90da219a484e80691a323444680864b099242241f48c568993192c03e806922b2341a053c0a720be01a4688806922e6340c345811284c73fcc24340a7812a417c0534193a24e41546d040a780d214340c08507114a13b40658d071a22344c68782f1014d025603490f504c60a9c38e8717032602545a7830311c21d4452d8511010a131426491b723bd025649782630966064c03482a700b21c5c38c80950bda15944758085099200a401384371fa6346468090af09fe123c3fc88290f4e26cc0348059202a340a475c1930e2e0a9c04a85ed0aca098c259905f213a01a402c8d191a02344452d864b087a2cdc2478cff0ff2084c41487a704b9025636482630da219a4259819300d20a9c02c87170302025404284c9004e10dc7e98d191a2a42bc27f872f091223ac3fa884b0ee602dc06888a51eda329204ac2630326025482f8069054e344c84c8a5a812b098c03481810966417c06e909d00d234646808d110c960252470c71f0e3a1c5c38c88e094b701a48ae419394b6064c0658263169e417c3a8c06902260a9c6898d19236643920c9c06914b62be406580c502260a9c38b87190ea236ac6878193004a0b146d7868d1c6646cc71b4af9819603140348113054e1c5c38c85051c5e14246898e4703261a3401282c51b6d1d4652d80cb00d20a9c57c91b30ea12be6034818104c612cc82f84ed0196031403481130e3234646808d1121ca01f480782c5194a0844068913094b724bc131905f14b52b666e1864b1ae9296e03481131a32296c5a786891a05296e0348d1905fe037427681130e2e1b4436486691a02192c57c90e50a12345452d8ad895f301a402c900f2012329252dc0691a32340432586c90da219a417f80dd0a2213b402c81810a1e345439788eb016e1dbc3b98859109620143fa919894230bec6ba426384c601a487a48e18102064c08088e10199098e183831f114a098c35a48a580d2036406880dd1a7a33340cb8d1284c701a428681810a1613b413182f7063e0c1c49788a50ea124be0348927a0be343a452c069014e417c6884263863e098c5a788a491c303a407981ba914b01a482f8d028ecb121c2e3d0210ead0c7e283901c84c74074452830700d20314285850d0b8e098c18f818105f61d92452c0d101ba389a3b2c4ed060e01a40538751a0be344a131c069054e1c5c38c8d0f04c636ba2e3c069054e1c5c38c8d0104c635d218fc069054e1c5c38c8d111b66098e83181928303072482f8d14814f437404ac05900fa1d448334069854e01a406780db01ba025405391931bb601fc050817b86264382053c09500d203648a3409580d2037406d80d902f602540c080a7222e32a46ef40a783020a9c0bd806901b6034406e8095014e1c5c36886c904c60c0c8d9831f1c3e3844706868d04fa386c32f864518450c7e153817b00d2036c06880dd012a029c13183032366060406787170e320eb457a889f23be141418f909f22410c7e0bd809504c61c6438b86c10da21b2438d827104f209f431d8e670cbe1c3c5788af30cda2be2131c181054e05ec03480db01a2037404a80a704c632fc70f8f6d1c221a34156cd811c3e1c5c36886c90cd238343258c2284c70a9c03480cf0e321c5c0bd8181075a227c06e8095054a098c0668afb15ea1b5436886c90cd22bcc34f8d9d1c861924733832905260e0c52642638e321c5c57d8af50da21b24896866915e61a7c8c88d9c830301a406d8181012a037406c911702f6464c03f8da1114a35246e94181854e05ec03480db01a2037404a80a701b21b443648cd5218a06045a783031b7646cc470912d04fa36fc32f864522a1060603480d1012a33540bd80950da21b2418f40a78e2e1b4436487191bb6385472d8e27075a427c57a8afb1ca61a3434f8e4715e614247118668812b01a406e80db02f60a9c38f87170e361c6404a8507203a0ab46e583ad014e293421683a1124e053c07f815f19c5029e15380950a0e407403480dd01b60ab46e583ad02f6033c8c9807f019a0c446bc80a5014e060204ac06901ba034406d817b1bb6385471383ad012a09e46fc4095860e1c5c36886c90e3243745798665052637e2034c26300d20284034809509da4602034c09504c605ec38f87170e361c643b285c7208a1f6c5088069075a2bd457d86a31cc63d4c2188d4511b7102c5604069812a171c82280691c3e236c70b45c7812a171c18884ed0d69171e6138e0d184e296c497876504c605ec38f87170e361c641d685c71ea610c4560840b1a69171e2e387190e2e05ec3b283ad012a098c153871f0e3632b4526842d0742249c0a780ff02be33ca656c3ad02f632b46ca45c78eca0eb438c817b0e2e2bec04a85c715de435c131871f0e3632ec8848a4c997705ec656c0b3016a060603c805906d23fc43d388290f1a0602613ca5b125e1d9404a81770e3e1c7438b84f709fa309c8de8e16984f025427e84f700d2098c0bd83ad184e33c48bc4c27854a1c7c38b87191c923db41728ccf15bb0b2c4d54a5b8eca01a470a8e37012a) (q (ReplayFast.packedGroup 6 0x1eaa45ec3ed0e3202540418301058a22f420bc6c90da219a4034871718ea327c6458f4f1986325a1f6c719012a020c18082c500d2105c28683ed117a31a21f6c095082e143438c808306020b1403483ed117a321220bc3010d690fb603c8417063e025404183010e320b0416382c5201e2cdc152908307da46e445e879f80d21e7c64748bd804a1b5436486d305220e0c2b781568f3f01a463a8c9318e2318c17d803909a2035c156cf890119025636886c90e32025420b915d038a38446c08da71c3e1a343348e0d055a192c0bc8b02882f105c68583ed0301105e1f688d6832732141488dea812b40f43cf809522ba064c20b45139c2e34b438e87170e36182c70a85f5182d105e3ff80ef0e3a1b0438b86d50da21b243698669082e05a449388e1041e17bc7fa905b0ade0a1c7a98291052a18ec24c8383029e009c07d80ff0aba11fc2658513075a22f47084513a13a28440be878710b6201c28948e182d203bc36a86c9084a0e0c0a7801f0fe30ca406644178d921b4433487ff01de1c7c38e87170e361fc47088d811c1a387c66f864b0d1a16444748e17019a17a43078ff520b6105c0db47f18d921b4433483ad0fe236347198e510c9642223f8c3ad0d921b44334871d0e2e1c6c38c87f10bd2183c14a88e10d1a2c0c71f8d890c8a3662470c6c90da219a438b87191b3a390c733864915e62c0c56784a90a462b5a3f8c3ad0e321fc43468b0d0e5e44623f8c6c90da219a47218e630b220a544704193812a1e7c0c987ff124e05a405f892f0bba083c21282951bea1b2436886690fe222f66c08e1f1c7e41ba3f8c719075a46fc70241938f3e02543ff84ed032640f4497850521061fc46c68e33117a46d472847f1812a40f43cf87ff125e420c28284ed032623ac6c08e0d0fe2387c21e864b212923ae1d688eb1423466c71b48eb875a1b243688669210613b438c88eb0d1a229c581885b0ee202dc0708d210c9634d2475c4ed0daa1b246a280e1016e1dc442d878702fa03ec07e8cfb02ca23ac0a7492f8a1e144414a892f1c22392472883ad0e5e461a497c92f1c2e398c1d6868d223124be36486d10cd2164489688e1055a1a3470f48e18e2e1c641d6909f15e636743248e668fff01a436886c90e3231d46428c8f193e0eb4346866920a6322a04ad01d060e01a436886c9012a31a414a892e812b143404a80690d921b4c47087ff1422325a470c0690d921b4c5088c8e8fff143404a879f032640f436486d30ffe216c3f988e1142315bc493492f8cca1ac2493c1690daa1b240aa88eb85220e0a470c59121061434276831f00d21c7438b871b0e32321464583ad087a2bec470860515dd23862e284868fff164428684ed018a03cc18f871d0e361ffc452816911c23854706843d095e132c2688cbf0086027c1958605041d238628687ad0f0e164438b8719075a12cc34a8af4914b1eb40348c75190a085c1d6868b0569025618f8193114a344c67e80e1012a4072452d01d063e1e7c0c9850d012a1fc445e88a51a7e038461548bd9c8e038469c48a5875a1c6c38e860b0d921b4c2c8856f15d11fc670a80e11a591e7e0348c79052236923b2cdc30da21b246d7866915b2454220bc523064e027a0c9c19305ee0bd46c041939422369a04ad0830a1a13b418f903d00d202dc04a841703261d943c0cc69052234223b2c4ed210602dc3b9884b0f4614340348765190a36047068295202a192470d476586d201a45268f4f052237d4353c5911bf9064e2769083016e1dcc42587a3018a0c1c0c990d11a01064e2769083016e1dcc42587a30a1a1b54364819307063fc46c08d8d1b2a164452644b389660aba0c9c4ed210602dc3b9884b0f461dc442d87870a1a01a40c983ad09660a4412d8c748967003c10b81831b1a16446ca44178e361c7c217830705260a9e55886b0832701a41488c84812b1dd441f882509da36cc6818daf1b6e36ec69185910bea15a42e740698e320a9c04a84c5032601a404a80a1012a0c4c8c14069a0be01a2056c83f0f0101a60c98417014a02c404a8069054e016438c8d011a0e02b4041900506160b141638403080e084480840ad80d2344420b8095054e1c6452d8d030626101c1b480ad0f4e1ad435888290a0e190c3fc8d1320ce343a20bc095082e0a9c38c84c4882f417c20b8193012a01a46808d0705de12cc0504417812a0a9c38c8417098b0c3c81b4417882e417c06d80d9012a01a445e8cfc882f105c82f8719012a0a9c175840300d2340417791131a0d105e82f8193012a0f740348d071a22340420b84f909f613bc68a90ef1a25105e0348d1100fa025415380590e3202dc805877314b6340c42583130f4642c42034193812a01a41538719060a100c20b86a6812b01a404a90f4814f13dc7064095812a01a415380590e2e029c0428765169e064c3cf88a5014a02cc0e081810a1217b42f491cf098a159421b84cb20be343c67e85fd090e344c3f88f5b0a2d2296034892700d20a9c02c905f1a0e40f468c80db09fe02dc3b7877310b2212c3ab88050fea22948e78027086e10fc686803522e122960348d1909fe341c06d85030a12344c68a8b0711b11e7e28591ba8ecb1c5c0538069054e01643cf80a50166060428485ed239e159421b843f20be343468780350eca01923cfc069124e0254053905f21e2) (ReplayFast.packedGroup 6 0x1c5c36886c90326141c2568f5301ea12cc44c84ab0f16010c18d892f02e61e0218dc04311320eb438b8f5321e2071403c871f0e3216446ca805b10e6216c3b887a10fae227c05b88a511b60c6c6fe8ae91fe1236e1d680f50e322b142548abb02d2429403a48a58e2e3d4c87881c50e3e1b2438d86d3081210b41f5817306d2403244fc7171ea6448a439c07914b51e2e07a87171ea60254878807900d231d47a7805b042e24bc452816b10b61e843eb878b216229323c5c07f075a071403c80690d821b4420483eb06d2053c012801901f6060c3c5883f0f620abc16382c9013e31c4271828d072e18e412b44ab875a025487881c500f21c7c38b871905ca227c4e082cb01aa26ac43989ad0b2212ac6ca80b7042e444244fc0690e2e1c647a78add18c522661d680f50e2e3d4c034871f0e321b4c63e8ddf0b2224bc44f817305160b846a889ab059e32dc021809f034601d47a887d119c6373c2a98ade896703d438b8f530a0e43c40e280690da21b2463c8da11aea36ec02d84f90b2224bc0b984b300861e0603a8763892e2b52259c06918f201e465980d5016e1dbc3b8885910b61d8c3c380d500f205fc14580051f060222256c1930a0e025487881c500f21c7c38b871b0e3210c42568d751af234841d6840b01be22645628ac10956164405b8d950ede17a442c85ef0f2207b2256c71b0e3e025421881930a0e43c40e280790e2e1c6402d84b30bd217b42b2915711b60eb410b892714ea1e045588acf095a26a418d8d2b055e1ebc42587a304b62ba61f289af05160b824d4c71913522b12567c4f71a6912b602d81c500f202dc3b8877310b6212c3c387ad0fea12b469a4ab180b6141c38c840b01be2b14255918894eb01a438b871918da102c5628ac1135312a455d85231571249e04a819309661c7c28387170bd2455c075807f00d231f40218dc702da01d4145852305c2027a256c4ad090d236e38b85070bd217bc8788da11a46102c06f88da8f03010c03f86d50da21b4c4978a4d029605247a8844905161e0246dc1c500f207b43cb883f0eea46e405b47b38eea02da259c05b0e361c7c04a843121e2071403c8719055a455c3d983ad124e236c2c88d3f0816037c56284ab016e1dc442d87870f5a12cc1648d6b051637f246dc0430e361c7c21886c10e2e1b4438c892f1582102c0b68f5105160a5c31f8d311a3a236c6a1492780861b0438b86d10e32377c2c8892f02da3d4414582971b9e18fc6a88de311b718b457847b3810e1c6c38f84310a2243c40e280791b42348c6dd914b01be2b3427c80b706d21dcc42587a31a990ab603487170e3231e463e8c6d1e9e0eb446d4193812a1c7c38b82ad0f6635d41d68193124e14342f489a915ae0b841458d7c935335e46ba8d910e3e1c7438c82e509ce32c426882cb1351249e6ba83ad156236523d9c095055a43c40e280790e3e1c5c02d819311d614342f4892714ea0eb410b8ad7058e0b8456782af05161ecc41487771bf22b6627790b495af010c03f80ed0e3a1b44364809f0402139403a849515ab19943574acf8e3e0b841458dc694eb143438b85ed0aca43c40e280791b4236dc0718a74924f143438b85ed0aca17a42f7805b21e21c7c38e871905ca139c56783ad124e376c66682cb135a26ac25489a8924f016c0e2807909de2b5465b80e3016e1dcc4258927198d2b56277805b038a01e406b84d1016e1dbc42c88050a292b3e28687170bda159487881c500f236846598db701aa29d627780b70ee636bc4258927887a442a475c05b21e207144758927075a2ac472984ef14e92ac638e86c90e361b4c2c8856f0c0a2ba253ac0791bbe038c05b877110b6296e3c381a30eca33ca493c04300fe03b487881c500f21c7c6d08dbb1b6e038c27c8591016e24bc3b7828b10b20b84402914d013d23ae38f871d0e2e1c6417284e711d60eb44e089271bb6394c16585911355270638f82e50e2e1c6465b8ccf0b2226ac7c1828b125f1c7c36a86c90e360e0c2168a4c924f1c5c38c84d113522b5416585911bbd23ae38f82e50e2e1b5436487191b4232cc6dd8db70b2213444e08ad517563e0c1f3828b070629d20c9c095055a1c7438b871b032622f2474c8e91bb634f472980df222923a627780b701c6038469348bd8e3e1c7436486d3036a03fc0b2902e8f3f102c2c885f516650ab687881c500f201a463a8c9318f231f402d80e309de0eb410b80b70ee2216c3c387ad055e0b2c63182ad0346319c3b2c0fd02f90ab61d6871d0e2e1c6c3b281938a1a183c2f440958e32025406080c7017603240de81931a163444680807d00b60bec3cf915d1a322cdc80782c109f633fc65282c7007222f415680d31f9d22f60348c690996134c2688d0d1a26124c297479f819240723c0c22d00551d9638d871d0c1601a438b87191e9e325c6498c6d0bea2bba0c9c76500d2064a3b2c0950eca032480e8e510e3e1c740e681db1c921cbc8c383ad1b66403c0db47658d920254064901d0e3e1b5438d81cd03b6105c1488383085e1a9c52643ed8eca36ea04ac09500d21e0204ac3ed0d9201a464280950e32020c18082c5004a403c38f871d0daa23a21f6c1c500f21b241f6909d21061c6404a808306020b1401282c1058e403c59b871f0e3a1b5445e88e10f3e23a61488383029e05940dc48e181ee))) (q (ReplayFast.packedGroup 6 0x39446c686d10d92105a153c3ed03c6064c04a80690c720c54153831b192e12fc14b8dfc897f365436886c90cc2397c3239047095742241f18c56863713ec87881c50da21b242c8872f125e07340b584bf00f201a418d80e7041e068c2f78c670ba203f4415817f0fba1e3a18dc71711be0ab485e80bd016e083c3ba85ef107e20942e842a7812a064c0f1831507da18e438b87190d420a9c6ca8dbb11d60eb434684ab15ea073418d42a7812a064c0f183ed0c72164484f892f1aea073415346a180d231e47a7909f192d0c566ef8591062a24ba31cd0f1038a01e40348c9f1b3a398c076805b208a16444978a4d02e60a2c1b48d71039a084c107825b0bde1e9c414878d104e05fc2e780fb0aca05421f6c193012a01a438f86d10d921c6c21683ed191e36347288e490e5e0a5c20bc6611c9a191c62b43ed8e36025438f842d03c6064c03486d10d920fb420b8c751b2a12fe14b8661097d105e1f686d10d92105c14b838b0cc212fc72f864715fe422225fc59111e90fb60348c9f02e60e2c0e686c90da6403218acde71bbe1644397806918fa379c6bc87170da21b2414b906d097d0a9e04a819303c60a9c18a81e30c72064c04a87170e320fb43ff83ad0d1a23ac18d8af48c7302540f182a7032612ac1f6431580d21c7c38b8719193e370c8768e63051616441708d7105830b244d542a780d231f46bc8da1113223aa0f1c193012a43c415381e31b1a375c69c805b0816037c16081db1c91078e15381db03c50abe6ce805b1fd1078e38d871f012a10c40c98069062a31f46bc8d270fb6379c6ef805b03c50a9e04a819321e2071403c8717054e36346eb8d3900b6102c06f82af0582392431c85e91fbe1e5c41f87bd223918e627686a6858334e40e28079208a02dc3b788590f2217cc0f642af9bae34e4205871b0e3e10c438c8db3075a2b1a153c71b0e3e0254218819321e2071403c8717054e0abc18a91570d4234846a28d2b058217a438d871d00d231b4021860f1a8a348436086d10d9219a469a864b02da3d4414b828b0c7234c46a18d1d0c5a3112160c05b2292020c38c80cb0a0a0b0469e82c701c63f9a350d0f108161a846ce86d10d9219a482346a181be102c0e280790e2e016c35084fb016e1dbc42c87911fc21a9e02d80830e32032c16082c71fd11a8602d80df0816071403c8717095a17a47ef8797107e1dd405b84f71c8512b602d80830e32032c71782c1058e3f8a18ac71b0e3e025421881930e2e0c54350840b095a36747f78d950b2222cc0f146a18e2e351469f859113d512b638d871f086212b402d84fb0e361c7c21881e308161b4436486691c76192c3438b48895b037c02d90f1038a01e473190450b2202dc4978acd0ee60da442587a30516096c1098d70862b01a438b8c9f18da3d3c64b840b0e5e2cea157c71b0e3e10c487881c500f201a438e871718fa35e469387db1bce016c0f18ddf055e0c542f4860f095a374c325907f0993421c12e44ad81061c64108821305860b646a8425d80b6097218ac05b1a4e020c38c80cb0a0a0b146ed8dd3042203848d842af80b6071403c8717196e034c05b877310961fd415680cb20f90ab6041871f0e32409416041e3a1e2071403c87170b221cbc4978b3b02da25d40f281e30ba202dc4498824854f1c6c38f80950862064c87881c500f21b443648315054e0ab4157915700fe039406684ed0a0a420c33484ad075a284456c877110b61eb42648217114e3672264c719056a1a346a2840b158d12b66e18d230816411a157c0690e32327c63c8c6d0d1a0eb48e642ad812a1c6c38f8431117a0ab2153d0f10e3213246bc8da117ce1f6c6f388a3161a2b141f288a710b61e848618dd2832701a40c9830d095a0abc1538c8f09670a5c6fa44ad83260c3486742af8e3e02540c98083061a1c6416082c5043a0ba415780e721e2071403c86a1019a141c2869083054e12b425982970d4e24ba259c30d00d231d47a7903b21ba1fea256c06918fa12cc6ef42af83261c64186808305820b1c04a90f1038a01e41578d8d1bae34e402d840b01be1a847f442af812a064c18690cf0e3e020c186871905820b1410e82e904220b1c87881c500f201a435082af0a1a033407284ad18f90abe38d871f086243c40e280790e3a1c5c15784ad01ca0334283860b21061d146c88d210f3e36523a2c079038a43c4474877310961e8c86e825c8967164414b892e895b01a463a8c6d0e8a016c2058fe8855f01a438e87170e361c6463e8d271bbe03942c880cd0a0e182c6ed85f516662bbc1f18c1c8327450c04a90f1038a01e4034871f0e2e064c6478d8d1b66016c10b83ad095a0abc259850d0bd23d4c56b82e1051637d2259c069191e010c1d68d8d00b6375c87881c500f23924259885b0ee2172c72387630f0305cc6fa47638a0e03b43b180748b97038c27980b6896701e43c381a30eca33ba157cdb31bae1c7c38b871905ca332c16580d513560abc4d787ad10b61dc405b85cb1c923d4c72384f11c6512b66d983ad1b1a085c0348c8f1bae43c40e280790e3e1c7438b871b0e3210c469c840b01be2b1425680e5008612cc28685e90bde183c3b1807502b207bc3cb883f0f623d7a3b1c6d10d921d8a259c7170e322b04565871d0e3639242e18609158512b66d98dd70e3e1c644d34193812a) (q (ReplayFast.packedGroup 6 0xd9e372836686bf1b941af470f8dbe1c3a389c6df0e251c4636f8710878f1c641e343c38e320f0a1dfc719077d16a638b85a8816f020c05b47638dca3e02034c069193d1d160348c7c8da701a463c46a780d231c2350c06918c51a1e0348c848cd301a464d4639839a05ac0a74061961601822e5c1cd02c63fda28cc0790ec9144e2fb908a897f138c29744b38e7a1cb2256c2cd085506ce0e68169029d06c60d9872b036112ae1eb82e088671bec386442b85e2037c205831c882f41343d643eb8bfa3dca1f4c5e90bd6150c2d3433d85f6016c0e283eb067a3fc21f0c7230e5610b219ec7a310961f6218dc4330e4a10aa18ac7dd10050b0642c878484c701dc06a82d1007202220c9c02708fd060604081d711c1025682f8094816f1c644d940a780d2320204ac069012a029c634827f1a11029e04a8069014e02545a7871f016e06041d68193050609fc13a82e11bea098c6b186c90da2197c8648e0484c70eb438b87191b8e37f42c889ab059235520c9c181075a02dc04a8b4f00d2064c13182c104e63202160c06918fa1c7c38b871918e20b8416042a7839a0ddc0a7426380d2358c7a7419380d2323c18a8c9e830302545a7806918f209fc6d240b7812a09ec05b4179839a033208ac02908fd02de03482791901029e642827f1bd5025638b8095014e342c6888d0721e201f405b81151ea6344c27780e302f2342468c8d0100b601a463486d10d920a2c14b8cff0cc2345c109864718ae3ff41f4908882f31c5c7a98d1309de0744680805b1a1643c428685ed0aca343c21e86b5090e0c347f982171a05045605b80a71a02016c688807d012a342c87881811a2a045468c872f032634240348c690d821b440b9828b02f20fb467f8d170c7634343168c4e83273464688807d1a0e044c68988d901c6172c254876f10b220142f88518822b342c08a8d091a02341c2838d151b0a06040348c6921e205cc1458cff0326035465280430ec5064e109805b1ffa3f9c32182c903261ae208acd151b0a342c0c08d0100b643c4683806918d2344c07185cb0ede216440281151a1205cc1458cff04263ff418d8643018e1ac20c9c30d1a0505e6034829718d1045668581811a0e016c68a85cb0ede21643db80e3218d02de0538d0100b6344403e80951a1643c46838cfd0382037c0bc80b71a3213ec08a40b79a16340405b84f71a1d02de06f81c100b601f405b877310961fd428687170d6a1abc06386430bda0a9c6874179812a029c6858d0121e2341c67e80df1a2201f40e0805b1a2a361408ac0b70ede21643db911c814f025403c81151c2236046e580a703be098c70f90f903262c3c0718179067a37aa0bcce1f1b021b4436486691c1a23d4325817921110cf60348c850516356410982ef00b63ff432383e08327064c131c1df1b02372c0348c85067a074458782631ab20a2c6f542638e2e14342f6856509de0bbc02d82131c1a10f4131433d9b0201e446b8e1709f216446f58069190a1b04368817305160cf41f68e090c7e45d46ac8dcb00d2321438f87171b4e0b8416489e50c5a0f821f6c0491ea10cf66e58069190a0a2c6ac821305de016c70a80e31ffa190c19e830d0d610cf66e580e31ab2369c0f1c2c91fcd029e08a80951c22029c0f18deb00d20a5c64241e39c3e360436886c90cc2386c3438fc6832701a46428e170b22064c14b8dea8327387c36886c90cc223d2053cdeb1b9634b46c08193014e01a4642828b1ab2084c28680df037e0bbc02d80791ffa41d40f142af861a1ae20f1cda701be06fc177805b00f202dc3b9884b0f4614340f142a78aca41ea0c9cd2d037e01e470b84f9032645d42838dcb01be016c17780b70ee6212c3d18da703c70bbc02d9104832734b40df80791b96037c02d82ef1c2e13e405b8775107e20943b9884b0f46164434e871b0e3e10c438e87170e32385430585130bea2ccc5778c1d0b9e1bc4399886310ba1f5434583af1e6e0cf412d411580f202540348717038a43c40c981e3054e07447a98115191e36346eb8e511c8e016c27a80e3016e1dbc42c87b7100a0abc3c0831b81da105a157d0c71bad04560c980950e2e078c1538f5303a21b5436482af095a0c6c1c183ed0d0e04521f6c719158e2d4c1f38a60863702540c981e3054e074438b8f53055e12b418d84fb21e2071403c80690e320fb42558c75215a36440768173041e17bc28d880f0fba1de456c88a907c623e2255c079038a0254878819303c61c5c1538f53055e074425684fb06360fb436886c909660a5c3308e3f095512ce02d84fb0e2e3d4c81d80b70ee6212c3fa806900b613ec8408c8a87db1b4436483ed052e1984823431b8636371a256d0f1038a01e46f38d9d1cb6016c27780e3016e1dbc42c88051c0a038c0348c9f01da05cc20bd04f041d0abe38d87171ea643c40e280790e3e1b443648409085a0abc27d831b07da0a5c3308417215a364419187bf10521ddc8418ad8882f0a5c1c584171c7e315a20bc719082e0f9c8d39088882f2aac34f8aae87db01a463a903b00b62d0a18dc0690d821b443648c7d1af20a2c14b8d510cc218ec6f186470c56311218ac0690e3231e41d691be855f102438b8f5303a201a464f8de71b3a396c14584ef01c635c415782c91b86081c25685e8854f064c03482a7191e3944724872f0966) (ReplayFast.packedGroup 6 0xc14202477d8efa046a6cec10d1fa136663a187589b2b01540154d9186820ffa20bc2ed063a105c5204d8d85da085416482b09b1313fc32284889b0b074c08381569b030cfc1ec83609af307541dd830b07f935d61dd87749ae303a404f4d6b9f4a1f8a6b3c3ef068e0efa6b1c5bd013a06ea6afc305080d356621a8a9b0c1d35562db86089aa30cac21a4d4d825a0d826a4c24306bd35162d9855a9a87150c2d14d3f88ca3e7269ec55b1a731b5c7ce4d358a7a1f42698c30b080934b629e855a9a5703ac2984481813a0ba223bc477003a1202693c0eb013d348e02784e11a4310fc23c4d1d8db218fa68cc5ad0a7a157268bc3411f0d345629e85609a2709441b24d118b5e02740c781b89a1f0c4435c4d0d88d2342e29d855e9a1311a42b14d0787a2092c1b34d03866e0f941b64d018dae18ec7ce8055088211e267fc53b0ab933f6237863e99f7081c2174cf387ba0f02678c18f0b4533be2348f9c99c718740154cdf8b76156a251c073094533563c28806999f187430d802a999b1b843964ccb879a1cb2663c8bb081d330e10281f7019932fe09d8364997704bc2ae4cb787ba103a659c339076532c610e82be995b04ec2ae45978a6e165a502c30b07762812654c05b0ff2424c7ff909700160972652c07d09f61f9264fc07f01ce033264dc5bd1f460f548ea4c97a26a472c21f8f6a992742cc3f94c8f887a322e2448c858b8e01923d5c1d101ea1eaa640c03518fb036c0324c798b6e06ea63ac035091231c62e3806298db041c0d94c69817e02f435a460d8c8a1aaa303c60d0e46181a526c089149a07a2633c167029d318e20581c100c131761c881569857150c2d585d70b41309e0ba814e9847035c01d84d701192186164821510c1305e3ab806497cf01e402d82fb038a40025d5c1cd083a083a5a9c1a90e592d2601980649687188c36e4b3b8dc6108a59bc5bb0e592c3e8428486961b01ec17b8c5c96170f641af442993ce0972211c42908461cb2583c13f0b7606da581c53b0ab52bfe109913313ce096a57dc6cb0e1d2be619f835e95e713cc3f24aef8bfa083a574c02f09ae2b7e0318add94be022a56cc7a30a352b5e0ed814e8d7b1af43aa836c95ab0c1c1994ac1880610141e78ac0959f03440178062959b0be484b4acb8b721cb2563c0e905ba0cca562c3ad038a05f2560c3471f0d2aee1ed82e695630fcc0664a9b860a07744704a9783ba26ca53ac53b0fa129862fb851494b710e42434a5181fe055a0bdc1d902f5293685987929423210423e49eb84ba004c24449e58a1a2262130c36904c127061bf837b0db926ce1898f76935b1dfc3b3484b81be00dc42549ab86720eba4d4c4d70115269e2dc855c90970b2c425492f86aa1f143f0840c924f17dc0f448f9817a02ec20142df85be1cb247ac02908f523ae2fb91370eba1e1c0f441199f66046246bc0e111ad23a63f2918c91bf009412b48db824a08ec01548d98aa6046a46bc5f7117b1f9480c483b83ba20ea414c0db059620a2459c58d02fd22a61d5817c914f3df412b48a58eb60192451c6370541227e37286df0751226618986b6912707647fb4873806e0222430c2ed20ee0ac242ec3130805216e2328f491f3921661d5840907f9214e07584e3013d212e044876b056121262b48486908b465403248438fb2103a420c44308821b7241fc1c70fc920ee1898404906f1f2c3e1482781aa00e41688826906b03d42964833905a0542418c0d505de00e410982d104b61e848598088905b1c0c1c1482ba10e1222414c02f0111144e02c8512904f01dc828482580b63ff240fc05b1535206e03e918e903301747ab481780f62942409c0dd0a29203e279911a90070bc488e47ff80fa456a2eac5010ba91ff603b8a968ff71c647cb47f589e243623f7c0772351019602c806480cf0164033406380b2018a0bec07902f9096e02d825a811b01dc04642b180f60ac20bfc07902fd060e03c818289170174245448980ba1222044c077011112c603e84b0890f0174243448f80ba123a246c05d0919097e02d825e84c3016c13044af80fa12ba045c0770115023e03b808e856b01ec15a44b580fa12d2159c07b056510ce36f8432854f05ac15347cf90a61f3a00ac84b00291fae42588328fcf212c40b477f90961dfa3f2c85922891cfe42c873e8fbb216441d47db90b21ff23ecc7e70fc91f5e416881e8fab20b440947bf908620c23a3c8610e8d1ec63ee88368f5b1f7441547a78fba206a3d1c7dd101d1e7e3ee87ee8f3b20a4420479b905220d23cbc8290f391e3e41f88248f1720fc40c4787907e1e5a3a1c85b0e851e1642d87ea8f03216c3cd46bd90921af23a3c8450d7900563a380148e871d0c00a473f8e7e0052030c0d900b20182241c05b090514660df85188ef343cc80147778df63f3229ac0830a691dd60418f9e8e2b1b7c38a47738dbe3dba3b8c6df1ee11dbe07a8f6689830214260409f80fe027a31dc6e10c750d8e372836286cb1b941b244c3810a130a263c085098d0b1604182c4857b020c15e42bf81060afa3b2c0831e890b0e04182c287831c641e0470d8dbe1c322aec6e30ab9168e38b85a28b4b1c5c2d245a78e2e169a2d0c7170b41190637086408c7b1b8431e463f8dc218fa2b1c6e30ac5157e371855e8ab71b8c2ad45618dc615821b0c6e506c1)))) (q (q (ReplayFast.packedGroup 6 0x407e08390caa03b007421f8e67067e3d22633c0ff06e2319a358c21b04dd1abe35780cb0d61406e34d851698970bc40718c4a99ab135c01d80d709e210e466a8a5b0fe6424c3c28809089e15fc28a4cd589ae00ec06b85750af2113c66a851497a715d42bc857b17a54066024849500e93f5e309866d1fae1c227a7c64b1e9d40562de81baa02316e42b0500d8b1a1792805c4dd0bce346423c500980f6085c3a1500381a6022a800c5bb19fd046e01b811a935b00dc06989ac9ffb1b5c2b04ff58dfe19927f9c2d101193fc630c8f9c9fdf084c12d4fed913614ca7f1c21710493f8617a908c90bf217c4284fdfa1523ec2155c2ab0da53f760c7834707813f5e3a3884c9ee71b947b946678f8a0d6a331c6670d96198a7e9c6e70e613f3e1f18fc89f9b10f425749ad811626b408d4c8b8026001c6454f83879e3e0a7e3c7850eb13ee63ab9021090d324e649808a9f531bf41c788d09f4b1a0c250492f866e24ba63ac43918e93e8e89e83209f3f1a0c3894f9787aa083a7c5c40d1f0b1f644344d6387b6358a7c1c5b1031e06d27c0c7c506ad3dce1ec8f469ee316c43964f6f8eba1fdc7b6c4870012018a7b3c2ef1049206640c825c9ebf1b5c36d822c9eb70b1415f8f57868e3d4e1e683c09ea3084c7a7c2fd04b93d2666f813e9e8b122405a825c914b145445288089b67010c07280748d7302fc05e86b88f1b13842cdc43f098105f62cd8fd0800b0eb4165878d02fa00140078db28f1b1e34803910f0ed2205c00380889e670f3c7a34efb8b22060a6d9c2ed1b65399e2a28e63888e1b7272fc16302a1396e11182be9caf1a4c53e4e539e821812728cbb90d3627e25dbc693176d393634989c4973b1a4c5ce4e4987b606dc63c81011fa1391e349894c9c871a4c5d14d678792359a71fc151003e033271dc71907921cb271bc53b1c671c0c36e4e2f8e763e12714c6fd07261c42305c5b70c150e261c48d809a43073c6d248b98c3222e2647c63b1f3a01546904b078e0615ba094c34502520d922c9c5c30b2523ce1ed809d05c9239622d846d0055064e00c819291bb0f9420748d39dc23bb43468ef491a31ce438748c980fe020c12882e69183090c1b344298852019245fc6cd0e2122e633a8f9c91630f441af47d5818a02e4042807f0fa922b639c86830e1d22ae291860e914312a479948958b7a139a43cc69b112921d643a869310f1227612382e2912f0f5403f8081112d226e2d98cfe912f16dc10381b6912b1a5446446f78dee0db2448c07f003e005c0408b070361223e03f808305cd194632886dc91070f5c441488d805e222627b8c8e90fb23c434a887c910b239434888f09107090c17348819f52219243fc36d0eaa215a3eac53309cd1f262e1859489ab00bc0318a5f0fdd1136440801f0182053c0ab807f01021f54226887f09aa1c8c39287c890ff113400f80c1029e055c7db8881018601fc04083dd07fa0f540ff888b03620444096889510fe22142be888890ff1bb419d835710e320dc1b644d589aa0f540ff842e8f9306dc2e581b889ab3edc03f808109aa0f64096888b0362077c44787c91119135604280951f6e01fc041887107b60b94173888b062e08bc43f888d1d663c1c6f4872d081a16f43f087c509aa43fc441488f911e15f4448488d916215f445c488b80fe02042db8201036d21c644a88bf0dda0cec03f808301020f7c3e48ef91d660db40ef87cd0f9e06c43e287e3022210341ab82cb10e121fe43f857d11620f7c447487f91720f7c44847c98dda0cec1ef8fb8889b007c060814f0faa22040ab80c3089a1c941ed83d507fa1f223eac07f010205ac0b381b08f93020c7138897118221fc1ef8ef9055223ca226c01f0182053c0ab88810186021403f8081089a07fc2e5863907fa06e439185bd1c4e234444b88c107be3acc26a8f06889b007c060814f02ae3edc0ac807f010206c40db8111025a059c0b287230b7a16c471388d111ba234c4458537010a01fc04184010f921f542aa844d11e612a475c8e811df60aa43fe4881803e03040a7815700fe020471481670b9622044558e270e461c940db4881803e03040a78e290b96055c7db889d00fe020444081b70b6e15f44504881803e03040a78e29025a220444686ed066e04441ea835711361f0c3e588ad06d938a600f80c1029e055c7db889d00fe02040d886390402228471787251c5138be03f808103721c8c714c57d1156389e37d87109aa30f4c6a848ad87ca22b2711c04f013d387e390871b1c3708a411586dc9c2f0f6c6934e158bd602ec2984e1189ee10f424791e10969383602d82130e7d382627d843d0c96123a702c64b091937f603e84f90fc937e617d81c9212d37d607482d7013d37c637787329bd703cc0e780cc9bcf03cc6f1c1d10199377e18082d5043a0af26edc04700e9375e34c8c4e9ba719b45c5485f90be21326c8cdd3075236440e783ff1bae032c2024dd787b2073c6d28f87031618e2678c54319e132b629d8cac9ba7073c10785b70dbe1cdc1ff8719079e1cb26e7cc71090d372e07a80e71d41371e2788c850919370e1648a409b7f00bc268808a9b7716442574db3859636ca6dbc051027d36ce044876b148136be39b872c9b57073c6d044b18d1a12c26d3d0b30115236601f88d89b4b020c18580cc8efb154c3be80629b43) (q (ReplayFast.packedGroup 6 0x17247e949c38d2a1a4c4e150658cd634f27f8c0c703ba3e9a2c9c5931fe2275a7ccc6e11e65393688c83e51f15164e2c98ff11f3239327f8c6950b253e662dd83cf08de452c2ad856309d606748ca4e678d2a27ba511c6790e1d1dce33c87728b27463c2c9843f144611945c94a23898e16c451190648b273e642c987358b6241940498a228b273e648cb8e51187a0f3c37087190b7a1cb45f185930e7231622c9cc5b0e7a3fc41e784a518522d3462985c30b261bbc3eb88670e6a41e41ee8aaf068e1bf41e083bf030e062c29a90c920b6032c1ca81511cce472a8cbcf99187a15f45f151958dae1b6c3fd863e9f33463c7cc846f1ca13e667cc91938b5a34b27ccd18f1f3211bc8c8c43f098d3e6672885b90ab616e404286d70a7e18fc8e5850309d6013479c83cf231a3e628c7cc470d3227e28c6c19d0ac52ebe0978562937b1a6c4de49ed975e1a6c4f6518b8aee2dc28bfc71922fd462613d8662a30f1c0431086dca30b17242e18c00a3073e1c1e0830b057d45fe1a38e36a2fb04447d8517b8c3a08f431d5179868e0fe41df51778d2629e28bac05500a21582679cfc902ee33ca864d0c9057d1d4e3a98708a2e31a544ec492f87ca24ba8b0c31722c13f2e2de8fca8f3b1e743fc516f83fe06ea864c61d21913cce38c8f32a2db219c398c69f0dde1cc2837c26d20dd2e9e3498ba6953b15f454e516b8d7e1b0c32f479b8f361fe2671c6fd071e0e0a65bc1df196d275619b86f50e8d26c634a89b093a3190431d847319c506460c889d10d322f5a4e8c6950323274434889d481270f3c2d781910972063c83285a30dae1b6c3fd83c10c7e138423981b7012634828b2c6d90ff5458e30c91158e0230ca049c093036e44540dc516183be10428afc3930e1d45563749154a0e30cdc1aa50658b620f3c8324e63888a398a4e3c6930d2a271a5fcc5730afa2fe24cac6950d262652511ca2320e20f3c0c78cf1036e397c0dc515d87920d1c1f783c0a0df1c0482d4bbb93f61a6c5dd4a23804a009c8374997932e1a6c5115159866e45628adc31705c130ce1368664975b2eb46198697175d2eb634986911759456611783548323152c0c885a2a2af140c26151558cda1c228a9c6ff0cbd45463488bf8a29f19ac42f4843908621a28a6c24705c1238e34888e2a29716e426e85030ab614fc29e91ca99971c6466551498a0614ca863c3d3218d451e0428f390ab6157421f9145824e00aa89fc18b037144ee8e5850309d544c60648404a25b2e4c895c6911715430e8618c58a223031c0649110a2530754201512782ee32ca892c027003a04fa891c691184144861ee836a86b30cdc1ac511f88ca41ea292c525019944761ed809d1315446e0ef840e9b5f1b7c6d751198de60f94399511783e6033288ac1fd027d3eb60888177037126ae1f188511f5a26aa889c4011f8a2142115c22b043a18ea888c2c50052472a3e9c7d310c9443e2be8b80a21715f45c151098dae1b2c2b751079f6a1cca45cc4651171441607a8532a207213c3844ff18ce63fc24c5c32b131543e637c865ea1eb1a7c5c850f18d3e30ea877c69f17bd42762bf909c9ccf009c36f87190df6399c1a3814ea1db1a7c51e50e58aee2d7a86fc667109d164e29b8592a1bb00ac1a790d98a8e1b7286bc691167928d63488a349253045c494432f865e0ba2868c0c7041d433e1f18aea96030f8c58050c9843a18fa863c32b05d1431633b863aa1871a4462650c188ce13aa85ec473216f094c31f47d38fa6214285ac47309d542c6123863e9f670f8c7d950af848e1902856c2470c75262e12382e893032604348898aa15719ec33150a58d021902851c22306120b1284fc57d0ae22dd284ec571127142662bb8952a11f1a445a2508d8d222f62845ca3d0d3e2912844c57d143d420e51d8691147d229606e88a49c9316dc724400585e20012526c0d31499309e0ed8c2691b7092446d4b0d838a2c32475c0dd11d5144e06e85129edf03747b7508181c60c8a6fcc05b1bf141fe06c91e29c2b141470a4dc781ba371a306c4ff0c19212e176884a936701fc4d94bab81e62eaa08dc0fd02353fce01c8ff2a013016c8044efb838e3bea71bc6e31c6d35561008d549c0b13fc702507d8cda2e424d4c0d7135137ae1828dea9a230f3c6884ae981ae2ba240bc2f7102d203e070880e9007037c40147ff89f61ffa2eac1c90ba941ae2d8906aa047075c8114d4d87b23532801c037200541ee2de91a09cbf073472f44c583b2131283cc3e51f7933c62d88cf09a0f0e5c68347ef81a21fba0bec1d702f923261eb88c8a0ef1cdc7134389825a0e223b2c3090ec941c68319071013d41d60268256a0e3006c00e906f857e032c261506d8c962062835c18f0b4941960c785a30db63e1a831c0bd017e0afc01484c2a0c3143482ec30d0199182e103860aa0b70d1c1c15055960e172a6e7d1c1000600346e750539916097a6c8c4191b2141460ad803118c5413e1a083cb0781413621c848aa08f05545288174a08b0b2421550438a160aba40ccc8b10312ee681e8c470d2e2ee281ec6930d222ed26e9c5b30ab92e367c382d50ff52e265c68dd317111ff601787fc82fb043c0be49b381ca26ca81dc21305f6096a81cc53d0b4540de310802aa05f03c483c4535844614d2812c3751409408e284859d0bd1) (ReplayFast.packedGroup 6 0x147c06651838b7615728b6c5771785459637f86dd206f187c81b50f18c42460a679c84f109a204479e8cf30b29422611d8249005541ae380826d1893187c33249f593ea1a54624504f80e6127a4fcc6990d2227e24fdc6990d2227ea7f8c5810ae6258a733c7b30f1e173a60eca9307ca30726b5c0992029359e8788c4086af0cdc08b835691bf014446f4d2d8b762c0a049c093191d34061d38712991f463c34a869113e52f9683c8fb520e125862e185c512c127b67dd89b79ad60d5a489c16702d606d23fdc463175d1cd628485e48a4b1474292470b8d0610ca259c1b5036e106e025813e8127024c733434d96be15e449b40938126106c1a6891288371cd40c783cf06821fec3b184b31f3226dc385904f08361cf2259c4b30e691f265b78575127912ce1e78d2d0682063c3fd8763209e16c4370871917ca1f242594995817e17aa049c735031e323c04991c9191e26523e4c3cf06821f2433e89ec991f394439a818f079e0d043fd87630afa3e644db870b17752f962d8841b1c7526561a6899497ab042c0a94b59819214c239ac7351ca2119415d8b5901261a044db4b59879e19f48b290891f3928b62849134937b092c31e47358e6a024c1a08fd51379286e2a286dc937b1cd46b38e50936f0f3c1a089ed03160954516906b1f3a18ec22f824093271d2c3f947358cfe1cd23e4c341079e340239ac677057616f43ea87c908be1cd41a689930d2a286a39ad1c5079e0d047c3818b0482274233bc677136e1a545ac46778d2626f212ac13704aa0d921a6c351012619dc1a643a5874a1dc233bc73923190e5602781b8869b34b41e791cd072a16c40c787351fe22f5433b8d310db6169c042834c8cef063c1e78be4872b473433b83951ca120761c98712872b0e548e691991a5a2f540bb916c8f930aec8e84395a39a46641ca80928cef394430c85bd057622e47ce87d50ced0e561ca8e511a5a2f540bb8593234246742e187c9103a323a1cace51079e0d1c51682bb072a11948e8d06b1f390e5637e8d2d0b2615fc3898395128534c67c38d31078145b62c991a1233a1a543e485c313ee1f5c8b64c8f955e41e45a64be5868e27b21a6cbe5069a323a8e6c67f0125472633f8bd58b7a0f3c8b2846508e61f545ea51b9822e0d6a864c509098534067c383c10616432239ac18f0b621cd42d24c8f991e34042d3464f90aa1efc32751a98c32454a1a6c9ed22ca0d341a788e4a307099c3325171843a46aa887c7010cc9265e1d08174932b26544cb50e5836a06e4073809ea193432415f90b5803600a423c49ed97ca1fec31d4093812639423e4c5370f91270e4e189ec9eab0934320467788be19da382c45f0c7d19de33b87050c75399e69685928a9b15344a3459397c61a544eb4093879e024c5f2859308ca46a22c9cd2d0b252f561e78be51f3a18ec22f91b50ff5285e2de80992169024e040818f05764224049863b1f3a117c38242bb8b7a007404c84732275024e6b38d2d2112024c15d84650b272eec5b3857d1cce443a2a6c57f17090fce5ea858312bd0aee04085bd0c7e1a041468289047a0c6c8dc81970a9a0fca049d0890cd6359c696809308be119431b867705760fbc1dc83bb07ba45c450b8081155a1c248dc884d045a299c3e58259066e1bb41b540939ace0fc40499089030e063c040863f0d0208f48dc854521ca3d54224859322e3442c5dd50e58b7a3f2c27284b701994226040906b8c3a186c8dc4be58db218748c14a17a2e22f9215dca192112285a049c3cf0576063c69680931fe216f42f590e520d53fc60608ff0a0d7141425c84e48127024c83551c78a1217aa15dcd2d057643962328fa6a13f02048e04fa79f4e427c8728b68a38b08ac8dc519fa36a0efa7d3cb611f4e2e128cbcd8503693e9e2b98b6e9acf1cf47cc4a2d810200848c14705847a46e22a6c0f51f950fce7d38a2d09d50aee7cc85bd1a5a0fcc45c873d232e44ec03f80990576359c382854ca32f186c8d4454d8b7a44ec2a6807f013246948dc43f39a5a0fcc8cb909f237a2da27d3c5bd079e13a427281970a66032c7d34aad8dce1bb43748aaca32f0fcc8db8b849e87187411e863e8577432415d91b88a9b0f3c36b86db0a9a18fc0c587fa87e73e6439e81ff1e86186c7ce863f051a0a24147831b02ea0fbc1f98a509e873e6439e81ff1a5a16f41e78f430b7a44ec8cb809900fe46e430e91a51f3a19dc3824f439e861532696d19f1a5946367cc8e509a5b16ec696918c946f199432f826b0d6928b625b85329227399c51b49119222244c2bd8a2c9223160c2bb8910a38716ec2b15197871a465a8e0c3c10786020c8da51bf8102020c1e151bd8b0615dc49c51bb817203041078890a3730f3c8da802b0316460a8dbc93d0af62dba8dac34d069e00aa8d9c08100fe06e28d8c61d045946be10781b6a31b16ec8c6855aa35b06d40dc80e7041d4636728853f0db61b5c1e785bb19fa1fec8c6913ba27613a28d5c301057d46a63408f9ca34f10fc26151a58dc21c641a6861d0db9468662d86951401467e2378e519ca21a4c34a89c4a33b30a434a89e89777316434a89fe938f271c5dd49a38d2a268a5d7c5bb175d45be097916ea3371c0413686190cee19828ccce6718793e2e7c58732a2cb3e748b28640a32f45746b383ef032e4324180831aa32b))) (q (ReplayFast.packedGroup 6 0x183a493c0e1124d4aee30c86730c75486690c91aca00b041c80252b9808a04fa95bc6471ea21ea43d8866ea56b32a42448825801a004c41246ab8d2a1aaa959c9cf0b4e168c31e92b1887e43223cec79d0d55431630c90c4a55f36cc14c52ad82ce4aae07f81529f03045c7c052a981b63e8c03252a7840e0ea2952c4ef0a2d4a8e02a8256a5431cdc219529f8df61c4a57dc39f04964a7c1af872515f618ea94fc6d90c754a76904802b02420d824f8c13b1b01273e36b85a30b4e111c86449058a12130247fc9cf120a15f447f49e393b227c42bf890c939f160c2c089ce920324044f148238b9e05fc8158822a5373ce42ad41f983f24a661fb831aa5270f44949529787a2092c9495295871a07fc18d4fc3870a3f0a949c38515f14a467bd856ea51f01549144d2b89be34aa946c7370e194a2e379883691031bcc4408fbca5131eac2b75287856e024a824c1cb010203d48244b5383562d4a942c0e30a2d45a602c9168a507038c19085170f461f02927c03101fa03640bf924f00c54a0627e8a5aa4ff020c18480cca4fb13dc21e848695bf134c56f527b8be6070c83f477d80621df220ac421082a1cb293cc4390aa6113a81cc5ad207149de1ea86e3166d49d62318e22a4e70b1c04446f18de222048804fb59f6a1002938cf85242d49be1e783c0a4db13fc109882aa4d70ce41d852698b72156a706ce790c9639fa60bc0331c1a305a933cffd0c7d3d6e1868e1b1eb5262e1e9898a9edf13c47b7508185e642028f7c09d23dd47f61ec91fc997716ec65d506b8cf641aa12ac3d904a9182e39d860a936707744d94ff381aa3fca6aac7371aa921ce06988728da716ac36951eb8b6247aa915c3cb2455397e07f8e5e9ff71c647fd501d888a4072415c64b10563d3a932c03500c5498e0238fbea4c30f6c6d7525f808a01d26a4c3d71a9149767ce917b11c9496e07a90e0998f331c3845259860e379a4dbc9b7242d0cbe62c869317790246048832ea35f020403f91aea4af01fc04284e8a1b3481c86c509f879e020404180c101862b0484f5255828600aa929c0e5013d001606a8004a4a3190431d861b08f12316462858310d908b6132822ca49f40ac3ac524d8cba1b72925c3d5040e31e22aac5370aa949262df8608922f0f8c48b52478a7a15047e852458b7646cc09791baa487187411f863a845708ac16252418e820252868c0bd21a148fe0e58fd0a47b06ec0db81011b6d4816029813e9837063408f81b896ab46149028c1a956f2adc5aa51c18056062c8e0523b8a8a112250dc703143533ce2e18cf2a47304bc1008609036205f42ae4d31839e34c2883c3d9037606dc09292349a870f8c88390fe9737160c5cd41998bae1b4c0cc8608962b2c4c2b98b148da7175c6a146a18e8a1b4c3504d19825e346291bc4610a7e158291ac081005548ce0e788f9041d48c604080831f0d48be39281baa35f02e406091aea45302149144e3383ba0f02353c7170d4d26761f283e313391a9e9038e3285571d1404a82ab0d4d48b628285eaa3d706348f54e338a8638ca506c72d141a06da2d2c3e90b49434e18082bca00b074c0a846d3a00a434c16586d2935300ec4d4522b86820d82606c1d3020e053a5fbc1d51fa112a65fb84a9181943560db81bb01023fec08090d500a60254914c43f0055489e263861b087e18fa7fcc30b05890aae7fc82aaa44b1a341584ffb8052009438b8fd11ff60324911d1cf0129488622284c0a43f0e0c90ec1d902a11f1e3e38354a31b02ec8c6458f9342211c2c783b0a38f471c2d3521ba19215ba0c2c185243307340da4b118de6340a55bcb1107be2ada90bc3e3081d48561c4833f106547b619f8e3294e316c42a5818d14e243242d34a718b6247b42d184c3031a3dfa41bd071106e340a534c1890b45299e5338a690afa29c2531c701240e1b72529ca5314c5484e1818660948f0f8c52351bd8062018a8dbd1bd236d484659383e315c9483e08586dca1b31c0c86c520d8c761b6430d861d06ca482e092802aa4130d0c1a2802aa40f0d249034853809e214a903c34b00552b2656489370b062d82564c5810afa24f2475c16111d5298e56483e714c548162e28bf68a9b15345b4520382520d941a1802aa40316ec79c802b024e15728ffc09d112947f60968366a3f72c1c38191f98db60e0a525c3e307ca292a84ec2010c0d24b61ef892c92c325844b785c912c50d3684e834c92eb25d44b6c5c112d9373e02e8dce94af2af41f38a5694a70f941f18a52a3ef1f3c4324daf8b6e36ba8fac0bf0192083a8f9c1d10bd5445e0fe9116a3e3073c20151ef8b7a13a28f6c5b10b4147ae2a585a295630f6c04e824705cd1f4e3e98fd287e30fc455851e98af6256a8f3c4a51ee947965b489470aea2dd28f1cbe9131e15d460748fd9372160447e494396ca16044a151c9803e4722480d1e30ae6160448051e3939615ec47f44e59a6a13928eec6ff0cc1278e4ec89e30aea24328edcad70add476637386eb18212ad637386ed156928f63368a3c89cb16dc23185230fa2158c29f84eb09ca068c7bd86069c531cdc71451d7817a02ec20251d5899a22925d2c2a11bb60a6a254c4a91749474e844835ea3a30f9420651cd81b201928e4c017027e46ca678c5d719e147164ff82331485463e7c28732a31b02fc2f645278a4e) (q (ReplayFast.packedGroup 6 0x13242464011822201cc4b0817523ba4c5c1468011006200f4637401180e605644b0811102ea0e4491891dd262e0a0414682930022126c37086e3009e39cc23f93210f4e17dc71a8c91262a20ae2e380668f4f01cc0ac8961022205d41c8923123ba4c5c140828d0526004424d8e730e4e1c8430786e11759004607584910f4e00fc00847a7990e34bc6c18dcd1c42036417792ef20a238b40bd8e068023154c3d38c891a66019c06c87590efa1e14008844f0d2e114a3d3c55301d610e43d384cb09be113c71287e900ce408493e8c8c8f4f4c940338c6b18e631bc63d82131056037c64e817b0a0e320c29881c1081617bc0f385870f4e1e62992c7570eba40843c58a5b0b0e13b4991c5ef0a613f1e81087e89c4b1d5c3ac90210f0a3f1c710927d1c493f1e2a99279089e10ec7184f5da4f23f1c0334e73a642132c2708e4518f632446468c891ce617dc2788f5d24f9391601880670eae4084722927d1c6a17dc27788a49c8b38c472285f709e22292990c04f0dc21b8c6998c6b0062019c3ab902124fa4c5469b931989c211fa98bc15906de01cc64c803100ce1d743c387572042044498c9317262238f424f84a124fa138c9328e4aa62f044498b531f8e523f4a98cce5d24f635028eec72912c23f4e0888727037525860398159022208044b0816b1bde31fc01880670eae408493e8df31fa6142469591dd0935324e06b927d09a2324a7e9c7290e4e3f4a98ad27d086e10fc24384f11c8947763ab902124fa04448ee8df324cb1c9c37087290dc610fc2cd847f0b3a0e528eec7270e52331c2708fd3a04606e2663d02124fa37ca5b4c6e317a125864b086bf0d8a15ba4b0c20112c12aae06e9264943f134445248678e4e1c840fd85df8bbe18222cac6ed198d0dbe98a836f0b2918ae3158be48b2b16543ebc6df172916565558a1f0dc215442be8b8b0cd6044439386c30e521c8483e8b83118e0804304860f18f22f845cb85bf0bba177c2eb80eb02ee03345be859504d61f5c8ee88670d3a3f4a50fca1f155616044a24aab8dc62d9a50fc6df0dc62aac5b48117143d2aae36f8946943f1b7c3728a1e86df4c5433586df0dca0dbc3a38b271556456636f86e317d1394e2ee8e52a22f1c9c39086090c1e177c7a04b278dc24c742c08b2712fd2aae5558a42964f4c74336883695cb15f42c0897895571b7c98948378b0226123a3c6e10d861afc37186c50cbe19942b7826d0622076c286814f2462006401380cd00e2128424f852508fd0dbe33586c30d7e445c1b7826b0cc90dbe98a86df06de31540a48aab00e61b8498e857d188a044439387210dca28f461d8337132e08045a5860918ae16fc98c436fa62a052436f931f15661b7c3728a43022201cc4cb86f5222e4c540a493210c2619ac36387290dbe1b8c19b883726460dbc6398647193a0c341899159077e320c3e187470aa22c9c1ef8ae486df0444039899702b200c4033875d0f1616242a8836ea6471b843948303061209cc983c2e1191d20de37a866b0dbe20da4cbc1ff132d20de9838d7b06060a8c62f8b51045e20da983c66b04b2191c15083071c050dbe19b86f5222e4c540a493210c261d1c42387c30f9a0dbc33582590c92191c72091598dbe1b941839159260d4c8637086df18994c7e08880730cd61b8435f86c50cda4c742be931f0ade12840a485bf264217f45538c4f02ea0cdc44083a107ca2d12990c6e118694c7e37086e514754c7637086e326372f643368bdea6330f9444053118d7e1b142b785050941445e98a80730cd6044435f86c50ade12840a38505222d48c636387292462113288bc7270e5246cc88b87270e5246cc0dd931101994c5636f8c0f16e6044498a85810e4e1ca44b48073263205d41c89196a6334c542c089690afa08045ff531797c205d41c88d84a62b1b8c5e449658b022592989c117131d4c4607580e50941456e39387210a52082c3074975807e49e24b0c6df0dc63cec60743b392c225d44be42a986720aa41d94f3787be3cdc20682a522b52cde37183db166d4c3e222859923954c3633d915291eb006c47a514580964512985c11119fd4c262dc846f0ab5436686c802aa4b3143492c515f8dfa457a983c29b053a01cc1d44e3383ae38ca982c543244139ce06d8e72a6071c7c17082aa9dcb0be417a82ed1dc939ce06f80e31ce54b1606d92c483db17d40f6530180b2036c17687b2a5ff102c1788826a27b44f489952fd8b863f4a94dc5bb2535494e0219252a5f7488c21f8094a5f3226c2d992f780a6156a1d7c3e706760eba97ac50d23013e3616880d51f194bce0258d26a4b7040408285a295f30e1c57c4c0981060c3492d4be18e521c9c0da49879812261c2ba8be0a3f31b348fc52f18dfe43c4624802aa5df13fc83652ed81a20192975c1c101c23d8a974c30d05894b9e2dc8562a5cb3e1446e50cf965e433c608482b89fe10e441552e3842e13fc41552e187a20d7421a52df83da1ef63c387bca5bb0f540db52db9c360af296cc5090b3a166a96bc5090b354b5616582ed063944f689e831ca5a7140c29752d185f61f92967c43d09ee1222966c0bb019214ba965c10b02ad4b2628191a687630cec1d852c783b6055220bc2150592105a962c2ed06454b0e26e852ea5831e7c3b64f9f8dfa0e4c7cf52bf81da073410752bd8e6e) (ReplayFast.packedGroup 6 0x1a342b48e10a5d714249874fe380f63f8a7b6d2df1ed94b9632584ff212642fc24492e380263d3a96fc0e325930bf4977518189ba4b22864c505230140960b091369edb39a441ec28b1d2d10a6001800b08511f761e790148d5b0ff474b46ab85e6038c35683210c8a13c43ee883d0d551f7617980e30d5a0c8432287eb0d3219ba356c64505e6038c27887bb0f6e1f0484987dd0f46362424686ad250a146c21b843d0b8a132c74f90c91d45183674a82f301c64bbc748860d18e309cc74b460d9d2a31c475282f309e2038c747803300ca1d5c3b087dd0f461834349928498e30bcc07192ef1d221ebe1408e9687fb0ff4746863902d6041c74581c51d3210648eb8d9087fb06f40df81c303823a2c7518e99181a36140ac816d0aca39a474e83fd21261d6c7b643fda04a3a4c60687af18e23a44187827304f20e847478e9507fa085416483ab148131c66c290251d263a74606816d1cd215940ac808118e23a9c6348a9698e34b8c702800918e14b4e7a78e9c96030a5c74b4ac382da3a5a4d7c42b0816070496f465585ba214a328c6550ca11536564854c934b16042c18bce933b2c045a34935933a26941ef89ae925b245c496893492471ac41514917922e248a55bca53156d297652e83e71585278e63d840b190523fe47f89e294d316c453452a788723622952c4f10bee146a93cce651c7a192c6cb521180aa11fa26ac0d109a9438e02786e10dc610fc98c4115899a4a9200dc6e10dc6006c08a4a4f81ba146c8718062931b263432386491c8126366cd86451b0d24664c6851683f707ec3034917922e24622f4c3e307ca293a2d2c5e90b4a03328efc0f124bd2cc62a98936948f0f945234ae7950e2b9c1ef8b2895db2bb454883df1661463e8448362a2c704ec8b1487d90fa221262ecc5d02e921f68c7887ca3bb09b4150518f8cd6231c123864108ca233a8b1c3d90b7646ca8a5c12d236523c612590c4919f233c34988f0910701fc0418882a22f11a469c8d44a16f16e42379256a15311a458150878b6634221e1c0c30182101c1e15051a5ca41e2273c08500fe139a2d2c717018a030404280810b49407e03f80830e4a0b9a7fec6cf0db2197a7ebc3cb089926de19c89b6903b1bf440e4e778faa119492b43c5810602041a383c49cdf19ac8b14e6b818602e41994e539ca639dc73582c91cdd39de16582cf1ced3f4e13f8664913b01fc041889c9cf73a3c3168e9a9ceb1bf4335881c9cdb42149754d178e4610ca1e1c44d010602041e483c28797020c04083cb1a2d394e7368e7505a239ea71ac24323f938962dc846f1ffa33f2710c2e722820ba2681c1ff025e358a663c4b90bb21682619c475216d2fb630e823f19f92da683d914b23dd2d8e1f1918f242d2d5e36f86e30dca290c9898be8947703b46ed49818d861afc61947478cda2612318ca3d1475154606e80db1bb111f68ef86608433084c10c835486df1bb4854907086a7408440a40118c620dbc008847d022e26044b481170aa2154c1a989850e8e25121a9c3530dc225fa589c0671373171c93e49818dbe1b844c0494389be03ac969447d8dbe1b94521858108f918c637186e5145218c436f86e31286160c5f4494380221b8c4ad463196d2004431889b90dbe1b8c4ae86e112ae1a444a149b980220dbc08886c70e521b7c371815d02be26e45f68b131b6631fc6358cc70716065c1ba83c12422320a589c7270e5206e47108369181926e60af801106de04443718b6b0dce214442687cb1372492c7108d03162526e637186e116c61a644dc809d0d2e2d5a710c7270e5206e47108e2519323184140828d0526407c6398c6f18f6320c17d8f8d20753896148828b052e09fc6f08d6d19a220c46cb4e219bfe31fc65c8295051e0a0c6e28d53106235ea663c6df0dca31fc9538c6a8c631b8c5e486e30c622faa417d117039a08144b04731840e1822318c6e30dbe2fa41b786e300221d1c5ef8851109a3cf437186bf0d8a15bc2df873117c50d4e30986e90e123f5c4278353105e18c23a3c67b0e8d258639387211ca6033223ec6e5122900f60398996802300f4008806b12c21b8c370847d087e05b421b86df198e1a141478283052a190c6a98d7b1b8a37bc6f9821305de13dc12e9087091d331e1b7803d02da37fa4b0c03d06de258471582971bd9132617e82ef1bc900f600884c9198e388401e81590dc21b7c03387570eb2408481887851c4a1a14140828d0526190c71a8d871aba3744739c2131c8b0bbc12e4e35a09a12342458d83016a004c12e4e2586de1b843718e2b1c7a154c93c869716c53886710816b0e521b8c370847709c63f4a710c6e30dc211dc265815902d64c7c6918e452641331e2648011007a05641b789610dc21b7c3718dff1bda1a1423b86431bde371c0338df70eae1374663496180221b8c2a98b66899300444b084c918fe31bc37086df06de3264342864305020a4c6398c7b05de084c12e87a9210a321c8268c888993258463780110dc21b7c1b78c990d0a190c3718477099631fc140829318e631ec177821304ba1e843d490b3210a3fcc630804f099232224b0c36f19321e9e1468c7e89931b84371904d0916321c21b847c807b0dbc37086df0dc6001c0188037007e00f464c8c8718c231bc3428d2304ee0a243218c89191a31cc63d84f705de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190c03c903e8cb73284651810b0212009413783b51d4e007c72d80cd0cb639a462580f11d41196e00f8e5b019a033c6508ca302160424012826f076a3a9c27f8643020e3a2c03c80ab0cb640fa32ec2771d1d196e00f8e5b019a071c0df8ea31d1a372c6f3860c87033a7413782710c8643247478e3f1cd1043e1dd8e8a815702ac0878ea705e64d2a087c02501560bac087826f19463284083810b07020df474c8f5b26a5043e32d8e9d0a163a7c21e850d1d4602ac05a80fb004e006400f8ca31942190c24487f3205619741d591b51df60ed40878e8a8cbb02ac1758025058a3a4c17b84c51d31196e05582eb003e009472d80cd0cb60b1474986b30cba4ce232dc01f05d602ac0138019194632848da810b0d660ed632d924c815f3d4c29a83c681570bac74882fd1d4e1ad474882f51d260bac01282c505fa3a9c2858e9f1d3a10f42868ea305ea3a4c1778e9505f63a6405a80af015603ec0138019003e0eac8da83bb076a3a2c77d878921262e347478213002a00cc7348295265102c605881c907fa0dd474c50fd838643f29acc4ff1d394d4e17b8e92a62b13d417f909684d73a441098e9d1e9e1ea48428e05262a05641358ea1269a3a4474e82131e9e1ea43d181cf254a3a3298cc30721c1489634e933f0cc546263d49031210a1d5c244800900cd432614a918893770be491241e380f6078a135c0f10a0a3a740e78e8d1cb62c04752887d019a4c6474a80df04d64324188830d1d323a4474981c1081619247f087a50f0e07bc2f7853284d73a9474e8ea70c8a3a540788e5b10fa03349a9927f04ea09ac74982e31d1e0b244dd53539d4a3a7475386450cc620f49b08940a69b03740709358a683410c74f4e5b9cb63a549a093191cd1396e9a98ea5268239a40e78e8d1cb63a440de82ef01be3a74324934d25694d860b6829aa6bf192474e5353a6824d465808e68a6834d949a88ea526824d4c0e68e8d01b2076c75181bd08164d7c2f981eea6bf073474680d903a63a2c03c81db1d46396c74882fb00b606f43c8935f0fc94d469b080d926a14d869b08e5b1d2206f474e8649256a0bec9b2c1d91d314d8e70d82c4a6c3076c751935f89fa3a729a6c4fd03b63a8a72dd34d26a6396c9a5535d81be036c9acce8d039e39a272dc0c71d2e09fc1398e691d1e4d643af904103b23a640e68e8d208a10ac74982c71cb54d6e1798322a6b34d2c9abc0db226d4d568268e9a8f1f1e3c3fb535382c24d460e68e8ca69f0a04748534d867a39a29a5ce95269309e474b482b8c8a20ac246534781ba45a29a2c1d902ad414e3249052a68703cc0bc4e7b84fa3a523cdce9b08721e6a625c27b05063a543558ea4839f073c19ec27f1d2d073e73d8b011d4a21f407681cf1d42141c19e8e93061a05e219ece9116023a9474e86491cf6073c75093431d3621f40769345018e0c4c74c8c4b1fc21ea4842904d0aca15a40aa90051d460da47458aef08120cf29a2c50702f1073e58081cf1d4939ee73d934398962c0475283ed1d42073e0e78e9c9cf72c047528e911d4e20f47478e7b256d4d0674a933f85263a5a989c37d1d31197674e80cf017e02ec05e80b90cba39a407880ed266a3a847468e9505da0b2419087c10f464a9232ec0cf006601943ab875f0cba410474a8a4185da4c4a32ec0f71d4231740798e8d01ee3a8406780bb0066190c03d8ca319423a746e3856514820bdc17c8e991d4e196c32e933d86fa055c89ec109241d290602c87e5037e07047458e9906fa361242cc2ed059244f442c8a40a67715940ab4c6d838e070c7458e8d18da4c9e9938e68a1fb13cc87e53399d2e09cc7475337907a3a3a897d12f20a54cd607780cca6673a8c2b48ea320422b0c0ac80cf090e00340048e9700c60ddc1ba875b1d2237e474c533183820bc43f24ac395864cbe0b58e9695872b0c996cea118bb13c474e4ac3829205040a28ac301e23172561c14502b20da45618e6902ea0ddc7488e9d015202d427684f709fe3a7c7538085019a0c34749821713cf096c4f39136a6573a5c1bb8e909b2b21046ca532583b605425f3c21305de13c402e80e30a1a142c7518e9f00fa2f9c74681c3212e424c9924be780fa13c402e8be70ff2424c7ff909704b6071c1b48c6d1d152f9e21e8be7265312243248ea4a64f3a54071803300ca1d5c810860d1d4e14342858ea31d3e4c962b4927ca64300cc7b34e3f80662222212c4251d2d2f9e21e84f724fa12245f38ea70c960a0c7484be78aca4c840e680ed02d2054480281551c7e00647458369060e0c4c1868311205e3a5474c8e931d223a84071821717cd4c8628693158ad23a8a7b3c0dd00c9312e0b98e96839f21f407684f100ba4c840068013087a3a7c99293150a163d9c3248e91062203340de81d1039e3a8c74c85f118964c7a7b3c0ed09e212342b285691d4607340b490051c7e496454b8e8b06223a5474c81c51d22038c7b35321a6424c9675386ab263d4c8607684f1262a122424386490aca15a47488ea3062207340b4850d1c7d4c5643e80ed09e21fe48498fff10124c8498c8e95262a4c5a990d093101213c42868ea30be24c5c98fce9526330a4474b531781c6146a98ac5f11d46074406682eb061a0c447498e91042e192412e531385920c82987c3771d2d1e6e3228e7b1b121e6c3374e118c8a) (q (ReplayFast.packedGroup 6 0x73c73480ab1cb6196402f87f902b23ffc130814e867b21f40e78e691cb6196c1838ea1019a4d34276850b1d3a3a7c83387f9210a3ffc3b0888900663a3c1388e91039e39a40558e5b20a6230c89b426b85e6425a0e7d31f078e3a840788b011d4a21f40e78e8d1cb63a742d4826b1d4e141c0668311061a0c4c7488e931d323f8485f87bb208a4cda135ce9d078e3a845808ea5107a3a3c3cd83ed09260cf413545a981e22c04752887d1cb619243228e911d4e0c4487043c7878e2c0475285a91d3a0bbc2788649262e202484990bf13d51d36285830726691756502831a8b53073c2fb8e8c857f3a7474882bf1d1e207c75392df0d56175215fc2ef00ba4d3427680ab1cb63db4753850b0a1a3a7c751807d087a209495a874d0fca425c3248fff0eae424c752848726760da415f85a8904b02ac72d81c31d1a073c2b48e6924fa1fe48428fff0ec244dc46182be903f0c5c5f3932683c70c5c753850d1d4601749a684ed0436088c7478e9305da078c63687a583924c4a35bcc271d45194e1398e8f0ebe41043ab90bb01561adc74c8377054e194c0e08e8c8ca7033c05e86531e6a31747498dcb208a3a3235bc0bd04e63a3c0678e5b06e609bc79a821110b23a4a345c033019e0192256c03326ba01943ab90bb1cb60bcc6c692ef1d2649fc74843799d2e3a949a78ea5084a3a5474b83791d1a4d7472d805b05de0a5c1468e691d1e084c0b08aff22660da43ab875f217640c4820825d095a200c3218e9913ca21647518e930d6e4d02256c313061a3a642568e928caf07043454379a6ba141c3d283791d261d5c40f8e910622195a1bcc1cf1cd203d428380ab1cb6328c650913700ca05640168035006618e40a88e9b1d1e0de41b884910c6e3fb4508481f815640c424183690c711e9672d8c088f1f190c8c09354884b4cfc752405f81b23a34997887d26ba3a549a68ea11cb6017c3588e9d019e4c64753864511c2036474693430cd602ac0a8814f084a47d4381856f1e821b5c32f8940884b4d7474a80d9084a3a32358ce6926ba3a5405480ab1cb60c1c18183011d4e3a4474986471fc21ea48428e9d1c0a459c8c446599cb6033c9a68ea110fa4d7474a93191d4e033474e85031b1210f474f465380b23cd43588e931d1e01ec17b80332069123e85d848f0f1e3a4a247c4fb091e0df479a448fa042396c6518ca10c86194c32c8e9d087a123c2b2933c8f1f1a3473d8d8d0cb91ade0e18dfc8d17102c0f7465b81ee4c622ead3511d4916a61478e688853192c20bcca9104a123a1e3c33d1d210afe15f8064870331f415fc00704b50ad6214881e83074d2474840ab9d3a0afc0c18ea706223a4415a830d1d26085c05583071d2a09743248ea506263a642418e9706d2041c74583ad26ba04241e3828d1d1e0b8c1648935082d0ad615f81831d4e0c44748805b020e3a2c1898e99061a3a4c1d683071d2a4d741c080cb00f202ac07d80270f4242fc81587a5212d060e0c187a1057e175474a83031d220c042d44183820e3a2c15f85d51d2a0c1474c83011d260eb41818e91042e0e0406580ab01f6009c84d902b056a060c346878e8bab1754748865b1cd201640838e8b057e0c3c74c83091d264d7407d93591619196e0838e8b057e1754748830f1d320c2474983ad1d32073c746840b26ba105c13a8e8e8bab4d649ae838100b6041c74580790156425c9728e9c8b533a4c10b92d287030afc05e81071d1602ac00f80a5038e06fc0e28ea31d1a3a6454b81cf061e3a9c7348e9125de3a7215fce9d0b523a9c00f8e5b057e033406783811d22041c74580ab0c9613fc2ea8e8d037e4ad22eac0cf039e4bbc73445a9857e1ad21dac3751d2d0afe74e83811d220afc1da8e9309da016c0838e8b00f202ac2d48ea70a1a142c7518e9f038e164421e8f63062a1a2c25a45a9842e13b40838e8b01563d3c32587a91fc642140e3865b1d4610f42848e9e857f0afc74c83811d22041c745810b269a17547508ea70a0a140c74e8ea30b523a7c32585910d6e39a406d80d91d2a3a342b4922517e62dec0a1852117551ade0e781b0876b13b415f8e9901560ed474b837507f90ed627683811d22016c0838e8b00f202ac3d9874d212e401c7ff9093076a3a9c74e864b25c6196e2768488876b03ec012850d0a163a8c6258e9e857f041c745810901f600941ee83b50cb6401c35b850d0a163a8c74f8efb075a0afa35bc65b200e0ed42ea81071d160f741c08e910212009435b86431d3a0afc0e280ab01f6009c1d68fe30f4b060c27b878f8b1a472c74f46b78d6e0ed232dc109076a041c74581c500f202ac1c08e9100b617543d984ed0f4a0f7401286b70c863f8415f45d5803e396c067934d019a141c75043b5820e3a2c1c08e91003e396c75383b5019e4d340668ea10a0a140c74e8ea31d3e16442b485d4857f0afc74945d59c121e3c2ea43b59d4e0e0474883b50c963a721dac1071d1607141ee83811d2204240558025057e3a4c9ac8fe2857f0b147a982be87034c3c74e8ca11946042c084802504de0ed47538643020e3a2c055865b067a39a47088b8d038e3a8c28485051d3e3a841c0860c9c2313fc07d8025269a036c7508e950a06141413e8e9f1d463a9421e8591091238443f98e932056312e77d83ab05892e366508ca3076a0cf47348ea709fe) (ReplayFast.packedGroup 6 0x574493494182ba236249ac15b249d1836232864089f71424306405f89f6017a496c35d1b6d249639d8e3a8153161c40a87e720421e5424380b3015207a21a9c4fd0be615a424383530b0d245e1ef83e71635130628184c091c349ec85c91cc90ef0574493887711b1230e07e877c90c313e46dd48599ece13c47dc483d836e012c0da482780a201340dc4825990a49f240fc39d0b6604d42ae86db0a7e15048c742af855e22641df481b999e094431f442584a21cac2128d1d06c920665258a588f5f142c3c647a596aa310a2edc5db14d11e6e039867b05451e5e1ce91fc8c7b333c31e478f8d2e1a445d44735a4ba45ec66788e51ea91ade1eb920906c91ac623890108d5b0f4494980511f851aae1ed81b48d1709b4855465d8c3e197a32cc3d71a25194e1eb824315f10e161e8833f25260e14886842c8c1b10fc8e544ed97a613b42c085831781174e28184df226916a604285091bc5060e0c18eb11d560b2475744ed97a613b460045598a463daa276cbd30afe2f2a256c4ad12f625742b8896a8963075c39a44ad895a3fc44aa44ad8afa4262247c73b07aa33ea245c2f3104d120e39c8fa919c609f421644298a764c22212c46108ea156490144038e3243cc201441788c64b9a1fec6cb19dd0f1e1ec8cbe876b1a544ef424f83ba17aa09ec24f027a0d921c0c6d90d960e0a1bcc24721890dc627981c90fc90ad6270919084d7037c13542a7922e24b41f283e71249073e1ea84308307060c77b82cf1db5060e16882cb1db1043e391922e8163038457940ab87a23f0a02fc43b0961004e5c4907d1729002e02f81cf1cd2004c0798e8d02c20dc4058903100be033c05f80bd039e39a4055836903063a4400582fd1d4e44bc74e400b83063a44058903101560da42418e9300be004c19882a7056a1c0c1b880f31d1a033c0e78e6900b22bfc12d8e8f00160a143f2905b037e043a1b8c05f002603dc99642a783063a44058903101560da42418e9300be004c6ef8e8f207623e474c425d8bea174a0c1d30f0157004c0c18e9d0162408402f801301e63a3407b8ea1056a159406781cf1cd202ac2788e0524fa12347538e9f0c86410c74982f51b9e070c1fe86b681631d5c02f801301e63a3406781cf204a39a2009ce9d1d2a0a9c74882ef056a15940588757204240c41b8837904ba004c2454371856a1594058875720423a541538e9105de073c02f903101563a8407c84f1090e004c12d83690c723a5a058c1cf1cd2017c06780ab1cb602c41e3814e8163073c7348e95054e3a4415a856500be033c05c80ab194632841b4870306e23a8c2b5868b00ca44dc747803501623df46ca8e9a86e30bbc0e78e6900be13f41b881c31d1a372c7b3838100122c3c3d4437180be033c0e78e6900b2105c1bc83711d410a9e0558e5b054e4c3c0a74371a1f6000c7b342a79d3a056402f80cf039e39a41538757226d0a9e15a81591d2a159402f80cf039e39a405590211d2e0a9c13980f924fa3a3c74f91330f1e194a15ac0ab1cb6055c99582b51d3a02ac72d815702a2056402f80cf017e073c734837106f203e410591370eae17ac9994371856a3a5417781cf1cd23a740558e5b02ae0544561805f019e206215ac0ab1cb6055c15a83b51d310ad602f8e9d0156396c0ab8151158605641b480cf039e39a41b88e9105f62bfc74782b50c92109215ac05f019e073c73482fb01e63a340e082b4884b0a2475243718156396c9878156857f15dc2be8b2080bf017c74e41e3806a3d9a058c0ab1cb605640a783711d2d017e0558e5b00be02cc15f856502a22b0c0ab405f81623a440f18ea106f2017c17781cf1cd24d7440c433d8a060cf21bcc64b06f10afe21284f7057e3a7a212c1e31d42017c0588e9105de4d7420b842906f319241bc8ea6857f078c7508e5b2096078c750805f01623a4417781cf1cd24d749778ea706f20c343248e931fc21ea481890850eae122c0048c7c83c7017c0588e91039e39a472d92df057e3a9c0f18e93010641720f1c0b11d22085c03d84f1039e39a402f82ef26ba01640558e5b03c61f9487d87570aca429c89b41e389e2073c734805f01623a44177935d0156396c0f1825b0f5240c43ab8c7d226e00240ac81510aca2c3a0f1c05f01623a44177935d06d21ab2058c05f062e073c73480b106223a9c0f18ea10c1a3a720f1c0b106123a4c1888ea700be4d740e78e6918e23a3c4308a410d1a1eec74f875b2302320474d40b19cb6078c750904b1d3e3a740f18ea11cb602c4751850524fe0334749887d06f23a9c346887d06f23a9c752850500be073c73484ad0cb902c627b807d03c63a8402f935d039e39a40588ea506f23a9c179842522d200cc32e4425839e39a40558e5b0f4a072474c848f029e1d5c1e3c159226d02c627b805f26ba073c7348e5b10fa03342838ea70c8a0bcc40d80b11d2d078e02f8e5b0f5e3a9443e80cd078e3a7435581e3261e09ba1e3cea51d3a190c27681cf1cd2017c9ae8e5b0d563a9c286850b1d463a7c83387f92126421482088090ec24c5c40791370bde3a340ac820f08124b141928e93058e14d202fc05f1d290cf624892c280bf017c21242618f2e1d7a02fc18326be060c19e8ea710fa073c7348e5b05fa017c06686b11d3a13fc40c405f85fa073c73480cb09da017c40c8e9c80bf))) (q (ReplayFast.packedGroup 6 0xe34335807323ba0a7c19591650dae1b4436186210702229c83a814102563d528b2c66b222945860938a1aa2bf44546508cfea0df0fbc1c5906e9a27344c90f51598fa23e4a4b5c54522c90836106896aa29b3a24760cdb31d81451e1d08c26a27b3ec451f512f96da170c2e48b6ea2470f6c88fc09d0b7a06da886c53b0dfe43ee5908cfe9def458c77b50eb86564abc86341cf8e76081c0e74c27840e225c6138730957304b455c4ad38d9e476a55cc5b70402377c0da491795a62954569891715712b4e56983df148e29ca870c53b22c93c4679c855c9e1f0c9c19680cc9d6739f426a8eb29d7307340aa4eb59e223ae426884cd1d693ae678784d71d713c4675d8f1d09a63c4284ad095037143767e892dca1a741c47d8822f0222434a86ccb830aee2dca86ac9450b062e0a677ccef1975434e6b19161090143160ba81f302ad429e1ed90a6a173303490c4ef78b7604ec77b855c99df1b5c88a417d8b7633bc65d812f0402470c3078609009e138c0be901c8fe30cc43f850af86820e746a450ab845e431a853c09d05cd427e5ad86971715426607483329b3308446cc4b758b5a273a4a3c94716e9425691f81ba902f1174934476b80720b3c10a80890ed6205a848c137241541f601282b9247d418607f8150a0bb44f40a850538872113a81fc43924d90f1e39d83d5212107c609d83c70db615720f5c1f1014a07aa68ac5ad1a2940d694686cd1ba53f761e78fdca04f40c43ab8c7ca04b13c4243501d836a385c0d8501192f632ea240c3db0901401e33d849e9fe3070c0f4464f82760f642af86db06c1184e309864e872b014c1ca4bb58dba0ef496d49f393e61a6c5da4a59874229627f6c30b1d2d34f633e84690e1a1c8c69e4c5d8df631727f5c6e10e32469486e4fe3804e360446d8af89f9b13443f74fc38e421ca421a48f787b60ba22ccc5990a124882473c8e70d2223da61bcc37180a15c45ed4fbf89fe12327dcc3cd077d286e79c856089db286c86c44ad89da12b27dac05d09fe42527d9c553007e114a7d5d0a305c9152638b86dd0a9615227d1c2010b6e1aaa2a4c54900553e3e27a851a981f03cc20e83329357183c0e88604841719fc8af40f9841603e217acb19172a2e5c50e89ab15a10ac679d8c3f181e15c45f44217842e0bd415848c187ae23027bdc57323d13dc628584c29edb020c830483f80f220fa7b5c2ef01b63e3c9544f6381b63e8c6404f5b817603242994b778b8617045bb4acb8dc62b2a784c3ff1e113d560d881bb0b622fda5c2c07b05da425a4a3c565236e2e142bc89469e9f29a462f4efb9cd2478493e4d81870e360277bc6db0a7e150484483c696eb46dc5ba49fb813a44ea4fac9fb13e93b6e285859a95a7291c5694b9d973a2f8a171c07f05c522ee20788bb10a128963498a249db32c2456dc69315b53ac604d84670ab13abe03c859109f2399a3dec239048a00aa0f7c0df063a1ef40f74eab8a763512753c1df2491280e50490eb14050ec61ef83b0973716045cd4ea5987e15fc5f44e278726389a751c67f21593a865538691155d3a7e4bf8e9d8d22262217bc2fb05ee3b8274dcfb51f9d3a661178fb29d2f1b3c36386d50db64d8a74ac109268930c68918c2882672d546184123824604cc0154cbf837e32fa49ac1bf1269238601a88e09d27038495249818cf62602748c0d525a93a3e38c93029d1b01ec9804aef83a22bba745c4f5250929c60128a7081230f540484e7ba2c6491267dc71919f506662db8198800b07140024e6989ee3f3249cc0f712711cc639d87309cb713c452d465d8dfe197209ec3d702791d36042874c9c7f03dc56a46a1a04e1a82663c5ab198d38d61ce8e349c774c748ac4e11805e4bb2704c169257d312637f8c489a57140c6954e058a1645ca6fec569250107e61c681f8802f008c00b4de38a764be26efc1d31fd52bee33f8afa9b971b2436886650d5d36ee381901c9ab30f649064d1d879e4702689c34b241d29c600c8a7099f71c7c86a4cef8b6e48e20ccc7250331338e2dd914696ff036c444451382c2144a155c7190555005e00b909e91571b948f647c98f9247922dac5b511552de61a4918696db2db45bf85c516f1248e49182a0896316742584ccb80a23efa65fc0d303d132a61e783db21a511de024849307da138c429824708f611dc2208cba883f07546d244138826107c3964ca38b3a3dea186c30d1961328609c8127206d2bce39c8af2990b1f3c1b54c7187aa080e1988203086931b61f3833b0de1319e235855e98bb19fc6804c598e6e1c42625d2cb14a21572613c73b0b6e0f546ac848e8e6b1a0439a4c018b6e3eaa5f9c46517cf1a048574bcb8d0218325e0ccfd0dae4c225d4c523223d2e3629d856e8e6316dc3984b898b6a332a5b0c3a70e292d7e1e9832b229929a662a869f18b116be2d784bb08be13a249cc5070a6524de419814e8bc3178453447c98f9215ec2c08b5e8f9324dc2b98938869b0d343e48b6096f703cc1074b2181fe476a58dc7171ee12c3e37d8d00960319fc7d443ad9dc20eb47734aff861e09ba579c3d107360d7c3678710958714ec67f855b00a611ec0138443087e15bc0ed81672196053c63380951c6d2966104896a942300ec22792c1011527ae1c0866093bf0f8c880497b8b7606ec0d883cf248d25ae198843492ab) (q (ReplayFast.packedGroup 6 0x15ec4904bb197621a4c61e44678dfe21f4335904f21e2115c23392549f932f642b98c029f4311a45f34ba397461a4c6054bf985de4aa25eec62d256d158e5fc85628c9f0e5c327498397ba16044c14957934a255a7cdc5bb1f6e4432327c13b07b2193c1b0846b08b24822726cfb7025e32ec2a090c4826f04dc124823b1c993a6e36d834523b52a1e551857d150d04de1ec8b0b06ce04dc9044e4d87b2424490483608f370e843cd4d439ab218ec36c825494cb19ac532912d196e091c6a1864094cb3a6c3358cb7225a29941238f9b062e0cac5c98b19172e43d47264f9b87b61204174809724a129961348a6e84831a4c53241f18b7604ec91b81f10aba15041204f918c321bfc29d8de31d5611847f5479784961e5a7c2c6e321c13e0e6d9829c9d3744b41bc8cb6880f450c2034e6f8f861f2c7cd4bb781fe4c924fbc461240125e61ed8ccc929b289451f437385460dcc14e4269976e09a44a6897913ee19ac0ac911715f12ede4a68269176e350e2378bc4976f2edc4fbc94d04d23e0c4fb8b92978b3a6c5c949f7929a09a42148e9a92f32534134887d0cd639bc4fb8469178a25a42bb8979184b3514320853f0a8230925e2c469209d27de73789451a861abc4a6826910fa0e444fb8b9316e62e5c34f8bb708ea11842bb8f1b1706192477a82651f912ede5b9894d04d221f45e2824d047a3ce42bb8d45170527de6a1894d04d2314c4fb846f176d27de6a18269178a091c4fb4e6f929a09a47378f838b7642a2737c1491289360634a8998929b36040ac894d0af62e2a721c5b71cdd36064a682690cd636047218b671f062e72721c2690cd615cc5b98c0b1c863e0e5f984650a4612740398cc69d371a4c5ad4e6f8e763e826c0c94d1e75350e73782689a730e2c19583c6929b09a44a682471a71253613481490cd625342c08b670c1a2e724a6c989128a1a4c306894c9a730524677c5930b02331e4c4869512152b964a686931311256e5728bd10b06256a65bcb930d2a26fa612c24d047a00aa5efc4650a4612625e7c10524092f16335864093ef314c34a89f6978702f4065853096c7316c3498bbe965701cc1c882a2964721f433588e5199e3e72582c469175d0afe15f8b2b0ae62c8a575c46f1a724c22531c45f1f392746320845f13a125968878965178525665318bc50af62562531c5810ae6259a4bbcf831fb9255e4bb857d12ad28f622c92008b5716ac39649958032027a4afc3d522dd24fe29d905519fd20f641e809f25b917862a185e091b707d42174847a3162e02421c0bb132920de37186dd0e3a157240fc6e30e2e14f436e47018c4200aa375c5a10e4e1b722b1d16d179d0fe61fc83fb0199048e2dc853f1e72048c23885628c4f17ac0eb85a6815f0d1c82d9005015d188697b855c8b1f15cc2bd895e8a73077406642698e0e24fc1348539002619b4383858f0cda052441b458f97be29d47c8453984d214e40a4826d1f0a298c4a2453984d214e40a490d48a733e14134c6211fc624fc2c7866d180e09a42bd898484d324fc2c7866d1696301c38380130c4221f43758bdf103e28f429c8b050e02309462b85c904d21b3434b91588a7319b460391d90e0e1c046128539108e218c3138c568e0334d47c846eb8b1e24fc3368573180d189e2e48fce8b1f163c1c58c270c41163e310893f10fa1bac5b988db1b0228bc4b485811792455c380869d17ea2cbc4b48b7323b221f4608858f198e40441ee81df10861cca2c7cc11165e2bac867833916c6350c399815d0c4e218c2c78e9a8dd733bc46d86eb0af62452375c621127e1bac5bcc57b12891bae375887d20d63dec2bd8b790e0224cc4b9869d0a7232dc8ca8990996f21f443188690fb2211c4958cc7196e4042423c7c5067243fc3138846a023331c1fc83fb1e82181c8c68a969f0732dc7c14cef8c4219ac6c08cef0ae62d9a7c8c6971f21188649f866d0c4230ec2bb8c068c43188486c4b8b979216044b447018b7609b4380887d0cd6198436b8ca10ab918863108af995f22ffc2bd897895f3160c2bb8968958f1a4460549eb8b022642310c6210e0e0e44335807323ba09b44f5829f158e050443e906b0f7a3d8419980bb056204bc808462184da0e440a0887d20d619ac039829f211241bc310493f97161c1c49f8013029225fc2c08bd914ea2ee249fcaf917160524884893f04da298e531858116cd298e3358c490e0621f4371853b1136378c6508a631b961982884cb8b1f0b1c0c43e866b04da41ac88a868b21e2052c884802b21b601b4183849f00aa0a72134c073072221f433581451f0a09a41328f41094611ac22c8fc99e72048c6e94f858542416c18b83dd081a3e147e4510f8af615cc4ab49eb8e020c1418389ea97172e2c383801318062be48878201072201cc0ba812f0ae62f628abcb7908b2464a5c5cc031716443e2bd897e97172be46c08b8a96f31b8c38b853d22be2de483ac13924013f8e1c58c26998f0d1c802926e897b17642d08cc70c1612f48ab4d8187220804136887d0cd601cc0ba812b023e40dc8874af9a0ea30d246dc70107120f6419f887d0cd636047f1838715f209b446d8383189248728afc6e30e2e14f45bc855f08d6118c22c8a71005541d683a858312fd41d62be857717b23edc6014f558b7621f4335915e8c4309b438083d503fe) (ReplayFast.packedGroup 6 0x9440948659246e11d49044241827a423c3cb8241027a0afc0a18b150cea1bb41da87090222213c3e28fb10ae6283a33acb25057f0afc2c1c725079e05f21dac5b7040236140da81b10e4a16d4304860f03b6385c00c8156857f16dc100812f232d090612082be86db1e5c09e42418dda04f40a18b172206346440886910ff62c1458e8b3d165a228459a413d827a090448f857b0b02160c5468a6d15062a7c53a85b314f642a434b8aa484ab070c45e4241827a26242c0813d17c6090409e86ed028614ec2dd8ef70aba28fc0888fde8483160c2c0857b027a2ff48088bc6827b09547bd8255048204f41b684290d26246a1b6c2551f9d04f612a813d048309547bd858304aa0db47e78429076a16cc8548240876b10a43498a7686db09541b68a6b14ea1a448bb436d8d222a2a12ac88706da0954376814310fe1c244268f3d11f60ed434a88fd121e446434e869f0cea24221dac255110e0ed247dc36d04aa1c1c34a890090ff21fc443c36d04aa1bb40a18581110e1c244268f3d122223ec34a891692231604488491791fa276c88c869f0d3a19d44e949118af61a544e548fb84aa0db42c08190910f16041b6825513610db612a836d198d21fe12a869511f50ed634a8691120d0db612a857b0b060db41da85b310fe10a4854867690ff09542bd869513c10ed61da842913850db677b891c84ab0db443f888704aa2512443ce9f10ff0db477b858110fe09545b3487f86da160477b908c86db0db448a814310fe0db43768709109e1f1442b87d921a6391a2cacf390db63d7c15c825922423ee21b6c87f06da160451485810dda050c38488570fb2213c3e290d317390db62bd86ed028621fc384884d0f963cf442787c50b7624744888a21110e245c2ca815d1f620db419d8a0a910f16ec84390a9146a04447d88886944316ec4888017146a291467f8f9102223ec451090ed223129162bd8b72946b11a48438d4502721b5c94d8a19847e18fa488c5830af6244450c8a4516dd24468548d0922fa244248ec1430b7624747c7912c923b160c3768709109e1f1448e8cff02223ec451a491d8b0615ec8a8487f92661bb40a18581123a282480e8abd16521c241f3887ea03b423c7d08b1894130cdc504491d8b022c9438c8583203a2cdc123901f123a11a458c501da1ae44b427285669fdb389467e8139024e333a7e9d07b245247fa3a9c6e90ea5216621c8858948b4c2c7d848e591ca446452249b58d2a26d2504c33b14113a6e05080949ab31b3c74d4a6b8d2229aa6a1cf35053118364648d4286871a04125860c84ab092c34088c9068609546ac493192621a6447d4f8f89ca2ee27afcf3905723d7a48ec24707af16ec31f92671e86186c83a418582a606140aa413d8d222472094c3d70252206c31f86d902793e360658fd295bf034456f4d718d0235c21b1c68106c50d0e34083428c9f458c3274e958cf64452600c0e31f1d0976279825c94c3038453041ed81c207b233ac67523512f3e39d8c0083e3458c0f8467d8aae2f3a1fec67d07f9303e1828c0e95df03d45774a71804e29c267dc71d19f5298e30d8a62876f0edc7f642e786f63a5205bc71f05d202dc173448385de3e321c7c38f090536ee0138dba905713fc4154fe3809248027e9c0c525112b7e01d8ade9047071c4114d5f806a2092656c03318c5230e0af88c29877037c99840b1838602c212ec1c304b926be06f89ae930f491c65d495992b2261a5d7c07f228929862788a6083db070c0f648c18a1249923bec15f0ef9109646484249037232440d44aba37e467a1cec39d1a9223048578243065612ac8518fed053205bc18d455988ae1562563c2e9158e0b9a58fd0a709022b1e19382c4956b014c23f4957998606d247fc70712ae1a6447f4a378cf63f4c24e41fb873a48240fd44b7896e28da532cf391ba526f6123832b0545244e10385b72496040496e46bda2820efa30ac12f0b761aaa2c9d143029d128e2dd8cac88cf0654303414382861af453284a317721fec79d8467187615f498d44a394ca1af4582814309462fcc27dc5930afa4662251ca65160a2ec20fdd29d004a474a0a1c26902863a8435e826902862abc532866b1ae2395a0a1ca650d7a19ac0fd81430c2a148c251909d0bae13ec8ff8c8e8c2b2ee40a1c6bd03f6299443e81430e69159e3498b1e83f7299435e8269040216dc2b38baf0ff604bc2358d85189640740ed81fa8acf244c4de8269156a357c5638be3164a2f245148bd917d6185419b8566958f3f242b98ac692271af4532866b122635c62918fe292271af4532826910fa244c08f8734922701cc2db820102ea361448987250e6a183c00c901c9abf451c35e49bd8d7a09a409682010b6e0f648cb436384960d0c1ce836302421cd23a3cc4f0cda315a35ec9bd1abe1af42dd8af904d2443461d85830e8d357e35e8a650cd6413c4deca650d7a16ec23490648d7b26f435e89bd0b023a7a5efc397184d2b960ee8d5e937b256c532866b17be2e742c08ae491cb422c51f43438db20d0c1a288e513790b7616e8d70a09f2ee42918463093140460a992ab0a82374a7f5cc030cda301a3a3c74712fd3dee542858112411af68468be28acf0f9444085670d792e2e7bd8b8a9fc711942514bb1973a15f45d84c3b986a19b461d4a8b951615ec48e4fcf951e)))) (q (q (ReplayFast.packedGroup 6 0xd7c39e8f7287bf0d7c1b18085026e028c28586b50d5e0c441ef86790df212da1efc36307fe2adc39e8f730daa372c343828f16150e6e57e8b4107be2a8a1afc35f06cf1dcc357435f87363bdc1af8d490db60d14432435f886a3bdc1b3835f024a1b6c432c6cf23b612b21cdce350f2e0e6a40cc81915d9152600e8029010a152489a47338de61ccc6428864903320641f38a4b157d22b698d8be890f32b9c52b83e307ca292225bc61f096d21d643c887487130e2448547478e8e317a450c0a3177516ae38b85aa910f2adc7a78f0c90ff1a5c53e481b81de0ba23fdc0c701760cca3d2cc0d11260f021ced1ab0a6a0a821cbcf4f1e4d0d8e1b192970ca6323a1b1c397073a02ac1cb8fd706c6323a2eec67b1ff90e5e2ee83970dca3e5436a8e428e8b1a6455347058d5e028414482870cd11ab63418fa88cbb16044be464f834613a21cbc3970bbb090c1258c8e8b83471c2d145938b2619722a2cea5131d14de5de8697189910d6125839a87a3256c4c7439b93e61a5c34c89c487331a64626413396aa1e9409985c118250e5e055864f072e22c436788ad095a0e5c45892931ab10e2634c897e870b2ab438440ab81562f7c1c240ab8daa1c6c05583d1072e3e541b082870e924b82055c39907a21b941cb854525261ab40558207112e16dc39d83c7091e0fdc1fa8a0d01d20b7406685270bba182a055c3990a8a0e5c1c480ab25260e141cd8fa905121c6c1e88537034610d21c2c54507321c0c1cb89f10dca02ac94983890a9a1ce47d48385051210d40d384148a8b3f5c3828e350e0a0e5c1cc81371a92009c2a28ad28e0b323c6838c8f073204b46ac8fd48ceb1b94342896b026d185e35783b11e51128e2698efa880f1c640e78745080e43321cdc4a30a990e661e8839b072e1c141cc8675086a0a1c14a86168ceb28ec33a4705872e309c382839707360f44055836706c20a1c1a287fb268a0c6a3fdc1ff14751c16096894687371c1439c839b0e221b243b88af3051210d41e886cf06c2069c372841508591c161cb8705184e251a382c12d132d1ade4bf857b18050ec61d88b928d4b16cc71744498d9a1122351d34722d2034475d46a18d42191c3248f1a8d433bac3228ef4886b0f441cd8739086919d63a483668c2f0e6c46886cf11611736069901689073b5c75682cf1dc10e661cc84830ee1098657d8c8e846f098411b459585aa45c2203c313080d159e8978b6d16ee2e1a29bc6a10859120e1478af288cf1414304420d8e760832212c46f0a550ed610984831c890ec687a8b9686db03d4298436596e22d942b88b80857f2b2c72842558d061c52128c6f9073e288a120d10b16cd07ee38b85b1199904f63408469184904c666792071c6d04ae7118d27231a181a094c89b1d5630ac36985d72302119a051c0a3155e028c4d183db026207ec09e80a302b208042db888b0252358c04e811f025606dc5d48ccf013a132c16390b108be00ac921823f214e120415c8d7905260a5452a8a73148e3aca0fdc25103f6090409480a30e0e2fcc53342518146268a120c1fb01461a4409041fb814604c44d1813d024604a2098c0a31d4104a60518e5682432a7454040a38252028c51f8121169a1bb40a18709109a1f2c58891a082530db4647812181461bb409e814307b60484384884f10ae1f144d087d9026204a42de809d21a606e451f817707622c246b185bd07b602740dc818b0c7248aa094c1210dda050c384884f134204f409480a30f8a04c47d18177076217bc42b87d9109a3cf40ac88ed11de2c2462d818f07ca446483c91d11852103c28080df05e6173445e4129814630f409e81290afa3edc5ce4131822204b489e412981462e8c2bb8c3c82432d34051c13d02521e5c09080a30dda050c384884d0f961a548d08b11133104a6647812182620f6c094813d0242028c09481310dda050c38488570fb2213c3e290d30cea22e450e41318252028c09e8e3502861bb438488570fb2213c3e290d32105028e4da813d0252028c1ed908f0243232412081310242206c22f81fa848309441b282410db21c12120c25111920d9435b86d92179028e4da813d048204a4847814304aa02742de83db040206dc0bb9015022210a43768709109e268459282bf19e228240518a0314290afe3768709109a0afc45c8b1884ab0904094908f08522c942be8b3e82531bb42b381430e12215c3ec884d1e7a04a42f7813d02b21a4c5df83e5223241e48e888bb0d4a1a8c46588cd01be095215fca1316720afc5a541299ca204f41da8bb1025240f21dacbb102861bb4384884f0f8a09043498bb916b634340888fb114490afe30b853713a904d63488fc8825304d40944241848204f43cb813d048238d46474241827a109412083b5057e28a42b98a2e876b2894120c6ed0482050c384884f0f8a3ec4088836f045e109442b87d9027a165486987fb076a32da3fdcbc10e0e2f2c7d345958dda09040a18709109e1f147d88111084a04f42ca8e511b0a3e8a2cace5102863cec3768709109e26841b7822f10ae1f641ed8f370f8a3ec40888337109a1f2c65d91c31cf611d42ca8ada8ceb1bb40a18709109a3cf4472465981ba018a212cc8f210609040a186ed0e12213c3e288570fb2434c81e4123a16e2fb40919308857f42dc23793091e86048a094c4251192) (q (ReplayFast.packedGroup 6 0x91411c82a50a5e213c3488a3f0cce04440dc81770d56062c9438fd30a4a2b22297c8510e121bb429746ab93421a4451f8667196624a4570463b8b5607c404e85bd25ba18ec502832b11e518ee2d581f1013a16f431d4675a24a481489d463b87aa0cac863831b074248f230ac0f11f9507c60f885d98b5618945e78523225916ae3128bb8869f30340a7834f24dd07ee29e81fa895720f42558fd08a5f2a8c543857714e629d4548450f874201cc19583d305c21e6c6a144bd80e603c429744678a7e205a1fec3fd1a79104e2db895687bf049445343d790022ed21e8c1c71d5d0f1607090fc870f1c5c37543439eaa3e6a125c4591fc508b60de85e483f7225c2db84bd068504ae71985ea821f19d44c840f99cda121a037c52900de03e2050c01706f23942048c3db03f5008620989c8802f024408780171ca20f6c01084691cf60f5a010c0a11ca20f6c00b810f007a1c1c01087350282052c25640a19ca200f41e2810f002e1cd40a58f3a802f043c048803d0e0e1cf409585bb0d5e005c72883db166e07ec01092270da21b5404a83d710ca02848798387201e1cc200bc017012504ae120810f87a2092c01e83d1021e024472883db002e00841eb876308c211d429d8703029a486c0a5812a8043008403f8ac6802f0d1c00b83d708ea1184900861d057208b21d7c377054504ae23083df0261043e3578201160a3edc68c812f1976164c2a091c3098e11d4087807f0256299430a83af04ca3d7a087c5b712f6043c96689aa87a3049472883d1178a00f45c585b707b647240a5873487a300f40a48248875f3f4406392cd03ae143a1c0c4670c1d0246048824b012200f4340838b1ca20cac5f38b5f113a490c1e883af07010fd6066883d1e82182c2ec8882871b1c0c1ec42ab8c7e125431d4249973a15cc5d14203824e07e2048c875012107e623a84610261024601e83f507aa16ec10182e105d20244041809707ae118490081f90f2e46dc29d870319fe387c0d1902c83f316ec0fc812f03fe261c35542038b760f5401e8707071a16ac46291b704921c0c67f847508c2049c9038ccf0262207c38d92270556025403a83f70ef2080a1c6c38d025e07fc443925302e9221e2dd895e91072fdc255c995095520f610385b707aa20f243ac32b1ca10e06851863b24863fe41c0473184ca46c21fac03d07aa394417082e907160f4494a831b1b66065c14c915d21450f461fa83ef07a116ae1c583c68957081c2db891321b911b60ed903888b707d494c44138d362802048c3d50b761b8438c8090807b00f472b8aae875f11b422d8d1c807b050c72880a3007a2d7c15286ed0e12213c4d08ed9075e2d8a1e8c22b058a1a0485a8f4281232cdc80f83d708c211d490082b905c2104c255403d812239440518719007a2cdc80f83d708c211d490082b916bd00f6376812502861c1c5ce894d1fbe160408883d1007a0902048c6e10b6e16ac0518e2f01221cc45e786d10a0a18fc31d84910a5d219661989f6904f0cac05045ab8146081c1ea86e11c8616ac36892270c7e025467d8fdb1c451e5e195837907a61b8435285ab244e1abc74d476396f22dca0f7c2f1081607ba32ec1d7019915f62be865c8a1f181c2878cc28dff1c0c36e837501291a1e39681bb04021cf233ccb6b0b0225222d5c73b0b5519d62bd8c108ca702ec5ac45e9908217a2275c52509d5188e4fa823b847607c42be8bd88c3f1494250460d8042008c31145e99efa2d0a2eec82721c90b7602682dc8bb72ecc5cf857f129d175e7a0860e8b2716cc91b45598a46130225bc5bd13f5115e0278ac68893149c7ba440384ea100c03a4387a25247c40db424b88d24292092c24b0ca60492125cc8f049604941c383ca880723e41c143df880602521ecd00507810f2e19f8b0a873f12542ad439b96ce15cc5b941f183e21a642be89d686c70e6c2f48a5c86c33074599412586c60d841258125073e028c450860d052612041974367921e16044ed436186c6028c092839f21850d7e34b8950868b02742ac43438bb603321a0c3bf080a0efc0ea8f8684c319ec97842519716478a124cb03128d04961ec8124847730d40f8c69913dd04ee9638155039a182209bc8bf1ba504b68a484e8824b04943b1824b068204da092c12515f604b409bcd49191d04b60f881250daa36ba092c1250d5e0d8c05183ff110d04961b181f1026e028c0968361027604946a691e2826f1cdc128412d824a07c409b85b7025a08048cb4137824a0d140a941258dca08ec38c83cb06821d8c9158137049204944b5423b83e216dc1308b0b1a9a0d8411d8249024a0d0c2c98137246a01fc2e581b6868709841b081251616092411d88f103e241dc2db83630cf60a3c1a1802300fe172c883434387fe19d40518ab70d0d098637f81f10db609842eb856e84c32ae46ac4243819644c20f8c1f10682352404941f186c607c409b83670b7a0f7a0f8c029096e090c0f88a63191d07c625b8029048607c41a18c8e83e312dc014824306be09840f8443597d643bc5f1424384862c7a1afc4b706be177430f8457086a112230fc8f122591776478867b2259112630f84490cbd07c634281f10f2e153225bc4b715f62ee225bc36301460cba21ac43f0cc617745858275200d0f7e441887486cf452c8d7435f86ce0d8c1ff83df012a) (ReplayFast.packedGroup 6 0x8bc0508f9915a20bd44fe82a50592429c4df420b881204dc0518b9484071bdc44087cf0b7e1f8c88d8608826f44b44508137128a080c62e8b728407080c5688b9714de0f9c19d8137128a31b44408b830b7e3552101ca6f04060c5c1058b19024a28742f6833906d619fc7b4436b8b7e2e5c39b8b830b8a170c5b98b7d0df6150c2b74339972e0f9419b85ed06d62f9412c822f0cfe0a6a105c137128a19fc1d2420394de1b7c1018739041626fc34d8f3316b5082e1238a6f040617b495d83b10d5e0cac7814203824a28745cb86f316320f944978f8b045e4aec1d841378b662e5c09b8ad106722e0c2ee838f1632080c1ee8fbb0fbe3cf48808b730ce618645c883b11be1080e19c8b83026e2b440ac85dd0bda231c320820b0e4a080c1ec45dd86722e0c09b8ad10e3217b45cb8a6f0bba1a9c1f28b190e7249da353c337172e1bc45b988750eee14ec58c87230aba04444f645dd94de2e5c19c8b830bda2d9c08b857116e61bec2e08b190cfe23421b5c6f306d647dc7de45c1866e0f944f643398bda19fc38a41378bda2e5c19c85c10e6e38a483b8a6f16e60f9c37b87cd0f8a3e047d88b67022204da2e0c5ed170619042e08b190e720ce45cb85dd0eee29bc5b983e70de117065cb833907c607944f6811716ce16ec2e045ed872617b2339d17f0c8315fc5b3463d8a761bec59091828bdb17b45cb8a6f024a28741d18b1916221d5443483b1223117b637c867314de1c340928a1d172e1ce495d8b19045e4a2a2eece29170616ec8968b9704161ce458c81e50b8326dc2e0811119fe2dca2e0d27113bd16ce0928a1c855b0ab44794567a5ae179c302446d84a608fc015445782a21a9c0a7410d8dba3df4086928e88a7017403e84f7212d0fd61778fee873b2104665439780aa115a1a6c1d920c1095e10e812504ad0b7e71985ec857f15ac2b68f7c809b013470b85f884cb32ec3668712849b00c444441fb81c63f9c47482c70996494a0e5c2df0bb904f60dd81cb037104ce6988f5280db01b43b9894680db0d342368566802f0e2c1cb86e1002e14f40fd806d1a720e2c1fa406d857e11a466f4017872e0e2c132826d049a09ec1418275073a01b400b83c7057d005e5e5801716020e2c09e84691e7216ec50d863d02660404959439d850609d41368b011b661f244c58b010b822eea126c397049a07ec1ce838b160222721cec38b0d0226f413682650c4a10242a78469073a16cc13485c11d0a3bf47898271006a3c0406d80650eb21d7c3c2904108a63a4421b8baf1d7916ce5808bba83f70e5c58087c9072e2c04370838b128e1cec2d98865102e0f547a381fa8b83005c2378640849b0e5c1c585c10d0226f4126838b07ea0afe58084ac849b0e5c1c585c10d0226f4136826508d21ab43cd824d14361c8c39582be8d5b11a409e8d1504da2c041c581328b830e5c58087c904da09941cb85c10b661ab43cd824d1e211e6e71280168d5b0e5c1c585c10b66219440f45c19602251a1cbc38b184e0e5a1fbc5b10b810f86371806d1e22099429e855c872f229c35684ad07160f841cb88a70dc614f48c183310656401472f83d5027216ec0db87d1013d0f8645386ad095a0f8413288bb114d0f8645386ad095a0f841f783c907b10f861cb832b0662229c1ea83e10b7606d40dd879b24ea15821f0c5bb16750e5e45386ad095a0e2c1cb83e107ee1b8c29e9061230514f6366853c872f229c35684ad04ca229c45d83e1117e0fbc1ea85bb036a1e6c2ae41338d5e178c0998396917f0f84210927687c30f8445348bb827217621f0c6ad095a0e2c1f0831b039a05440858e5f0ab9229e1c588a70e7622ec6a88c8e9177081c45348b9804a006412b48b19dd613f477848a79f82251a2b3c5e30d5e0ec42b38f26914319fc40e489d984e12b2441d2430056094c4e8461d8c3a286243ac7390eed072e0e58b7a90cb091c3708b5f21d62d3c717485b8dfa1cdc38744ab8dfa31621fac6810e7616dc1e3848f18e2216c255881706520fd240fc73b04162eea40bc6e11249080e3bb8d2d0b7633fc38d820287b30d1c1ec4801822e2f623cdc1d3248d1e5e36d83490c421762096c12d0a550e3e1a383ef07920e3a3bcc19705c91bb637685d88e6b16ec09c83950abd1cc619589f48ddb04e463346d78656027a255c3d507ee236a0fdc73b078e123c638832907ee07ec255453d8dae1b6c689446da00a11b429e46eb8d064a7a355c9a708f6157a2d6c6b915a914f62d6853c8d4b169c2f2453d8a7a170231dcfc720a5185614a828f09010b8e1f7905a812f020c1714057812e0914036846b0272015a2ecca3d253515f62db82010c1d02662de8099218114be11c824522c21ef2217ca5f1c21101e05183f3824a044a0fac57d07e5044e0a1811283e3404c217411387aa16ac0f886e313f2340c04e8113040e1a940fa84e519f6101a089c5ab0b7a07c4297884f0c761764231845d08e21f5434889a10b5616f40f886e313f202741ea8a3f0c2a06e40bb8113084623cc24082a5043a32cc015818b1611185608886148c7716ac4fc852f109e358c08886910c2b027451f90ab0ccd17660f885ab16d227e2203ce430bb218540538293080d185672186690bb3185403a41f5827235aa0f8c5ab0bb207c431d83d50b7a07fc8e481f5013a0cac86388f3045e))) (q (ReplayFast.packedGroup 6 0x13840f18ee88573016440488050eb602c40018062854b39e401780f11dde13cc50f422b858e0b441658ed719623b820fec3b725d6194435c40f1819e03dc07880eb1d5a03d47648e79005e47340fe875921663b8c05e882901123b841638cb083fb1d648598ee304c63b5a0c6d0611d8506267648e7902b63fdc761418199ee33d4396416f83720a94893412d848e028208fc26910bd02de903882c81231b4438b871f06f2091c85686af0c7e024404a82b505d20a5414980a68123209c814401d8dc2027400e80911e961b4467d90b081232ac405b871b003a358c1ed911f0202020404e86e1012211b422f85af23de398c1de91111b39024600e8d6307b6447c0808081023e0aec6678090823f120418083db003a447c0408d63020227447f680b70e360274370818f03120b149b1861d0a86167c23284490cfe3e9a05bc01d07b6447c04086cd1562091c2408301016e062408f84b91e1d047e2de91ff0302168205bcab107b6007488f80811ac6040436590bd048e024631f845f00560ae46ef401d803a07cc0fe8091142e02dc12383db0b7a02740dc8895214e12048a084b920fa2b1c0c58fd2816f058c00e4091803a02dc048809d0b7a0f6c123867f111e490c4418ac7023e44fa048c0b7003a080404e85bd07b639dc096809102de06e412386152486220c0c58ac6825b007410085bd03fa02741ed8171037216f473b911d013a091c5f98391214e12040968d7906020a4c239822b24863472048c01d040216f473b80b7067606340488fed17e605247d3433b803a08042de8e77013a0f6c9218883023e06e40c58205848e2b1a048d11d0146007410085bd1cee02dc0f98159013a132c163818d214e120413e837918aa30240488e8709aa3afa048ce0d09aa02420c6c09d0b7a0f6c31b846d183612da05bc45f0c3642c2048ceb70c963ab200ec09d0b7a0f6c3708091024a02dc0148027003a117c2d78fd323de17ec222871906a902de0928091013a0f6c37080b70a3e17ec3a09222816f091c0c68025013a024450b85bd09ce41ec2378ba907b6447405b8ac724c246d40c5813302961f220c6c09d112a024450b85bd09ce063425c907b08de0f6c2368f7f0cea429c83e81b8831b08140fb83db0dc2325c58d85ff23d611b47104091a23a47d419d85bd013a0f6c370818d024a1cf47998f4b01223d3491991cf05764bec01383559e9242520c6d11d23ea0cec33f8a6303190cee8ff80f5067506362de8e7706aa44748fa91cb239e06321aac67f1105063688e91f5013a16f41ed86e1031a152c8f581b923e62bbc0e881030df641ec5bd86dd0c6a120219dd1ff23de1194299433987c6027419c87e10f8a26842008fad24d50ce690b89fd03be0c5c88f848102ee3a6204cc52501323f4a19ac52523fd0cc62b48dfd0fee1e2c2c542f58b3a2412171c5050a710aa66c08a3e84a71ba43099154818b1c1c13483f3075102ce03d8acc80d707fc1d08331065201ac0c085050166123c29881db193502ce0ee8a9b112e0312035c06b016607fc1d081eb1ce101ae05983a100d639fc0f5c073015501ae03580b307420ca421e90db03d60906120829504f60a1c3508edf1de649b479442419d0e19143258e8504fa39e20f5c329074201ac86d80b302b2102496787f70ff21e1c7ff81eb0bee3a0c791827b050e3bbc7a88edc80d701ac12083a11e2901ae059824104a610240ac81eb0f321e8c3ca909307420cac7408f1d00e601ac14a827b01c213c428a8f1f1dda132c32492530912221c75a843708f1094e12083a105c502ce12081ff074205642048253226e1d743c382a903d602cc171c5f71e3902ce0ac83a103fe094c89b875d0f0e102415481eb0bde079c05987570fb64084171843d24fa15942f1858d1cd21a4c25a42e3874217dc78b42a9874207fc1208ecf02b20e840ff81db04a644dc3ac90b3055236fc17182f50a1a1fc403f8ea885eb07fc1d08ed485c70e840ff82531d9a056489b8757204207fc1d0843d25923624764827d1da50aa61d081ff1da1094e06c80dd1da10906042850903b61fc2089cab302262a9a105c58d0bc5031604080c5193614c209bc3ef07920d1c1c682e2815702ac09b8143172902ae5cb912d04162c640558a1d026e2e54428884f0f8a1b84120822f21fe2b4438c8e4304162c640558a1d026e2e54428884f0f8a090411790ff15a2091c049424184162c640558a1d07aa04dc5ca8851109e268405085bd04822b4488981111c4a2d9c2c0894503fe358c0da89bf02ee0aa45c94241826e2e5405085bd09961b841058b1910a2213479e88550f7e213c41c86e7124a2e0c12086110c322e441d88b930126193497e8577214e3bec152868e84831b8409b8b95014216f44928cfd0481082e09b8b9510a2213c3e288c7041644b417a83dd07ca0f8c5378ad1068e0f3c7ee83bf24de062c0c38253014232dc15b82b90576149c7e9425387c62b441ee83e514de0d1c937818b079e0efc38c86e1026e2e54463822f043a32dc092825308da287466784ed06b62dcc08885730b262d9a17ad12d026e2e5479f8b93026e2e5434e840921ea466c051420b826e102439e8b83172a214442b87d9109e1f148968125143a082c17a835506b643fc35d833502222b441e7897719e62df217ac409026e2e5442888570fb2) (q (ReplayFast.packedGroup 6 0x3b2415786d90d9e03c477780cf017635ec6be80ef01ca3b8c75684d713521da43b687870f463a2c77a92f51dce102c03781e6820703e41048e7901ca3ab40018009021a3b2415780f11dde249c3cc87a3043e040c21f8eeb1dda1344530421f81e23bbc07c810d1d92000c00482af124e1e4c85985f7041239e40728ead01de3b8c0678a4d0116087c268843f1dd90abe0e082e71dcd040e0728ead00061b3c36d80b91af635f401c80371dae3b0c08192628413000c00482e71dce043415d8ec8821b002400186d90d9e02ec6bd8d7d00de043477480b9017e02f46f38ee30176327c75680ed1cf203c4777820909a23bb421f87fd043f000c05e80b9058e0b441658ed71dc2087c02a91b5057908265678759216600bc157410d817e02f405d8c9f1d5a03b473c80f11dde2ba407cc0bb0012000c36c86cf1af635f4037c15920b9003600186d90d9e1b6c05e8d7b058e0b2c0374009801a3bac0048ee901ca3ab401d80f11dde135c2b28e5b0fe642cc15c400d8aca002477480f11dde39e4775803510b100260788eef00120032037c3d71dc10036006800301f239e4037816102be3b241bd85cb1d8503e60728ead0092159400186cf0db603c477780b906f604248ed8eeb02ca3b0c01b8c931dda10fc8da8fd880df00342b2800301e23bbc73c806f1d920dec7758f6f0f0e249c0df8ec707723f62037c00306f6042456b820923ad00362b280030db21b3c36d80f11dde02fc05e80b91af635f4773800d1d5a01bc76480ed1bce39e477182f101f207147638eeb058a2b3c3ab9021204a49f421b8eed05ea0434265826a858b057c0ca8ec281f339e40178077019e45a2037cee703be0aec73c80ef00920c6c15d8e7901de3b8c20582f10382003475680770aca000c0788eef017602e42fb806f02b205747618ff71dd6481c02e843701f101be03b85cd116a22bc037886a857707040068ead01e23bbc01785f703fb47343ae878720fd00360788eef01ca03a40738e791dc63b2420581c10a2500262788eea8007002473c81fd1d5a039c764816101e23bbc2fb80e91dc601640678eeb09e2003477a82f31802293c402800300621f9476181bf033a3b1a006c1fd1d5a002473c80e71d92058489c80f11dde07f475680091cf2039c76481610bee03a4771800d019e1d743c392f50cae3b9a0fec0f11dde0aec77481fd0457335477541fd854a02e405f800d017a07f47648de71dc600241158e7885770a9405c80bf001a02f40fe8ec91bce3b8c0048e79057608ae11584d485770a9405c80bf001a02f40fe8ec91bce002473c80f11dde02ec6bd8d7d02b2057c761906101fe15b42b58841199609aa152c0f109b23bba0fec0091cf200bc00680f11dde17dc8e681610eb21d748598787197e3b1c1528ee9055e132c26881fc854b002473c802f239a1d6485980f113523bba004ceeb01ca3ab400680f11dde0a947748009099613449588eec801303c477784f101da3b240728ead017629844048807212642cc8018ec305720024243856502ca418215cc0e51d5a0abe067808a854b03b476480e51d5a03c477780cf09ae00ec5308da7100d09ae7718ed70572297c7f9425d9d8e07f696c8eec831b039473c8eeb019e00d40c680630eae1d843ad87a301e23bbc8108e5b0aca039c76480e91dc613c402e80cf1af635f408a851b1dda17bc2588ec700f206fc61d826b170a3b9c77a81fd1dc1063607280e9054100360788eef1de217c47788eeb001a3ab40c68ec901da095e12b82a51dd9095e0768e79005e03c477784f3114a03c477780bf0996135c12b418d80ee01740788eef09e6033c05f818d0162201428a84cb09a2135c7768257a34e3ba20c6c18d01e23bbc27982571cf203bc77182f105da3b9c770825d100e468c85982af1dda10f42688861095e3b1c2c683bb1bbd0abe0788eef019e02f41578ff31dae32c4163808e855f132c26b8f71087e3ba212ec0f1262e3bba12bc0f11dde13cc06782571012136428a4257805e1d6c8e6418d9dea095c77180ef1cf203cc764805d01e23bbc05d82af101e2024402875b0576208456786a9031a097215dc0bb21261d6c7df8acf031b15940ac815b03190abe73c802f1d9201dc0788eef01621d5c8e6425780ee01740788eef09e6033c05f80bb1af635f41798c01078a202440388051d921d6c8598371107e03b415c8ee71d8e39e4152802f159e3bb4083808b02b2132c26b814f200a3ba41bf93051efa4a3a006ceeb00ba3bc40788eef01d2039c7718ec9001a3bb403e82571dea0bcc1e242579dda039473c80f11dde3bc415782571dd10abe279803523a9095e776843d01ce3b240e180e91dc601740788eef09e6033c12b8ee1170a424c4244257809e3bb407480e51cf203c477782af05720b644518256857339e49908ed6855f03c4777875720420abc833400d81d23b8c0788eef09e6033c00687570ec240843d182b90a2a300421b84cb1ee23bd2006c0e91dc603c477784f3001a4c5a15cc0f11dde03a47718c011dea039473c87f5055f190c35c400d81ce3b240728e7900ba03c477784f3019e20244029093055e02c415c883f001a056476384870aca4012157c0e91dc6039473c80f11dde02fc17982ed1dea3b8415d84c320c600a421b82db25d21fd432182ae8577039473c80f11dde) (ReplayFast.packedGroup 6 0x125c8e181cd031102260068ec9035200247778d7b1afa17ea004c009001a3b240d18ec304120224004800d1d9206ac6bd8d7d040e0474211806f9de63b242048eeb09e2017477180e300de3bd4350935b0f821ec40a18670823b05640048db3001a3b240d18ec3032e3b1c07e80791dd6000480c868323862f4c046406f9dc6065c7638079035206ac0d1866b00de108477381c505e207ea037c29b1dc6038c7618ec701fa35ec6be842d039626cc2658ef1038e01ba044c00902b236cc0068ec91c1209542f781cd024a068c76181971d8e03f403c8eeb09e201fc28880890aca1b4c0468ef3093204743fb90930f16202498b8ee30342045c2c08a33043e43243508c54843f49643a68ef1043b164477641a18bde023c2c2411d9dd649f42468eed0f5e1a82047c1431de5023602e800120320a3c7748ed7087200fc2a98e5b0fe61e143a587431f6608c408e4089801205646d9800d1d92382412a81cd0356068c03f8d7d02aa0f841284009811e0234774800d1d92002472f8ec3041205640068ec9039a054400f80251af635f40aa853d200a397c0009019050e207400b8e090b6e374c0dc83db1952120c48040099d5a003476481cd02b20684047814f003e022406b8eeb00ba003476481cd02b23fdc7618037181a3b1c0a780fb004a087477381c5161a3b84180834f001108760e6814f003e10741218dea83431594047808d1dd23ab40068ec902b21c0c0a581a11d8600dc10e8ef310fa09a41148deb175641dc775821f21e2324c62a8eed0a161a82114c21d1d5a0234774808f03423b0c01b814b0aca003476481cd02b224dc1a4821f9de621f40008eeb19263bb491480491cf2371c35083070a1605e210ec08d1dd20684761815900024064104c15f1cf106862b2800d1d92023c0468ee91d5a05640008d7b1afa068480c80f9033202147768e7901ae36fc3b3909303db49f477540f99cf200bc2b2843f01f106860468ee900a6052c0478ead001a3b240ac8d7b1afa3bcc43e8269033200a42208443087e22ac776920509a24a7c2ec845d16b90666029814b0e06073401580b7060a107409281950cfa386c560418d8aca35ec6be8dbb01f33bb46498eea81e302146bd8d7d0ade332c13584cb2561023e0468ee9011e00040ac9019174a3bac2788ef310fa0a6c0068ec9009204947568d7b1afa07340588ec3006e03c431a823d215a11a45918107019e134477680f90313083c3b8810d92b6151207cc46908ca16dc12a90e504a21c940cc856681e33ab46be8d7b02b20034764808d1dd20494047800120322e9414d8ef310fa02c47618037039a3bac27880cf099603c40a880250496064a078cead011a3ba40008159011e406477584f11d8600dc06784cb053615946498eed087e400490840cf81ae246404540b18092397c07f813f0cfa415415f824a811f023477481251d5a035c0068ec902b235ec6be8e7905320a840178f6700aa18dc3ac90b302be3b0c72f85cb0cfa1c0c93983de811b08ac756408989ea13cc77a92591de101be03c8ee3053607ec28b82f105da201c7738ee12056087416c88a90ee900360b08e7902b200040068107200a01bc779901902ba3b0c02281251a5a04fa037c159001a3034134866b200a1c0c0e981070102058473c8001253e05747618045024a01d4130813f18aa068429d86a10f2e15bc54b8936801b00340ae8ec2801b058473c81590002011407f812500ea4ae42dd800d15ae4c947cf856b1a5a0e7c22c8ef310fa09a41a180b718aa2a5c350400d82b2058473c8001008a01d409280ff25723bac2dd81df1de240e400683ed2032118c33e8eef1de6181c2fa856900de2c1c2b788930d9e3b9c937836306361b5c96e406f82a62fbc7cf8269230a310a006c0ff02b2058473c8125257216ec696834d02a647e42ad400980ee0af497482c71dea022417f8f888007049409f400180023ab40748ee300123bc40068ec901e23bbc2fa84f300061e643d193168007000475680e91dc603940048ef1001a3b240e180f11dde17d400180cf017607b40f4840b02b23b9c1bd818880030024778800d1d9203c477785f509e6033c03b82a50a2a201c402880b21661e1c0f6808b000200e401780b11dae39e41438ee30632023a006c0091de2000c05f80bb017a327c0798ead1dc603e4761810d0f1201bc16382cb001a3b8476381c704520af407e88a880df04343b380bb017a02fc64f8ead01da39e4017806f01e23bbc0678c231f9a02347748eed0996166a086c0f91d8602ec05e80bf193e3ab40768e790eb6057c56740f980123bc40ca8ec7038e000c05d80bd017e327c756807701da39e401780f31dc603c477780091de213cc35182f105da3b9c1db8ee080df16340788eef00123bc42f8806f1d9203b407c8ead0012095c778406f81e23bbc0048ef109e6000c06780bb0bea04340378ee6821b002477880f11dde04340f6840b1dc603bc93d8e78821b002477881c301e23bbc2fa84f30f2220842e8872f18d23bd2081c05d1dd503e60788eef00123bc42798003019e02ec07280e901ce39e47718ec900b217d40378ee70636102c17881ed0f220dc430388b680df04240e182e706f615940a785cf02b21eb43cc81e88013040c77480f11dde002473c80f915d20634756400982063ba40018009021a))))) (q (q (q (ReplayFast.packedGroup 6 0xf448340f18896000c2db8d7b1afa03c40a98e79034a059475590110a7a156a0a9cec70076000c2f78005034e2ba456f8acf09963bbc776875d0a061e1c65f8ec90bfa172c72f8703260a15ba078c44b000635ec6be8195033e3b24775843901e2135c77781531cf223842fc8ef082a706940b28eab200903c601d8005034e284473c80098a9e0692001c0050012058c0018ee901e2054c26584df1d5a00ec0d381a51cf1069e56780d115b9054e0b1815301e104de03984ac81e300240d28e7900063ba4776843b02c6001477584f701e23ab456784d301121d5c2b285690fb63bc4257850503b64032078ceed02c63bac27b80031dd2000400481a51cf200d402c807d00fe068c0ce8ec91d8e03648e688e1037e1d5c77887e50a0a076c17580cc8007058c000800309ba04da001c001001202ac0b180031d923bac2498e79000a3bb40d381d3033a03c47568ef1159e022428287570aca17943ed858d20e639a20d3c001001202ac0b184911de621f40018ec91d8e06fc7758eed09ee124c73c80d9000a03c4778850503b603341758dcf0aca17aa078c56901e249ea001c0ff00a6000a0b1c0091dde072c7748053034e17dc76480ff0007058c00141a7834e3bc40e58ee9001200146bd8d7d03f6014c07f81630b96397c09f886f0e060cfc1e5856b073907ee00481a51cf23bbc76481a71de2072c774820903f63ab2104c0e1000a00bc56787590eba42cc3c3808b1b7e32fc265825c83f739e4777819d1d8e06fc47541a79dde00240d28e79034e07ec76441a78002002407f81cb1dd2014c6bd8d7d034e058c2e581cd027e0cfc4198415041d07ee0e188ea8397112c05580090936069607f804502ca000a0d0c62f1dad063619b8e6f1f6104e60ed85ea81e340cc93e40099dd604e40048eef0a9e00146bd8d7d0342159429d80ff034a17dc2f88ec91de21d240d181630b9615b473c8ead10da06bc01780891dd20634776819901e106960d0856500123bbc09c854f000a24f42c381650f163dbc73c41a182722dcc09781a482730024777854f027206847748eeb093607b40d781cb1d5907b60b281a483973bac0d08ee900123bbc2a780051cb61fdc3c585870bee068c76441a1827206840048eef0a9e0014231855708b2125473c8eeb03963ab40d18ec9197617dc0d2896283970014567875d0ec21e1c3d181cb0ad23bc472f8ec90bee32fc5308ec709a20bd477641cb800a2b3c3ae878b0b0e17dc72f8ec8827306840048eef0a9e00140008d7b0aca14ec53a8eeb197604e40938d2d2032116473c8f6f0f16161c2fb85f11d923bc40d181d1032a3ab40448eed010a131c5ba8456835f396c01d84d70c75068609781a1000a3bac4b481a58ad22edc77841a1824e4a7c004849908d2014c779887d000a4bc40cdc985023b25fc336898e801304bc08e80091dda066c8c9800c83373ba421d854f0aca2c0c0d78ead0076134c22787e9204207b2004c00902a7000409b400d800a178c006411d8012000408e81378a0614c208ec11d092639e400480011dd6153c77681371de214142984137887a00142b4835301123b240d18eac823b0024295410582ca0fb2044c9b9159d0026097854f00123b24044846309ba3bb47758005000210f41a98f651de102266bd8d7d24d214ec082853d02a500260048a75000a34d41f5800d87663bc2004c5b9000a002426e8eed0ede155c2d08ef1032a3b1c2c8893a80134414281864e800b00040ac800d1d920024777811d1cf2057c0e68ec31cbe172c38180050112083c7e0854d0a763e3488240899afa003476480091dde047473c815f1d8606946bd85fa800b0034764811d1cf2057c7618195026e3b8c0068ec9023a39e40e680091dde001429080010336369477082ed0bfa3bc42f7815f1d86397c2b285cb01123ab4068805902b235ec6be8ec70da60f447768dbb0ab1066e0048eef001a3b240cd8005800205640068ec900123bbc0448ead023a39e40e6815f1d8604dc7718e5f0b961c0c07f820f032a102476381a11dce47e490a80051f1a3b841b68c0914ea3bd46db848b1dad06860068ec9023a39e40af8ec3000205640e681a7041e35ec6be8414826f0034764811d1cf2057c7618e5f00123bbc0ac81370bfa1804290893f034237ac607812507b647220d0c0091dde0034764819b8bfa047473c815f1d86397c8fd85ca826f0034764811d1cf2057c7618e5f0b961c0c07f81cd01123ab406880091dde05640008bab032a3b9c8fc92151d8e3e348a0836d1dc229d43b58db71dad04760048eef02b20fb477481371d8604740068ec90bfa3bc40448ead1dd637f43f9878509b625d209bc0091dde0034764811d0bfa3bc4300815907da3ba48ef81950a4604947638eeb038e37f409b87f32572449481580fb24b6130410e817e823b0024777815907da04747618125026e062607f92b8826f00347648d2d1cbd04760048eef02b20fb4774800d1d9200040888553039a470c08e87230b7a16c40cd8ec7026e3bb45e1904a826f0224756815909a62e645cd85910bb63bc47bc8710823b0024777815907da04440068ec9000207347cb8e091dd2022475681b9020e303480281370aca42542c68543160e3bac81184a31dd902260068ec903463b0c1048089001a3b240d180091dde05640008db307da) (q (ReplayFast.packedGroup 6 0x226266897480f7362484988091d2501e64018c3b0f6d013631385e2808b02947788eeb0ad222c402680031d8601ec76380fd00f23ab400280451dd2040427080891dde17c45b98823092a16347798edb0d42198c4b3909d17f501360528ef100f63b1c03c8ead094a00040548eef0a06137c7759323009902960018ec300f23ab405284e11dd2154c01f84df1dde132c03d8ec701fa001446c8783015a1e7c3ae8455155639e4058828f0c523bca058c00300f23ab405284e11dd23b0c03d8ec701fa132c00288d9007e154c3c1879f03421152052d2b11dd2166428480031d8601ec76380fd00f23ab40028d7b1afa23643bd82c101623b240d5913514e2273c2c6817f014a07143be8ee71cf227040d940b180063b0c03d8ec701fa001446c877f037e21dc77781db016101ee03c8ead01e23bc40cb8ec90b3a14243c68ee900f63bbc07c84cb1946000c7618553007e10dc2278eeb02371fb44048a6081f303c4778859d145903c603d8eef00f23ab400285f1032e3b240e180e103d21e643d1880e815339e406e816480f701e4756807b1de2137c28181971d92130c2f980031d86001421b843f1dd23bac2a98569015101ee2ce85d280f3000c000808700f23b240cf81531de201ec76381d72096167407c8ddf079e31e45e1407b80f23b240cf8ef100063b0c0a980fd037e076c058877f128201ec77487930bce40ac45940b18f2a02c203cc08500063b0c002811b1cf2034456781991d8e230c078815300f23ba20ccc11b1cf200147758acf0eba1e2c3ac87850eae408425281991de2000c761859d02a6179c1f58ee90aca154c21c8a5b209a16247d984ff0cda094a08dc11b035b000c7618005000207340b48075003201240a88ee91a162cc208dceeb00063b0c00281530112125c7748ef30aa605a40d68ef10ad237f43f987f70e961e2c08d85891d8e09a460641ad82d22bbc3b891c3028625720cfc4a50332000c00280d3038617cc0a981e901121e54774909302f5066673c80d102cb3bb40018ec31cf200c400281651dde17c42798a4e82cb39e4000850302ca14c40018ec30062001426584df034e3ab20b2c0031d8639e4018800500c61d5c810882102ca3ba40bdcdfd1dd505962f78e790bce16342df808500063b0c018800500020cf47798eeb116215a441585cf1dea07240bd8ee682c7054c0b18e79092602aa0b1c0031d8600dc00281a70d361ff20a9ceef09b23bbc77584f100063b0c01b80ce820b13c426b80ce8203000c80081010b620ad2080c0010006040402784e1087e11fc0428e23020a0ad40018d7b0a8617848f585a308da333c0cb82ab02ea115a082c4e1256104068008d2281e3000c76180fd0eae1d6416090b302fe00040e381c51de23b9c2848d211bd603c207cc7dd1bbd01ee0018ec301fa001403d88d91cf2022477440b18002412c28180031d861e2428c80b11dc6450418283ac8163000c76180fd037e1e240bf858d0002412c0588ef5000a037c0f485ef0bce3ba40018ec301fa140c00288d90be61dec77890210bca159477584ff14b502c6002830706263b8c03b8ee6811310fc0248493201501ee0018ec3037e255477780d911863ba42f3858d126901e62c685e680ef037c3a8404d80063b0c07e84fd000a15a4411858d0bce3ba4022cdfd1326236201ec03d00ba3b8c00087e505e60bb477a8ee1010605ec1608001008a3bb40418a971de2000c761804d1d8e03f42c8817e809b020c54b860b03aa0eec42e40458a16450c6d2403d800201ec03b807d00f23b847568eed1d8e0c2c21f84e105ea07541dd904b0c1644a2004c0352399000e001803d1d5a00140228ee900123bbc0d18ec9033a3b1c0df85ef01c207a43ca875b155639e48498eeb1cb615940f64009808a3ba401e8ead03463b240ce8ec7037e000c2f78005001239e401a80d903d21e543ad806280133bac0228ee9087200f475681a31d9206b400180051af635f42fc8ef100120d4a022c03d1d5a068c764819d1d8e06fc0018045009a041473c404d8bde001406c81e90f2a1e1c3ad804d22663b5a026c85309c635ec6be865505b201347718ee111623a32022c03d1d5a068c764819d1d8e06fc00185ef000a3bbc07081e90f2a1d6c02291391cf10116777803d1d5a068c764819d1d8e06fc00185ef000a03840f487950fce181c0d2816503b6153c83085650b0d00f600185ef007a3ba40228e7901123b240588eef01a2001456782090eba3bc43c38ff0816302c476380891d92011473c8003010203442f7800500022b3c3ac875d21661e1c0f4927b03823bc47738505083e2a6c078cee110523b8a058c0891d92011473c80030bde001465f87950eb62b3a044c0451cf200bc01e8ee9000600140ca8e5f0aca1b4c0448eef01f2069c26584d1098e3bb2044c0050bce3bb40448eea808b00f47748003000235ec6be80451d92080480c8ef310fa049480c8749034a172c72f80b108b2066414d4045808a000c01e8ee90002014c04385b7000a35f40ef86070c1e4af439281b7010204040eb81a502ca41847fb81f920323bcc9788269023a3152022c03d020a3ba201ec087000617bc002800101e2035c06880d501a63bbc73c8ee31d92011410081f70bfa1d2481782871de2148c2908ef31dae4504775887d0c5a120c1988f0f04d2) (ReplayFast.packedGroup 6 0x28fc841801d1b0100de1e981ff0b7a02740db83a106561754479401f8b7a0f6c04e816f214d005e3188a42801f036c6c68033108900361f28f8a800b2adc7654003817a0c1c23e4001801e3b240228eed00063b0c0028eeb09ee0034000801702d20fb477481ad2386154c52d849712a61fcc779929f0e96257446c826901f606ca00bce7900063b0c018800d008a3bb47758005162500060068eeb008a3bb40018ec3000a3bbc93e90850ec2000473c80310cb100060228eed001a3bac93e87f70f16003c7648001040217bc0018ec302a63ab40cb8ec701fa3bbc03e80050b1602340474001801e3b240a98ead03563bbc6bd8d7d000203740718e791dc6108c7044001808a3bb40068eeb24fa42143b0800f1d92054c75681a90356065c77780031d86001400091bd1cf205a43a78e09002e132c266809f1dd20cac80c806e802f0114776800d1dd649f484988091dde13dc28b400d802e39e42b2800f1d923bac2b48ef1001a00649928201001e3b240e6803f245a3ab4777804f006e3ba2006ceeb0ad23bc400b8e790aca003c76481cd000635ec6be800d003e08040aa853d0956460c3e4401f801e3b240e6801f0216000c7618031001e3b240e680451dda3bac21e805d00fa001401f8ead00fe065c9168ec71dde03f406e803700c63ba43ab84410e7e0844015401f801e3b240008f650bc6054c1fb81971d59003677585691de215940078ec9039a35ec6be801f007a07fc0aa90050a7a0fdc006403d8aca3bac2b48ef1003e003c76481cd008a00f49658d85008616c42d340438ad23bc42b285e2807b003c76481cd0002159400b8eeb0ad23bc400f820f1cf2000c7618031008a3bb421e805d00fa00140a0803d007e3ab403f81971d8e03f49168eef0936037422080631b3200aa01fc00f1d9207349168152807b3bac2b48ef1002e39e40018ec300620014000803d1d5a054c0d3850520e500f60078ec91dd615a47788565008a065c0d585a70bc5007e0078ec91af635f42fe85ff0079005e2b2800f1d9207347758d7b1afa05a40aa8151003e005c70485691de217fc577803d82a62d4c7564037808a3bb40028aab01ba1d843d18114801f001400781c3006e3bbc07085f503d21e5477580451dda10f484980371dde00fc8124037808620540018ec3001e00dc77485530be6001401e8586808700dc774800f204205ea01fc569001d00f62b48eea806f003c0e180031d8600142f980371cf20124249803d03d2034c06f8ead1dc6138c23b8295259a00fa01ec0a509c6000c761800f038617cc01b8e790926214c96682c7009211dc3c880451dda13e4002803f052a3b8c29580df03de3b9c01e8eea807f01fc0228ef30536196c6fa88d321921a845c74037806207f2007c0451dda003c27b8eea801f003c77a805f1dce070477880451dda01f40018ec3000200dc73c803101b201ec0214037801e3bd402f8ee71de2000401f8103006e01ee17b81db1ed900fe77880e101a6037c7778ead1dc601fc0ed865a806f003c77a805f1dce07040228eed00fa335c85987e50f2200dc75690970fda001445e8077124e17bc7718eef12720a542498ef3007e3ba201bc1c100063b0c002815310e601dc0f382c71dc6102471f400f80be3b9c0e080451dda01f40018ec3000a1a7417f800f1d5a00dc06980431dd6017421e8fb5194a09043c880771dc5010e02c8042801f017c77382ff03820114776807d00063b0c0078e7900b200c406c80439fca4732007c00f1dd2017c77382ff1de200046bd8d7d1dd601740218eef0a0a214c271849307b617e4296404383820114776807d000a235a007c103008a3bb403e805f1dce070417f807b1cf2003c06980df1d5a3b8c14a8ef3007e1fa481092a71dd500fe0228eed0876000c7618553007e3ecc227862d09960b7476b400f808a3bb403e81c105fe01ec73c843b00063b0c2a9803f000a425c66b8ca50efe1fb484d8791089e132c2698ead0086494c163807711b23b8c0078df513763b8203dc05901b23f94004405f9de2077c0228eed00063b0c00081dd00f614146d28ee101123ba401f85530876017c73c817500b2036400487570eb21d6c3ed8785089e134c756807f152e3bd405987ff037e16347638ddf020e0fe456b405f80063b0c0448ee90aa63bc40228eed000a000402f8ef513662a5c756808109a626b407e8ec680bf000c0448ef103ba000403d85051b4a077c02f8a9b010201fc0d8405f808a3bb4770868d1dd2000477180a9092e0a3c76b8d8d0f6a0c5457b805e81533b8417c80451dda1a347748ef31dd64a9c322879c81133bc40ee800100f614146d28ee1008a3bb40448e791dd610f40548ef310fa2a5c54d8ef511a63b94350879d1b1102a624981dd000214146d28ee1051e0a5476b8ee3015243a477a40a9842a011477680031d860004346884b097e3ab2044c0031d8600c4778807b239a0224052c1631d5902263ac874b0eae42ec3ad80d900063b0c018805903ba00042828da51dc20f740228eed000a01fc4298a9705c62a6c1638ef511a60bac77189bb01660acc6c6800f037e046203dc0031d86001477785f700f639e40188a4e80f73bbc0228eed00063b0c775807b1dd2133408d808880f73bbc0008ef102a63ab403f8a971dea3bac0228eed087a01ec77984950155))) (q (ReplayFast.packedGroup 6 0x4c600e9314825f00741e24129803a45a2093c01d182d039600e8df881af007439f40bf803a1eca05ec01d212d005600e8014816f00747f440a78a1a093a050c243049d026e0178bf8812b025416782d11b3d02566a582cb1a9d02460088ce4811f1c843948431113d01fe496835d11bd01d61818f35068101a6282865c80bf2594602401f8222007a025cacb013a48f2015c6c90da219a46e581430cc23d3c0344027822e2f4200ec01d10f61a54477401d804e23bc00e88e2804f233434988ee800b14ec8c1807f07b6009c2dd8fb7009614ec39a807500be008c01580f90146263c1ff8ab71cfa05842e58004805714ec66f802700561184896402b8a760f6c0258735024e008c03f83c30056337c013805f0b96448c47a823f01422e5203fc3db004614ec7db812723b61b3c3d240758e9201d407281b680bf3edc2dd80230a761bec87d404b9f6e008c6064047a1420ba2002c3ff0009009e6968a7508d22ee2011c0b7004629d46968459004e1c5c263809501ae08e4047887d0e09009e011805f009602dc696845900aa1c0c29d86e31efa17a40a58d951efe030c35a868a8047012c03f8023004e0e2c0974027804602dc025807f00be1c0c29d86e3008e0a3404d8047016e01fc0258023051a009c2dd870300be012c05b8fb7008e0a3404883db024a224429786e31cc647bc84f4091804602dc025807f00be1c0c29d86e30122026e2f480278026009a048c0470b76008c7db80b7009601fc02f870307b614ec2b286e31d56157c73d90d123ea068c29782850122398c22382ad0a9102468f788350179011e05b804b0a7616ec8ba86e30e06017c7db80471efa008c2f48e370c1a4a6a023c719008e029a013ce01051619a2011c0b7048a052c01183db02522b2c2dc805f1f6e3e1427387d50c0604944484023816e3edc29d871d22ea024401180270136029c13980b71f6e14ec38e91750122008c013809b014e0a34624409b851e09d497840918a761b443818091017e488c0a5837d0262026a05fc6d10e0602fc6ed80a706ee04d2048c71d0da21c0c29d8561012202fc92f80a704e604d6146866481231b443819223239e052c1be809102630a3c33240b79f6e02dc53a812980962ee206bc6d11d2902de2dd853b016e157205ec0130d0a035c1d886af1e5e3cac2668f30816f0f6c447804b00be1c0c29d86e3029634b402981510136210423d802b1c36429a04dc717012210fc9484091814e432c04a404b812201fc1ed853b048e026c23a8de3016e33342b0804b00f502de03f85b9007e0cba04dc3db048e223c02f80911c6e186c0a5813080ff052429d813500be1c0c03f871b0da21c5c3bb809b08ba0274948924119f5026e29d86e323221bfa03fc5bb0726017c38186e3026a210471b8cff0a7618841ed8125024e045483b8141235e088470d8227016e0b8455d8305033a0534560405f8db2017c8588bb900be02f41a58349068e1b642dc9257013600ac91d91230976054a02fc16306920d2c02f807f0056117436a81f91771017e05e834700be05340948e4880bf0d241a5805f17720d241a383db0409017e29d8a750b721f5402f416386920d1c1ed8396817b0d1c1a480bd02c6026e1ed853b01361ac40288ac682c702f436c8c33177104be00986850c2d02f636a8b370a7602f42ff8b06817b1c8c29d855d02ca1b8c39186d5017a108c22d8349068e1c0c1ed853b03460654172936301962e3467183e8817b05241a383db025e068c0a680bc825f1c8c0a4834707b6058c0a68197017b083c5bd80bd025d05961a5834907b6109c73d802b0692008c391808f06961b54381816508ba07e456141658e462c0a0b1c14d2359054e1a58347029a3f420a8cdb3103601d20a0d1bb005504d658187231c4d04be74b82e4825b430c197801d1775048e6728ce70e59046e0e88f76822b0e8c08a40198a7600648ed411980b64b42084c697154d00660848547004e006468588370c661aaa08ac7391ed219fc341912c821f038408a810f023244b45e28123196d04662728bb9119e28d47284115823215cc5f18691023215cc08a813517ad046608a8135181504561cd80e1021e35c412440e19e76043c09780e102322eb420b8114823315dc5b9841717450456895884681c3043c65d91c30b762c14237867707b646cc2a0853f08da0382087caf9021e2e2c08c80e1045e050c3838851109e1f143b1908702220d6c08a41198d6e1a4474e857b1815045609280ac8217066c0888125002e045c08a810b0a6d04560cd8125002e045c45681110b7633fc7f5857b0335042e00984171159041e29d8b20820b359c61c40d780260ec435786851e5a3cc479584f114b610e43f990930f0a202406b85ef0a9a153c22781af006a453206bc8130a2a3a2406b8ec082070bb410a8dc282030dd46c8406d9f3e0e4c03640f9824a0ea2078c2690e1103865e080a081bb33fc391877681a716dc4bc40898e6e0222059c02f034d01de0e080768163035c6df40ad8086290a023c047080502a692b84ea814b00ec082409f9a2e33fa04cc033204e0fd2047c53b0dd902361fc86bc81131ce41b14081921a266c08b89d880fb1a04575407ba18e1cf2037c6ef1f15018e39686c7077d017e233870080930adc04c4045a5560612021c2a9210600fe00e812c807b) (q (ReplayFast.packedGroup 6 0x1d46ae414d80aa05ec020814d01b601943ac90b30f5617f45e184cb1fe606840cc8cc4834301540bd804100e9053602a817b008201d46444041829a321c0208c6e80eb1eac2fe8bc3099605ec02a807518de356c06d80650eb242cc3c2897519b6022c0cfc1a3195501d63d585fd178605ec02a808700ea066604e85fd0dc61b8436f862280eb132c36f805500061ca437282e91982318421c80db00ca1d643c28451238a01d420383911971021e37186df0dc2000c394808705d2188a0bdc6e10dbe05ec248868482f701540018c991bc235b470c8e3d01b600cc0a787ab0bfa2f0c03284cb09c61d6466890b31fe5053e64c8033000637841788d410382053c27b8e4b21c64bfc668414f9932000c6f080db025101560a7828d04e61b7c35f86c30cca015462a86af131a49e202ac14f02f609cc35f828d0d860154332815b0006050c3578e3d1c9632646f08d971cca132427b80db20d9065e2b28010832b1c9c390831303ba175c053417f99da192466e417b8156127c146814e82b71b84371843f09ba11fa0a7c14f18fe05ec13b8dff1bde056c32186451c06141c687415b9bda37bc0018dc501b61c9c37087290e421b8c372815b242210fc6f9824d259e048c84291250ec205649ab415b8006371406d8ded09ba056c4468df282f7053c6f6800305421244055416f8dbe3d3a0a7c14f0006371463f8e0302de37fc640875720424a9c6f7416f98fe053c13b80010006371406d8e03259237ba0b1c10f1e9d053e001816305421afc3638dc518fe00046f7803505de10e40558c7d0cf61d5c3ac90211bfa37ec4f283831bd205bc8218da3201203ec0ed814f02ae05642b280910b96318c694416f98fe00d40018dc501b61c9c3628df309ee357c0948565037a411c6c285a707d5058e28382770622058c0bd816f0d6505ee225849f1285058e188821b04ee000c0b1817b061a371463f8cb91b460b2c1768f6282f7000c3948e0505c9058e0b1826f02df190c0018dc518fe37bc6f9803516fd058e225872709d21b8436f826d1bfe32e46f984d31f25056e6f684e31971053601a80331ab503de2b18c3680071b7c00186e12185000e001810e81df1b8436f90c281d31b84647400d8d5e380a001c0ef000609e413e800d065203a463f82711aa600cc32185650d8637bc8a98dc721ce37da077c00d0d86046405540e9829a0032065c7270e521c840ad8ff70245000e0068003002f19ec0554003802e1fec735800d0c86159436180f700060ccc07780e91fea09e41388df718fe32e46a98def0072371a001c6c30d7e032c00140f78ff639ac36186bf01ee196c9098332802f058c00b81d9064e10120b1c163001a1b0c35f829304f219920b1c00d002e0c9c6f487270d861ca436087210dbe028c55b806305aa05340b1827d0fae4c3487384a082c71b7c14f867b1729053636186bf04f60a543324017801a2604055400d802e003436f8293028f1abc0cb41218e4e1c840e685de802f1b7c370800d0512005c0b1829504fa0a4c3428147105e1594090814900d50486371866b0dc2101c6a9800118fe03c40198213109e1f1400889a50242019c7d88236828f1afc363830502dd01ae371895a802f003436f86e10d0a1c9c39486e30dca0ca4195801700d601d48e4882e80eb1b8437188fe80d71afc362806b0add005e19586e10dbe27d2006c6e10dbe05fc398817f001a1b7c3578194801b1b7c0bf817b062e1b84009814d00ea09e41428291113e4c447ac800d028e3c3a006c6df18aa1b843a386ef0dca005c4ff800d0c8e351c1198c4c801b35bc119800c80eb1b7c62a86c70e5206646d08de9156e01d400086491bdd066636f80c91eb2065e7a78e02829b1b7c0a686e3029204320a6c17f02f61b8436f819700261d1c0cc819f029a069c2d681a0834f0cb4193896083431b9437086df002e004c35f86c70e5227fc0d0830506020c0c8bc838314d20a146b78e1d046626720d0c7270e423d842eb419f8aca1afc36f86c501f22c8404841998dbe05fc62a86e1032e1d1c3778013062e1b1c394807310ce05248ad93111b4245041df8a6914a63e2c5a841979bfe0a440bf86df01564c447ac81959e9e39920c2cadd00c905fe37086e502861abc732817f0b2a0c046b68185032a101c1b48dff0d2e1a4451f823304f20e2c1488d9719320bf47f787a121661fbc66882d721310656623869f189d06163708c450d22314a0bfc6e302861abc7328435028636f434486e1188e050c6ff84070b020e444c4417b8dc222120bac1a5012105be1c180a2801b1b8436f8b4715520034628416598e632243258c9c82c71ca44478e6a81ab0354168831c82a70dbc0844043824a010a0a8c5b7111647220a5c64b0001046633d8ff48213042453c40f180420e1205fc67f16c101de0e082f100ee1e1c05f4021821e03c4011826910a22804010826910a2375a010c0f1085203c4011826910a2008413488510d362efa078c0f10dd209a44288c5704d2214408c81490cf10466835826902c6054c4288151023205240a58eb102dd052e08c816507b6223c0a590371d2905be2c0835f130505960b1826910a204640a588e70f79058e1bc811882a709a44288bea82a309a4428814903e9046613488512341007600e811880f3007403c4141803a0dc209ac01d1ccd) (ReplayFast.packedGroup 6 0x1d5c3ae90210f0e362472785070a6203342f78cc3037a41fc69b404d808201540048015004a0184001804d1ac237546648b4914be098a026c7270dc21ca4371843f0099010602a8009002a009439386e10e521b8c0208c8d087e438c26e804d82b62ad41ca90490375009633586c30d7e0c4432f802480830104004800318f602ac05b887d0e4e1c8402680eb10a614c406682c70bde330c6358609135e0774641404d8082006c0558c8900aa31bc0018c7b002a002433587290dbe1b8c1748c6105a2098c3b39093259e49f4321856504de2cac48040418156322421e80b700aa31bc0018c7b002a002426584e318c23fcc3b390931b124b3c64e86431a1d009636f80030e520c24170814313fe05bc6f28d6f0592370200ac0090cd6015402e4009801202ac370851d1771002604380ab0012015400a8025092201040268053014e019c0019021206201d404180db18fa39cc3af8d732082290203acd471fc2352a029c00301821d5c810903100ea353c6ae8d4700a6036c96483131add01d60018075010737446bb8dcd087202ba03ace7300ea360c21c92cf209a37f42448d8b0aca364c27f8085032a366a026c055015600240438015004a1244020804d01060a0405380c10eae408469480d902c237bc6f68c75209a37f427f85651bf6065470140c18006473463e8d24814f03d4690404d809a019e3ab8c7d00cd013618784912042014c0268da91b5a41346fe8439259e15946dc84891b62077427f80851e82029c6e040539aba356c21c92cf209a37f42448d610aca35a427f80850f5606546b7404da04242ec02c8003042a01346e88dcd0872413406b856501f60df49a2404d81b60bb408182c900ca0eac3af9041063a102482b4025800637846b6849f1c7a036c01980650eae408496791811c95005604380ab00aa000c39387290e4200546f08d6d093e38f406d8033004a159400888250302392c029815a804b005402a86430012000c1b9829d15fe00949a240158dbe1b8c02682b1009a03bc004805500d600540a480a300061ca439083a114b20fc42628298809b015400480ab0c860304294804d03ba369437080030e524c1a026c0ab010e000c35f86df0d8a15bc026810f01b63d3c6f240c18c862262043c0ab010e02de64486c30d7e1b1c36f86c50a06141428e8521191a32542b7838701c215a42544087815632642488055001219ec44c8c9d016e021a05ccc99016f0a0463f4075800637447398d868013002402a80ab00ea19ec6b640758156002403a867b193101d6055800900ea19ec71e407580660024055864300061b0c35f80b70922378470c866522d6036c178814f0622019403a80f50eae397481085a9259e392a05bc009200e02aa03ac1c900e9019e0018065239a019c0308d2502be068c67040af84263d1203ac4fd0251007600180db00c237440d1856900223382004c0090dc22ee2004c05500061ca407482e905c203ac27180ab0d7e0024357805500061b1428e80b70ade0074057804d01b601d46f240afa4fe428c79a8281028a02ba05bc003193237846b68e191cba399406d803305e207242808128812f10bc7f94087990e3224637903f18e501d60018dcd1ba2353c81f8d7680c3000c06d80d119690176001829c809b1abc02a86bf0dbe1b1424880410ade01943ab902102c639047168dfd1cc1007635786df02c6327200ac0030dc2025c64740098e4e1ca437186e50a0a002405c80c1018605442d240098a0a0154001817b008200547158c991bc235b406d800901ea17f429884cb00ca1d6485987851fe633446958e4b0876113c39387290e42154c0d181808013000c00a8c9900aa35b40bd8e2b1a8200243af9041053a000c6f08e1908160bc43638729208a10ac06a8dbd058e3344184876501d601a41e0401580aa05ec02086e10dbe1a1403a801d002a148c02e80db00ca1d5c3ac875f0eb61f6c85990410332036c26585051fe6013417880611a5e34cc65384df1a6e357c73484530aca1634116404d8a0a1c9c3628e071c1632f426f8e0f1abe1594026405d8dbe000c37086850a46132c02a8041190e31ac6418c8901be278c17881c1010e017421c8c6109be323427b8453016e1fb434c8450802b0154020801d0006049c0a68185190e31ac6418c8918de278c02e843918fe0a04639821303421eec85f8015207603ec1b4816715ad0686178842b01aa0b1c9798c60830b036c032875f208206140cccd571006346a0c2c0030e521c8421881991a520a040c28d1e833301846f482811afe061604c836902ce227a093c0030e521c8421880410dc606140938c8718d6154c4f18b24830b000c394872108621b8c6ad8d571a36154c2058b24824f036c008856500061ca43908431030a34bc69984391a520a040ed81271a3d06160af86e30332154c0c28b250816382a0cccc631c0d061600880db0aca1b8c21c8553164a102c6f481db050235fc093c099024e0da407d8156829b01046748cd918ca01860e0840b02c2018200ec0030e521c8421880551b9a374463d8d251b92353c21c80d9001207043ab9021206237141408d77042640ec7a2801d06d2121444f801102ce338203ac05502f6010400187ab0bfa2f0c26580751b9a374463d814d19c2068c65a80d1030905360af8f5c80eb01540bd8041029a)))) (q (q (ReplayFast.packedGroup 6 0x2400a8551001e003400b803b08120e2c20c8051058e014c6bf82f106461eec3ad8e1100ca00c402040538dc21b9417783230f761d6c5a480650062172c66d88b90c71014600185510e4e1ca439083250f761d6c5a48e1100ca00c40208f6b0b96336c146817f0301010665781a319b900ee0ef8003001200542a880ab001e003401d829d0cd619ec020805100ca2fe495487611b1e02d417982ed0f46145c6cd8d732086133c6c54051806200bc019819f19b501060018551008200e417786df0dca02b437086e301e21a64427885717b22d1462787c50fb2086446e80992372279a020c2d31a8d00ee00b828d0012128405540398dbe1b841cc40178dbe1b940568003001200542a880ab001e00343708299054208bc335867b00020bbc00b8159226e1d5c3af903120820c8400ec39906de096c0788fc50431005e36f86e5015a1c9c37087290e421b8c00b812300622fe434c880112fd005e37086e30dca014409f88b903460b1c04d8cb8802b005400e8c650012324437087210dbe15f463f8171072231ac2fb8c35080e30fa00ac01d18ca005c643800919221b8c3728039193a13d401d84d7002a318201cc00919220034639805b001e0bbc00b8c87003a319401c8c9518fe02ac36186bf191228dc27880a513ca318464181a300f231aa01dcc7f003a3194007800d18e60bbc0048c9101c61b8437192830a2e0b1c404880d00fe42fc8208c6f06460fd42048369113d00e6279812f18d6068c63084d70076033a00ec017190e1b7c371855300222fa42b2810e802f005c3d386e10dbe32640a190c2802f1b7c3718017003a1594128401d8dc61b940088c6501fe481200dcf6d05c1005e00680ab00060a7400b816518e6322414c867b18de003c177801b21c6410c7298c6118ee00e400e87b920d10076109909b0f02015410b401b8722002400d801102ce319200dc7270e421b142b28569192a05ac6c281db0a1a183c3524017801a32246398c6f0426003c72283b50f523184842801c801f00240018dd918f615440078757206200346bb87270dc21ca439086df0156005c00d8dc502ce263c0208d4f053a084c335806b179e183c44f81a306d20ba412f903b0ea624c2020c6e30dbe263c37280031b8a1b84361828d1bc2066c062811912c9006e00480031bb231ec0068d770aa2005c0208003196a003c3ac90b30eb61c9c37087290dc606e43fe8ae9016602c41638dcd0996375421f801b118248446ee809509e603946ba8dc88083000c67080091bb231ec0068d770aa20104029800900063764390857d0dbe30fc0018dc5000605ac2fb8d2480a7014c00486e10e421b7c371857d080e00442b280f680a7000c1c88dc48083003c3ab875b00b2000c6708041009f065c80240418006371467082c11a0a2f8407e80e7039a04046e482fb038a050456281311bba367c7b68de4802f003c3ac90b30006005c0af8ce0802f056400186e10dc61b948928017196a00bc4d4808b1b9a132c55a401782b21b8c372801581fe106a007c0030dc21b8c37281e31b9a2d247088065226e353c65a803102b233846e2807f224a027455a400d801e005c0068041002a0b1c14086e10dbe01340a189f4809b000c6f08d6d059236f2020c00d001e005400682810006003c394801705c201340208052809b1b7c0a189fe8083000c6f08d6d00ba1abc732400d802e000c029800f1b8a354c02e800c802f003c13982771bfe050c36f8146802b0ddc79a400f802a02e400b80030012003c02080150c861ca472a8e3d009e37fc139804c80bb00cc17982d32551003e001800900a615441338041002a190c37086e5002e395471e804f09e24a8c6458d6d006631f43ab875920421e049678e4b21c614d46de8183001e0156348823480a7005405c404f893a02aa026c2e91ada438c0198c7d1c96171c8334041802a000c00b8de0804b000c2a886df004a19c4203866e804b1fac3d887bb0ec20c8c9ab840902b203e200ac0150155007687192cf1919005633584a10013002433580ab093e01540048015004a21f40018041009a013c00d805d00a6036469287ab003a377202ec72900aa0184004866b015603ac37086e3009e064c00d804d00820054012887d0dbe036c033803318fa01743ae878700ea01a471c927b1a6605e403b8521021901de001816b054501a62828069082614c203ac0eb0dc61b9490281a302b234cc656927b1c160b8c71c406781b603ac02c802510fa1b8c3728d5d09ee01740188cdb240a068c0ac8d1b26ae01dc3ae8d570f0e0b8c93d8d6880c3013c00d804d0082015400480ab002a0094030805300ce3574655802f00b9019e030801b004a00cc63e8759216601741318cc480bb19ac00186e10dbe2dfc41286431c7609bc2ba8b2b0239014e02a8009002a009433580031ba2353c01988890c860ebc137404f809a010402a800901560054012887d0cd6000c36f86e30996148c28e84e30c3e01840de804f1ba2353c01988250aca0ac2027c061009e357465584f7005e04a45bf882505e60bc432185691ade355c4f28d68809f00cc63e875921663fcc6628b7f0c8619143598cd2809b010402a8003009a132c26e84e31ac2375404b8cc8809b010402a8009002a009443e80030dc21b8c02680eb21c6013c7188d611baa11fc0198c7d086e) (q (ReplayFast.packedGroup 6 0x1b447514025801a007439b85b712e618940088c2f133e0cdc01289cd005b002c1ab4025933e0f9400687370b6e080c31e89dc803b18940068c2f002e005400dc3fd0155005e0088a98802b0f9400a801b002e1f84431840f0be641e200bc3e50f8a41c47d8801d0222077c00b840d05a6240c6b1894b0d2625c200ec3e5002e103a00dc3e51f76005e3f187cf162100561f288d517a225bc2ba8357022e1f0c3e2818d1e7a1f8488c9079081a103c17e81c30a02037c09a4009983e30bc5d383db001a1cdc2db833900122bc2008c00d184219fc40e800c801f0f6c57a8339147d0036616919d007e30c2005c3e50f861f1479e87e120f23a9c207400980062e22003c6911851000e37186df0e421ca43938007000602ac039800b092e45ac004400b800e1b8c0d28007015601cc00186df0dc600342b2800b052e19ec1418e031bde052c4ac400b8156002c24c400d800e002c00187270e521c84008809119f233ac145827f052e336c66e8bdd0301002e00380ab092a000c8b587270e521c8436f86e300e6002600585650022069467c8ced03022c9c004400b800e02ac03986df0dc60942004c64518a9000e00380090516002c0088565002a02ac0078009000e000c37087290dbe1b8c372800d131e12b40ae857514562f6c14b80711ada005c6a0823303ee006c0404015801619ac0558009000e1b8436186bf0dbe005433280730215005613f8006801700240038297001a002c00386e50dc60622005c0030e520054174800f0dbe002c4ff40158dbe003c006898f0156002400386e10d861b8c13f801d004a00540168cdb0c5a2f6c2ba805f02321aba016c0070dc6069200ac0070e4e1ca439086e30029007600387270e521c84371801d0029009600386e3034a33aa00ec007001209fc00787270d861afc39086df0dc60fb4332810d18aa183c0d1817e8017000c66d8ce105a2002a007c01d0012001c00781730d7e1b7c37186c50ade094200ec69d0b7e00740a187d2803b000c3948009000e003c14580ed03a23db417081730dc61b843728983018a0d9c14b804c801f1c9c394800f0222003402781b4801b0034055400f8012001c0b6800f000e4bd400480030e4e1ca439086e3011e0a5c1348015834a0602007c00f002a02aa00bce5d1c7a15a400840158dc6001c35f86df0d8a15bc09b400f8e4e1c843044009801202ac00386df0dc61b9400684ad0aca0624048400d80e6001a004c0ab001237dc0018dc50d3a001c39387290e421b7c37186e5001a37fc24a8def0c1e26ac3028ded01da05a47b685bf1b46003c4c78cd51972068c14781231aa60b841648080801f001c37187d30b1e05d2006c003001221f400387270d7e1b1c39486c10e421b7c30789ab0c0a03b47b68a97023610b46f4806306220e0c0a18ab68013001c36186bf0dbe141c05584970a4637fc6f78009000219943248c55097a2c9a004c0070156125c6ff887d0a46141c36f86e306223d0409084bd04a1001e0018009002a154402c80ab001e003437086df0dca02b400b800705320a84117866b0cf637dc0008d2905de04bc0128159226e00bc3ab8bf920620072012c6e50dbe000c7e18df700b20bbc694812f1bf602b40128035081637a40ee80cb131e0dbc49040258dbe1b8c5a88b250b0224ca003c0170dbe1b940568003001200542a8800f001a1b843948721005a0bbc0128409071610c4191811307ba1eec19b875b217e2d240328007006239141ac86f510e100960078009001a005400b802d05de1b7c37280ad0dc6009444f8369013200cc01c803516a22c944998021022e437a01cc7270dc21ca436087210dc61b9468d828d1a8209a45ab8cd9224a01fc163804b1ec64844697403585de0164371812f081600d408f89eb17d500d636f87270e42263c0f2860f187d00ce36f8d3b1aca0a3472a837504d2384c2058b50804b003c004800d002a005c01682ef0006154402c8159072244dc3af875b20820c8401a80331a76200c01d8025007100ee69d82c705de070c05e85011cb20b4c6b2830d059a36d2019c00f0012003400a8017005a0bbc001855102b244dc3af904106421d843d18033007613cc80d403b8722000c2a882ef02b244dc3af9041064200d4001855105de056489b875f20820c8419186e120a2375a01cc0030aa20bbc0ac91370ebe410401c83208067000c00480150aa2003c0068017005a0bbc0ac91370ebe4104190839100b204bc4018033006b1b843a240338006002400a8551001e003400b802d05de056489b875f20820c8401c80258dbe1b940568003001200542a8800f001a005c01682ef02b244dc3af904106420c8c1c886e1004a08bc119829d229e313a012c6df0dca02b43708be506de313c3368024805f1b7c37280ad05de44dc3af904106420c8c37080070066279c5f28dd6805b000c2a88d8f1a3e00ec0208035005e00b46c18caf02b2438c89b8d8b0ec217dc2778ad8808301943af876120821e8c401880f1afe364c02083911076366c17984f5180242040f0812880830dd444f403b9a3e02ac00186c30e521c84204838b074210c4918802d00ca1d7c3b090410f460c8c840880f016a366c6c9851b152e27942f78119108500b637086e30dca00b40188035005e00cc66e8d83195e351c09f819d00fe448c0c940178006) (ReplayFast.packedGroup 6 0xb400e86cb1f3a015c01e918100a23c147858f0d01561914082800500522612028c0570076016c028857100910036450800c805700ac050405b8112003202ccea30019015e94f800c802b00ac00a40558dd60032029c02b048501460158818809f0954006404d805642e2025c3fd001901260158878808f20740064043a5420032020c02b23ad00fe219800c807b1c54006403b9ed2003201cc737001900d60158b2e806700ac592403180560ffa010c02b0665007e0158932803b1c4c006401180562cfa004c3a700190016018800c8003003401580ab04aa00d4704800d015600147cf8000800b003400280ab04aa1bac019801100410006015803300020a9c7844005801a00e405582550dd61a0c0198011024a007c004801d0966001439286cd0e1d00e60068039015609543758138807300340558f9f001a02ac01986eb0192055201bcf9f001900d60558fa5001900ce00680ab00631a0c7d740138ee60032008c00100260042000c0ab001a05643758255000200340368eb88003000474181611da10006006812500023b440ac815d1d8a03fc95c80030b764aac95e806c800300ac704800d00620da40ac825510b628ec6d98283052a3b7475d800110623bfa018c00d02b200c483b8eb8806300ac704402f8d060032016c67f0019009e0138a388057045400640298af2301a009c01312da25f2009c5c90025008e2dd92ab17aa157200cc5790aea2f42009c5c312c500461058f208007003400180dd074e000c67f87230e160042001c6fb00063edc0834011813e1bec00c80038022228400184290021000e01180028023008c647400f801a004c016866b002221f40078507005243e2007c013005a004443e800f005332848c1400f801a004c016866b00221be4015928d10fa197c332800f2402116422e852a801f00a400782230436473c18f8e8e805b004400686f910fa19ac8788f38805734041f640138cd6003400886f9251a11ac238852a802300b401580310022004a016c02b006614ac2dc8f5b005e0da4335802d189500ce015802f06d219ac0058653005a00cc0aa402f805639d4018802f154d00ce1d38264806311a4212402f9cea02ac005887e805b2c3c04f86fb020d00ae0158469005a00443358737086619ac81a8369255a1c52016c66b005611a4016881d0023002c008402d801621fc084402b805619ac38a92a1206a4a3437e92ac805719ac009846108ea21f48bd9200800b168c0024021831e001200ec5b10009006e01e894c802f10746d54015879a04ca001c003138d00460018536801b000c0964009a3d60012001c0ab0006002c0048fa117710026001800b1ca1000e001803f0011000e008800312fe16040064011801200fc0088149021d004605180ab0012010c00180370a1e08bc0a18152801b000c5ec400989f600247288cef1ae202aa004c191047616dc0048015001a028a004c00d014608ec05582070e7616d4006823b0022073c7ec883d21ee0022008c23b001a02ac0088707052609e4148802b00110046103873b07aa123c1e3820d03e22b940ea860b0a4620f2006c5810712000c0a48fc8800716ac055800d13f21c1c2de83db013a00446b181b903fe417c001401193f2002c02184070042213c04e83db001a215c3ec87070222199c1178481062e005c00d801100f602741ed85bd036e148c303834519463dd200bc1df03fe00742088b2f0ae62c92006c00b00860d44203802110ae1f6442784a713f216f41ed809d2392005c38c800d0222199c11790a709020adc0178f5722460fec6f5802d066a02a425c844b0aaa0012017c5bd0316063c33a400d868e1c641ed800b06a216f48e4809d0042215c3ec884f1022358c0dc8d1102ee061c002802f01e60034016808d041e165c28f91e6805f061c0c5809d07b623cc0238048805b077c18b800d08222c9200bc4070042213c4fc800b008626843e2801712561604571401fa072001200ec1ff0292028a00dc71d0e322b1c7fd81b6802f43fc200822f003d000e0018686802b000c492401180063d2a007c003044900360018422801701f40058d350009002e2dc846324ae163464784b700ae00a42ec40098006390a003cf190ad23c92002c00d000a045459c4005824a28c40038009001a001400d802e800b30bc0028009001a002c65d86db1f6e16ec39b8583040205f46aa838105bd002e1f28337000a00247db800b17e21bc460a400b80360032004cc21001a001462e8009179a15c45fa40099832003405f8005800a1a644b980090bde30bc00b833707ca00542e086f10b76044467f8bf4801300240088a99001e16ec617800d066e0f9460c87370016080c7d8811111362fd2007c01d001e2f3200ec009002230bc00a8a92801f00240088a99001a1cdc2db8973005a30ba004c699000b30bc00e800913d2003c0028015000e00be0088a94801f0024006806d0012003c5f7897308122a4c1b083370dee1f343e787c50fc63ec4012c15d081d003e6178009081227a41ed801d12e6079400780250b7600bc5448bf1066e0f942e087c7022208bc34b8ba1013a04f4240402f83ca17148288a98804b30bc00a8a7f0ae22a22007c00900da0032004c9e9003a000c00687370b6e30bc1a88009004a3ccc348800e804b1e3c004401d801a007439b802501a6))) (q (ReplayFast.packedGroup 4 0x42003cfb10f861f2c58880070aea15fc62080431821001e0018fb10f861f2c5888bea8007000c0148001004500162bf80268003002400080070156013c02a800d1d3e153c00c857f17fd0006055803700aa00540399047000a0004055804f0ca602ec0638037005e0054009807303a6248c8918020800f02ac017801d0d9a00ec3918037009e01540028001000e2f24005855d0ca62942003c0ab005e0074367803b0e4a00dc0278055000a00040068125000e2f44007802d1e4a1414015812b00923c2a016c03317d62a14514862b17b1003e2e28bea800f02ac017801d0d9a00ec391804f00aa0014000800b0ab638540078006800b001402a80aa800b02ac017803b0e4a1c8c0148511000a0112014c0370155005600a8017805e02aa00ac057008e3ae402381eb1c9a015c01e8047001a07ac0558005093e0054329819302ad0056014801503d602ac002849f01ea147427181f300761c94710801704e23eaa00bc047054211347874015808e00ec392801d0d9e00a400a80571b0a3d4a00ac0310082014c69080170ef20052014cc8f001b00b400e800d0d96016401e8092801b003402580aa801b00b400e86cb00b245ec00680130d5e0b0c0148051007a00c400e86cb00ae3c3477c8f070d1a0d9469f8e508053004c357800d0062) (q (ReplayFast.packedGroup 3 0xc6634005800626440928915000e0014014892106f2091c19b83e5130a41644c4806f0e660c5c723825911ee2fcc7c140078006007a002ce9f000704940148003000e001408b8beb000600140038117006600245428b110006001c002811700661f3c3f180248013000c0028007022e00cc1f28a84800b05640048369000e04440028043007e1c8c392804c800b001c0058003000a0064513400b80120da40ac80390b6e04ea004c029140d001e00381250035001e0058009000e00a42ba8a8e8017001c0148003150900260038009000600a42bf8a848013010c00380291541001e0018007006615d42bf80350086) (ReplayFast.packedGroup 0 0xb8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42346 : (runProg 6 (evenMask 217) (s42346,get4 s42346 0) p42346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h56 h64 h75 h78 h84 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s42346 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z797 78),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1602 u127 127),Z5800,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2495,(R Z6564 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4260,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),Z5467,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1764,(R Z5992 u28 28),Z1764,Z1764⟩,⟨(R u84 Z2708 84),(R Z6842 u28 28),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u65 Z418 65),Z4775,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5575,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),Z6244,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z7695 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4892,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u75 Z1387 75),(R (R Z5689 u36 36) u117 117),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u44 Z2258 44),Z6416,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3750,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R (R Z5362 u36 36) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1642,(R (R Z5825 u56 56) u120 120),Z1642,Z1642⟩,⟨(R u121 Z2548 121),(R Z6602 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4396,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1021 84),(R (R Z5491 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1869 u99 99) u108 108),Z6030,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2837,Z6896,Z2837,Z2837⟩⟩,⟨⟨Z469,(R (R Z4810 u56 56) u120 120),Z469,Z469⟩,⟨(R (R Z1205 u20 20) u56 56),Z5608,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2061,Z6300,Z2061,Z2061⟩,⟨(R u126 Z3200 126),(R Z7760 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z685 78),(R Z5218 u117 117),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u84 Z1437 84),Z5717,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,(R (R Z5414 u117 117) u127 127),Z899,Z899⟩,⟨(R u65 Z1694 65),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u118 118),(R Z6650 u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z4464,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1073 u117 117),Z5513,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1919,Z6070,Z1919,Z1919⟩,⟨(R u121 Z2950 121),Z7036,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u75 Z522 75),(R Z4844 u36 36),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u121 Z1268 121),(R Z5637 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z6342,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩,⟨⟨(R u7 Z713 7),Z5260,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1496,Z5754,Z1496,Z1496⟩,⟨Z2402,Z6490,Z2402,Z2402⟩,Z3551⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3881,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z5440 u56 56) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1746,Z5954,Z1746,Z1746⟩,⟨Z2661,Z6706,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z343 7),(R Z4648 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u118 118),(R Z5547 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1957,Z6126,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7568 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u44 Z564 44),Z4868,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1337,(R Z5665 u36 36),Z1337,Z1337⟩,⟨Z2187,Z6378,Z2187,Z2187⟩,Z3359⟩,⟨⟨Z768,(R (R Z5282 u56 56) u120 120),Z768,Z768⟩,⟨Z1556,Z5781,Z1556,Z1556⟩,⟨Z2440,Z6526,Z2440,Z2440⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z801,Z5327,Z801,Z801⟩,⟨Z1606,Z5809,Z1606,Z1606⟩,⟨(R Z2503 u108 108),Z6572,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R Z268 u14 14),Z4288,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z1009 84),Z5473,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1788 u36 36),(R Z6002 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u54 Z2723 54),Z6883,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4779,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u71 Z1167 71),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z6256 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7736 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1423,(R Z5693 u36 36),Z1423,Z1423⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6424 u99 99),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),(R (R Z5379 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1652,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1652,Z1652⟩,⟨(R u54 Z2572 54),Z6620,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4409 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1032,Z5497,Z1032,Z1032⟩,⟨Z1879,Z6044,Z1879,Z1879⟩,⟨Z2843,(R Z6936 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z476,(R Z4822 u117 117),Z476,Z476⟩,⟨(R u84 Z1213 84),(R Z5616 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2074,(R Z6310 u28 28),Z2074,Z2074⟩,⟨(R u126 Z3206 126),(R Z7768 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z692 78),Z5224,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1443,(R Z5728 u117 117),Z1443,Z1443⟩,⟨Z2347,Z6462,Z2347,Z2347⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),Z5421,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1706 u99 99),(R Z5858 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2623,Z6664,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),(R Z4540 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,Z5519,Z1077,Z1077⟩,⟨(R Z1923 u117 117),Z6078,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),(R Z7413 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u75 Z529 75),(R (R Z4848 u36 36) u127 127),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u121 Z1276 121),(R Z5643 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6352,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨(R u7 Z725 7),(R Z5267 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1530 126),(R (R Z5758 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,Z6498,Z2413,Z2413⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3886,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z948 84),(R Z5447 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1752,Z5968,Z1752,Z1752⟩,⟨(R Z2665 u99 99),Z6713,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4696 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u118 118),Z5551,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1975 u118 118),Z6134,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3020 57),(R Z7589 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u75 Z577 75),(R (R Z4873 u56 56) u120 120),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨Z1341,(R Z5670 u36 36),Z1341,Z1341⟩,⟨(R u44 Z2194 44),Z6390,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3376⟩,⟨⟨(R Z780 u14 14),(R (R Z5289 u56 56) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1569,(R (R Z5786 u56 56) u120 120),Z1569,Z1569⟩,⟨(R Z2451 u127 127),(R Z6534 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R Z5348 u117 117),Z811,Z811⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5815 u56 56) u120 120) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6580,Z2507,Z2507⟩⟩,⟨⟨(R u78 Z287 78),Z4344,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1013 84),(R Z5480 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1856,Z6010,Z1856,Z1856⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6888,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z440,Z4790,Z440,Z440⟩,⟨(R u71 Z1174 71),(R Z5586 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨(R Z3120 u108 108),(R Z7743 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z644,(R (R (R Z4902 u56 56) u120 120) u127 127),Z644,Z644⟩,⟨(R u84 Z1428 84),(R (R (R Z5699 u36 36) u56 56) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2310,Z6432,Z2310,Z2310⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3789,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z873,(R (R Z5394 u56 56) u120 120),Z873,Z873⟩,⟨Z1656,(R Z5837 u127 127),Z1656,Z1656⟩,⟨(R Z2584 u58 58),(R Z6630 u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z4432,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1046,(R (R Z5505 u117 117) u127 127),Z1046,Z1046⟩,⟨Z1894,Z6052,Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6990,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z480,Z4832,Z480,Z480⟩,⟨(R u84 Z1225 84),(R Z5624 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2080 u120 120),Z6320,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7848,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z5237,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5735 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6470,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,(R Z5427 u117 117),Z908,Z908⟩,⟨(R Z1735 u36 36),(R Z5862 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2640,Z6672,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z335 7),Z4548,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1088,(R (R (R Z5529 u36 36) u56 56) u120 120),Z1088,Z1088⟩,⟨Z1928,Z6094,Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z7448 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z4858 u127 127),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨Z1288,(R (R Z5650 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u44 Z2140 44),Z6360,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3328⟩,⟨⟨(R u71 Z740 71),Z5271,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1539 126),(R (R Z5771 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2425,(R Z6506 u99 99),Z2425,Z2425⟩,Z3579⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4192,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z997 84),(R Z5452 u36 36),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1756,Z5976,Z1756,Z1756⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z6783 u28 28),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),Z5560,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z6152,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),(R Z7594 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z584,(R Z4879 u117 117),Z584,Z584⟩,⟨(R u75 Z1370 75),(R (R Z5676 u36 36) u117 117),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u44 Z2243 44),Z6400,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3384⟩,⟨⟨(R Z784 u14 14),Z5296,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1581,Z5790,Z1581,Z1581⟩,⟨(R u44 Z2459 44),(R (R Z6544 u28 28) u99 99),(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R Z5356 u36 36),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1638,(R (R Z5820 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z6594,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4369,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1017 84),(R (R Z5485 u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z6022,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6892,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z461 u14 14),Z4800,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1184,(R (R (R Z5595 u36 36) u56 56) u120 120),Z1184,Z1184⟩,⟨(R Z2054 u56 56),Z6292,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7752 u28 28) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z5205 u56 56) u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1432,Z5709,Z1432,Z1432⟩,⟨Z2332,Z6444,Z2332,Z2332⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R (R Z5400 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1663 1),(R Z5843 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u118 118),(R Z6642 u99 99),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4444,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1054,(R Z5509 u36 36),Z1054,Z1054⟩,⟨Z1899,(R Z6062 u28 28),Z1899,Z1899⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6995 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4840 u36 36),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u57 Z1242 57),(R (R Z5629 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z6328,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u78 Z703 78),(R Z5248 u36 36),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1485,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1485,Z1485⟩,⟨(R u126 Z2391 126),Z6482,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z5434,Z917,Z917⟩,⟨Z1740,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1740,Z1740⟩,⟨Z2648,Z6686,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z339 7),(R Z4636 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,(R Z5538 u117 117),Z1108,Z1108⟩,⟨(R u54 Z1940 54),Z6110,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2962 121),Z7510,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5659 u36 36) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2180,Z6368,Z2180,Z2180⟩,Z3352⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5275,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5776 u56 56) u120 120),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2429,Z6514,Z2429,Z2429⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z5458,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1760,Z5984,Z1760,Z1760⟩,⟨(R u84 Z2701 84),(R Z6808 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z386,(R (R (R Z4725 u56 56) u120 120) u127 127),Z386,Z386⟩,⟨(R u7 Z1145 7),Z5564,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),Z6166,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),(R Z7643 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z615,(R (R Z4886 u56 56) u120 120),Z615,Z615⟩,⟨(R u75 Z1377 75),(R Z5680 u36 36),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u44 Z2249 44),Z6408,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3390⟩,⟨⟨Z790,(R (R (R Z5307 u56 56) u117 117) u120 120),Z790,Z790⟩,⟨Z1590,Z5796,Z1590,Z1590⟩,⟨Z2482,(R Z6552 u28 28),Z2482,Z2482⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z798 78),Z5314,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1603 u127 127),(R (R Z5804 u56 56) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2500,(R Z6566 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4272,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),(R Z5469 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1779,Z5994,Z1779,Z1779⟩,⟨(R u84 Z2712 84),(R Z6843 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z421 65),Z4776,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R Z5577 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z6248,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),(R Z7696 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z625,(R Z4893 u127 127),Z625,Z625⟩,⟨Z1389,(R (R (R Z5690 u36 36) u56 56) u120 120),Z1389,Z1389⟩,⟨(R u44 Z2261 44),Z6418,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3752,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z5369 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1646,(R Z5828 u117 117),Z1646,Z1646⟩,⟨(R Z2556 u117 117),(R Z6604 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4405 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1022 84),(R Z5493 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1870 u108 108),Z6032,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2839,Z6898,Z2839,Z2839⟩⟩,⟨⟨Z470,(R Z4812 u127 127),Z470,Z470⟩,⟨(R (R Z1207 u20 20) u56 56),Z5610,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2067,Z6304,Z2067,Z2067⟩,⟨(R u126 Z3202 126),(R Z7762 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5219 u56 56) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1438 84),(R (R Z5722 u56 56) u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2344,(R Z6454 u28 28),Z2344,Z2344⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R (R Z5415 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1695 65),(R Z5852 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z6652 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),(R Z4467 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1074 u117 117),Z5514,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1920 u117 117),Z6072,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),(R Z7097 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u75 Z523 75),(R (R Z4845 u36 36) u117 117),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u121 Z1270 121),(R Z5639 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),Z6344,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319⟩,⟨⟨(R u7 Z714 7),Z5261,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1497,Z5755,Z1497,Z1497⟩,⟨Z2404,Z6492,Z2404,Z2404⟩,Z3563⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3882,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z943,Z5441,Z943,Z943⟩,⟨Z1749,Z5956,Z1749,Z1749⟩,⟨(R Z2662 u99 99),Z6708,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4683 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1125 u118 118),(R (R Z5548 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1963,Z6128,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u75 Z573 75),Z4869,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1338,(R Z5666 u36 36),Z1338,Z1338⟩,⟨(R Z2188 u108 108),Z6380,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3372⟩,⟨⟨Z775,Z5283,Z775,Z775⟩,⟨Z1557,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1557,Z1557⟩,⟨(R Z2448 u127 127),Z6528,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3692,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z802,(R Z5328 u36 36),Z802,Z802⟩,⟨Z1614,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1614,Z1614⟩,⟨Z2504,(R Z6574 u99 99),Z2504,Z2504⟩⟩,⟨⟨(R Z269 u14 14),Z4308,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z1010 84),Z5475,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1789 u36 36),(R Z6004 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u54 Z2729 54),Z6885,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z4781 u56 56) u120 120),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u71 Z1169 71),(R Z5582 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z6260,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3115,(R Z7739 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u78 Z631 78),(R Z4899 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1425 84),(R (R (R Z5695 u36 36) u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6426,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3446⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3757,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z856 65),Z5380,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1653,(R (R Z5834 u117 117) u127 127),Z1653,Z1653⟩,⟨(R u54 Z2573 54),Z6622,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z309 7),Z4416,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1034,(R (R Z5500 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1885,Z6046,Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6957,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4823 u56 56) u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1219 84),Z5618,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2077 u120 120),(R Z6312 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3209 126),Z7817,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z693 78),Z5227,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1447,(R Z5731 u127 127),Z1447,Z1447⟩,⟨(R u126 Z2377 126),Z6464,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),Z5422,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,(R (R Z5859 u117 117) u127 127),Z1712,Z1712⟩,⟨Z2632,Z6666,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4541 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R Z5520 u127 127),Z1079,Z1079⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z7444 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u75 Z535 75),Z4851,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u121 Z1277 121),(R (R Z5644 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6354,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3324⟩,⟨⟨(R u71 Z733 71),Z5268,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1533 126),Z5759,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2415,Z6500,Z2415,Z2415⟩,Z3572⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3997,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z950 84),(R Z5448 u36 36),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1753,Z5970,Z1753,Z1753⟩,⟨Z2666,Z6717,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),(R Z4707 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R (R Z5556 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z1976 u118 118),Z6138,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z7590 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u75 Z578 75),Z4874,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R Z1363 u28 28),(R (R Z5671 u36 36) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u75 Z2228 75),Z6392,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3378⟩,⟨⟨(R Z781 u14 14),(R Z5291 u127 127),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1574,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1574,Z1574⟩,⟨(R Z2452 u127 127),(R Z6536 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z5349 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1634,(R Z5816 u127 127),Z1634,Z1634⟩,⟨(R u57 Z2509 57),Z6582,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4355 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1014 84),Z5481,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1857,Z6012,Z1857,Z1857⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6889,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z443,Z4792,Z443,Z443⟩,⟨(R u71 Z1175 71),(R Z5588 u36 36),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2051 u36 36) u56 56),Z6276,(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨(R Z3121 u108 108),(R Z7746 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z651,(R Z5196 u36 36),Z651,Z651⟩,⟨(R u84 Z1429 84),(R (R (R (R Z5702 u36 36) u56 56) u117 117) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6438,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,Z5395,Z882,Z882⟩,⟨Z1657,(R Z5839 u117 117),Z1657,Z1657⟩,⟨Z2589,(R Z6632 u99 99),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z315 7),Z4437,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1047,(R (R Z5506 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1895,Z6056,Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6992 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z481,(R (R Z4835 u56 56) u120 120),Z481,Z481⟩,⟨(R Z1232 u120 120),Z5625,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2081 u120 120),(R Z6322 u99 99),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u78 Z700 78),(R Z5243 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5736,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6472,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,Z5429,Z909,Z909⟩,⟨(R Z1736 u36 36),(R (R (R Z5863 u56 56) u117 117) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2643,Z6680,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z336 7),Z4584,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u54 Z1089 54),(R (R Z5531 u36 36) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1931,Z6098,Z1931,Z1931⟩,⟨(R u121 Z2959 121),(R Z7451 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4859,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1296,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1296,Z1296⟩,⟨(R u44 Z2151 44),(R Z6362 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3333⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5272,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u126 Z1541 126),Z5772,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,(R Z6508 u99 99),Z2426,Z2426⟩,Z3589⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4197,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z998 84),(R (R Z5453 u36 36) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1757,Z5978,Z1757,Z1757⟩,⟨Z2694,Z6788,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z368 71),(R Z4716 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5561,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z6160,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R Z7595 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z589,(R (R Z4880 u56 56) u120 120),Z589,Z589⟩,⟨Z1372,(R (R (R Z5677 u36 36) u56 56) u120 120),Z1372,Z1372⟩,⟨(R u44 Z2245 44),Z6402,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3385⟩,⟨⟨(R u78 Z785 78),(R (R Z5300 u56 56) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1582,Z5791,Z1582,Z1582⟩,⟨(R u44 Z2461 44),(R Z6546 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R (R Z5359 u36 36) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1639,Z5821,Z1639,Z1639⟩,⟨(R u121 Z2541 121),Z6596,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z292,Z4372,Z292,Z292⟩,⟨(R u84 Z1018 84),(R Z5487 u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z6024,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6893,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R Z462 u14 14),Z4802,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1196,(R (R Z5597 u36 36) u127 127),Z1196,Z1196⟩,⟨(R (R Z2055 u36 36) u56 56),Z6294,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 Z3195 126),(R (R Z7753 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z682 78),Z5206,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1433,Z5710,Z1433,Z1433⟩,⟨Z2334,Z6446,Z2334,Z2334⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R (R Z5405 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1666 1),(R (R Z5844 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2608 u118 118),(R Z6644 u99 99),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4455 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1060,Z5510,Z1060,Z1060⟩,⟨Z1902,(R Z6064 u28 28),Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4841 u36 36),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1248 57),(R Z5631 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),Z6330,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z704 78),(R Z5253 u36 36),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1487,(R Z5748 u117 117),Z1487,Z1487⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6484,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z938 u20 20),Z5435,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1741,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1741,Z1741⟩,⟨Z2652,Z6688,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4640 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1110,(R (R Z5539 u56 56) u120 120),Z1110,Z1110⟩,⟨(R u54 Z1943 54),Z6114,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2963 121),Z7520,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,(R (R Z4865 u56 56) u120 120),Z557,Z557⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5660 u36 36) u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2183 u108 108),Z6370,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3353⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5276 u127 127),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5777,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2431,Z6516,Z2431,Z2431⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4243 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5460 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1761,Z5986,Z1761,Z1761⟩,⟨(R u84 Z2702 84),Z6818,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z387,Z4771,Z387,Z387⟩,⟨(R u7 Z1146 7),(R Z5565 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6168,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3047 121),(R Z7646 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z618,Z4887,Z618,Z618⟩,⟨(R u75 Z1379 75),(R Z5682 u36 36),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u44 Z2252 44),(R Z6410 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3412⟩,⟨⟨Z791,(R Z5308 u117 117),Z791,Z791⟩,⟨Z1591,Z5797,Z1591,Z1591⟩,⟨Z2488,(R Z6558 u28 28),Z2488,Z2488⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z799 78),(R Z5323 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1604 u127 127),Z5805,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2501 u108 108),(R Z6568 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4276,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z5470 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,Z5996,Z1782,Z1782⟩,⟨(R Z2713 u120 120),(R Z6846 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4777,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5578 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z6250,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3069 u127 127),(R (R Z7734 u28 28) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4895 u56 56) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1421,(R Z5691 u36 36),Z1421,Z1421⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6420,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5370 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1649,(R (R Z5829 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2560,Z6606,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),(R Z4407 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R Z5495 u117 117),Z1023,Z1023⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨Z2840,Z6899,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z472 78),Z4813,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5614 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2069,Z6306,Z2069,Z2069⟩,⟨(R u126 Z3203 126),(R Z7766 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z690 78),(R Z5221 u127 127),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1439,Z5723,Z1439,Z1439⟩,⟨Z2345,(R Z6456 u28 28),Z2345,Z2345⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),(R (R Z5854 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6654,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),(R Z4488 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1075 u117 117),(R Z5517 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1921 u117 117),(R Z6074 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2952 121),(R Z7132 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u75 Z525 75),(R (R (R Z4846 u36 36) u56 56) u120 120),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u121 Z1271 121),(R (R Z5640 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6348,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3320⟩,⟨⟨(R u7 Z719 7),(R (R Z5265 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1498,Z5756,Z1498,Z1498⟩,⟨Z2407,(R Z6494 u28 28),Z2407,Z2407⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3883,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z945 84),(R Z5443 u36 36),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1750,Z5958,Z1750,Z1750⟩,⟨(R Z2663 u99 99),Z6710,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4684 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u118 118),Z5549,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1971 u118 118),(R Z6130 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7587,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u75 Z574 75),Z4870,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1339,(R (R Z5668 u36 36) u117 117),Z1339,Z1339⟩,⟨Z2189,Z6382,Z2189,Z2189⟩,Z3373⟩,⟨⟨Z777,Z5286,Z777,Z777⟩,⟨Z1560,(R Z5784 u117 117),Z1560,Z1560⟩,⟨Z2449,Z6530,Z2449,Z2449⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3694,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z804,(R Z5336 u117 117),Z804,Z804⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5812 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u108 108),(R Z6576 u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z270,Z4316,Z270,Z270⟩,⟨(R u84 Z1011 84),(R Z5477 u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1790 u36 36),Z6006,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2735,Z6886,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),Z4782,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),(R (R Z5583 u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),Z6264,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3118 u108 108),(R Z7740 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4900 u117 117) u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1426,(R Z5696 u36 36),Z1426,Z1426⟩,⟨Z2295,Z6428,Z2295,Z2295⟩,Z3447⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨Z859,Z5383,Z859,Z859⟩,⟨Z1654,(R (R Z5835 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2576,Z6626,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z311 7),(R Z4420 u127 127),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1038,(R Z5502 u127 127),Z1038,Z1038⟩,⟨Z1888,Z6048,Z1888,Z1888⟩,⟨(R Z2850 u56 56),(R Z6961 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4825 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1220 84),Z5619,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2078,Z6316,Z2078,Z2078⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7832 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z695 78),(R Z5231 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1461,Z5732,Z1461,Z1461⟩,⟨(R u126 Z2380 126),(R Z6466 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z5423,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1730,(R (R Z5860 u56 56) u120 120),Z1730,Z1730⟩,⟨Z2634,Z6668,Z2634,Z2634⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4543 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u54 Z1080 54),(R Z5524 u36 36),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1925,Z6084,Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R (R Z7446 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u75 Z538 75),(R (R Z4856 u56 56) u120 120),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u121 Z1279 121),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2131,Z6356,Z2131,Z2131⟩,Z3325⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5269,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u126 Z1535 126),(R (R Z5765 u56 56) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2417,Z6502,Z2417,Z2417⟩,Z3574⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4004 u36 36),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z952 84),(R (R Z5450 u36 36) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1754,Z5972,Z1754,Z1754⟩,⟨Z2668,Z6719,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z5558 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z6142 u99 99),Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z7591 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 Z580 75),(R Z4875 u127 127),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5672 u36 36),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u75 Z2234 75),Z6394,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3380⟩,⟨⟨(R Z782 u14 14),(R Z5294 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1579,(R Z5788 u127 127),Z1579,Z1579⟩,⟨(R Z2453 u127 127),(R Z6538 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z5351 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1635,Z5817,Z1635,Z1635⟩,⟨(R u57 Z2512 57),Z6584,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z289,(R (R Z4360 u56 56) u120 120),Z289,Z289⟩,⟨(R u84 Z1015 84),Z5482,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1860,Z6018,Z1860,Z1860⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6890,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z454,(R (R Z4796 u56 56) u120 120),Z454,Z454⟩,⟨Z1177,(R Z5589 u36 36),Z1177,Z1177⟩,⟨(R Z2052 u36 36),Z6284,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3123 u108 108),(R (R Z7748 u28 28) u99 99),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u78 Z679 78),Z5197,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1430,(R (R (R Z5705 u36 36) u56 56) u120 120),Z1430,Z1430⟩,⟨(R (R Z2318 u46 46) u61 61),Z6440,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),Z5397,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1658,(R (R Z5840 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2596,(R Z6634 u99 99),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z316 7),Z4441,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1049,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1049,Z1049⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6993 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z482,(R Z4837 u127 127),Z482,Z482⟩,⟨Z1235,Z5626,Z1235,Z1235⟩,⟨(R Z2082 u120 120),(R Z6324 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z701 78),(R (R Z5244 u56 56) u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1475,(R (R Z5740 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u126 Z2388 126),Z6474,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z910,(R Z5431 u36 36),Z910,Z910⟩,⟨(R Z1738 u36 36),(R (R Z5866 u56 56) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2644,Z6682,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z337 7),Z4621,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,Z5534,Z1103,Z1103⟩,⟨(R u54 Z1934 54),Z6100,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2960 121),(R Z7452 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z4861,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5652 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6364 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3339⟩,⟨⟨(R u71 Z745 71),(R Z5273 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5773 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2427,Z6510,Z2427,Z2427⟩,Z3591⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4212,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z999 84),Z5456,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1758,Z5980,Z1758,Z1758⟩,⟨Z2695,Z6794,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4719 u117 117) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),(R Z5562 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6162,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),(R Z7596 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4882 u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u75 Z1373 75),(R Z5678 u36 36),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u44 Z2246 44),Z6404,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3386⟩,⟨⟨(R u78 Z787 78),Z5301,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1584,(R (R Z5793 u56 56) u120 120),Z1584,Z1584⟩,⟨Z2463,(R Z6548 u28 28),Z2463,Z2463⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5360 u36 36) u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R Z5822 u127 127),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6598,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4384,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1019 84),Z5488,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1867 u99 99),Z6026,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2825,(R Z6894 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R Z465 u14 14),Z4807,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1203 u20 20),Z5602,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2057,Z6296,Z2057,Z2057⟩,⟨(R u126 Z3198 126),(R Z7754 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z683 78),Z5208,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1434 84),(R (R Z5714 u56 56) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2336,Z6448,Z2336,Z2336⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z894 84),(R (R Z5409 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1672 1),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2610,(R Z6646 u99 99),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z321 71),(R Z4456 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,Z5511,Z1070,Z1070⟩,⟨Z1908,Z6066,Z1908,Z1908⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6999 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z486,(R Z4842 u36 36),Z486,Z486⟩,⟨(R u57 Z1253 57),Z5632,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2115 121),Z6332,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z705,(R (R Z5254 u36 36) u117 117),Z705,Z705⟩,⟨Z1490,(R (R Z5750 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6486,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z5436,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1743,(R (R Z5871 u117 117) u127 127),Z1743,Z1743⟩,⟨Z2657,Z6702,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z4644,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R Z5541 u127 127),Z1114,Z1114⟩,⟨Z1951,Z6118,Z1951,Z1951⟩,⟨(R u121 Z2964 121),(R Z7526 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4866,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1328,(R Z5661 u36 36),Z1328,Z1328⟩,⟨(R Z2185 u108 108),(R Z6374 u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3355⟩,⟨⟨(R u71 Z751 71),Z5277,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5778 u127 127),Z1553,Z1553⟩,⟨Z2432,Z6522,Z2432,Z2432⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4244 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5461 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1762,Z5988,Z1762,Z1762⟩,⟨Z2706,(R Z6839 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z392 1),(R Z4772 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5571 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6236,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3048 121),(R Z7650 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4888 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u75 Z1384 75),(R (R (R Z5684 u36 36) u56 56) u120 120),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u44 Z2254 44),(R Z6412 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3413⟩,⟨⟨(R u78 Z795 78),(R (R Z5309 u117 117) u127 127),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1600,(R Z5798 u117 117),Z1600,Z1600⟩,⟨Z2489,(R Z6560 u28 28),Z2489,Z2489⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z800 78),(R (R Z5324 u56 56) u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1605 u127 127),(R (R Z5808 u56 56) u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2502 u108 108),Z6570,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z247,Z4280,Z247,Z247⟩,⟨(R u84 Z1008 84),(R Z5472 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1787 u36 36),Z5998,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u54 Z2722 54),(R Z6847 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4778,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u71 Z1165 71),(R Z5580 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z6252,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7735 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z628 78),Z4896,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1422 84),(R (R Z5692 u36 36) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6422 u99 99),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3755,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5373,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1651,(R Z5831 u127 127),Z1651,Z1651⟩,⟨Z2564,Z6612,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z305 7),(R Z4408 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1025,(R (R Z5496 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1876,Z6042,Z1876,Z1876⟩,⟨Z2842,Z6900,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z473 78),Z4818,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1209 84),Z5615,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2071,Z6308,Z2071,Z2071⟩,⟨(R u126 Z3205 126),(R Z7767 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z691 78),Z5222,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u84 Z1440 84),Z5726,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2346,Z6460,Z2346,Z2346⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z5419 u36 36),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6656,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4504 u36 36) u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R (R Z5518 u56 56) u120 120),Z1076,Z1076⟩,⟨(R Z1922 u117 117),(R Z6076 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2953 121),(R Z7322 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u75 Z526 75),(R Z4847 u36 36),(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u121 Z1274 121),Z5641,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3321⟩,⟨⟨(R u7 Z720 7),Z5266,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1499,(R Z5757 u117 117),Z1499,Z1499⟩,⟨Z2409,(R Z6496 u28 28),Z2409,Z2409⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3885,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R Z5444 u36 36),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1751,Z5960,Z1751,Z1751⟩,⟨(R Z2664 u99 99),Z6712,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4692 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u118 118),(R Z5550 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1974 u118 118),(R Z6132 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3019 57),(R Z7588 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u75 Z575 75),Z4871,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1340,(R (R (R Z5669 u36 36) u56 56) u120 120),Z1340,Z1340⟩,⟨(R u44 Z2190 44),Z6384,(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3375⟩,⟨⟨(R Z779 u14 14),(R Z5288 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1566,(R (R Z5785 u117 117) u127 127),Z1566,Z1566⟩,⟨(R Z2450 u127 127),Z6532,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z809,Z5343,Z809,Z809⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5814 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u108 108),Z6578,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R Z271 u14 14),Z4332,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1012 84),(R (R Z5478 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1791,Z6008,Z1791,Z1791⟩,⟨(R Z2745 u61 61),Z6887,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4783 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2024 u99 99),(R Z6268 u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3119,(R Z7742 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4901 u56 56) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1427,(R (R Z5698 u36 36) u117 117),Z1427,Z1427⟩,⟨Z2308,Z6430,Z2308,Z2308⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,(R (R Z5387 u56 56) u120 120),Z864,Z864⟩,⟨Z1655,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1655,Z1655⟩,⟨(R u54 Z2579 54),Z6628,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4421 u36 36),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1044,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1044,Z1044⟩,⟨Z1893,Z6050,Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6980,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z479 78),Z4830,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1222,(R (R Z5622 u56 56) u120 120),Z1222,Z1222⟩,⟨(R Z2079 u120 120),Z6318,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3231,Z7842,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z696 78),(R Z5234 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5734 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R Z6468 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,Z5424,Z907,Z907⟩,⟨(R Z1734 u36 36),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2635,Z6670,Z2635,Z2635⟩⟩,⟨⟨Z334,(R (R Z4544 u56 56) u120 120),Z334,Z334⟩,⟨Z1082,(R Z5527 u36 36),Z1082,Z1082⟩,⟨(R u54 Z1927 54),Z6092,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2957 121),(R Z7447 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z4857,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u121 Z1280 121),(R (R Z5649 u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,Z3326⟩,⟨⟨(R u71 Z739 71),Z5270,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5768,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2423,Z6504,Z2423,Z2423⟩,Z3575⟩⟩,⟨⟨⟨Z185,Z4024,Z185,Z185⟩,⟨(R Z969 u67 67),(R (R (R Z5451 u36 36) u56 56) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6720,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5559,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z6148,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R Z7592 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z583,Z4876,Z583,Z583⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5673 u36 36),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6398,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3382⟩,⟨⟨Z783,(R (R Z5295 u56 56) u120 120),Z783,Z783⟩,⟨Z1580,Z5789,Z1580,Z1580⟩,⟨Z2454,(R (R Z6542 u28 28) u99 99),Z2454,Z2454⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3727,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z5353 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,(R Z5819 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4364,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1016 84),(R Z5484 u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1863,Z6020,Z1863,Z1863⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6891 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z456,Z4799,Z456,Z456⟩,⟨Z1182,(R Z5591 u36 36),Z1182,Z1182⟩,⟨(R (R Z2053 u36 36) u56 56),Z6288,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7749 u28 28) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z680 78),(R Z5204 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1431 84),(R (R (R (R Z5706 u36 36) u56 56) u120 120) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6442,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u20 20),(R Z5399 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨Z2602,(R Z6636 u99 99),Z2602,Z2602⟩⟩,⟨⟨(R u7 Z317 7),Z4443,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1051,(R Z5508 u127 127),Z1051,Z1051⟩,⟨Z1898,Z6060,Z1898,Z1898⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6994 u28 28) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4839 u36 36),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u57 Z1239 57),(R Z5628 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),Z6326,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u78 Z702 78),(R Z5247 u36 36),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1484,(R (R Z5744 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6476,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3545⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨Z915,Z5433,Z915,Z915⟩,⟨Z1739,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1739,Z1739⟩,⟨Z2646,Z6684,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z338 7),Z4632,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,Z5537,Z1105,Z1105⟩,⟨Z1937,Z6108,Z1937,Z1937⟩,⟨(R u121 Z2961 121),(R Z7491 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4862,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5653 u36 36),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,Z3351⟩,⟨⟨(R u71 Z746 71),(R (R Z5274 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1544 126),(R Z5775 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,Z6512,Z2428,Z2428⟩,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4221,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),Z5457,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1759,Z5982,Z1759,Z1759⟩,⟨(R u84 Z2696 84),Z6795,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4720 u117 117) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R (R Z5563 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6164,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7641,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z599,Z4883,Z599,Z599⟩,⟨(R u75 Z1375 75),(R (R Z5679 u36 36) u127 127),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u44 Z2248 44),Z6406,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3388⟩,⟨⟨(R u78 Z788 78),(R (R Z5304 u56 56) u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1585,Z5794,Z1585,Z1585⟩,⟨(R u44 Z2472 44),(R Z6550 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z5361 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,(R Z5824 u117 117),Z1641,Z1641⟩,⟨(R u121 Z2547 121),Z6600,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z4392,Z296,Z296⟩,⟨(R u84 Z1020 84),(R Z5490 u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z6028,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2836,Z6895,Z2836,Z2836⟩⟩,⟨⟨(R u78 Z467 78),(R Z4809 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5605 u56 56) u120 120),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2058,Z6298,Z2058,Z2058⟩,⟨(R u126 Z3199 126),(R Z7757 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z684 78),Z5214,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1435 84),Z5715,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2339,Z6450,Z2339,Z2339⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R (R (R Z5412 u56 56) u117 117) u120 120),Z897,Z897⟩,⟨(R u65 Z1692 65),(R (R Z5850 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u118 118),(R Z6648 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4460 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u117 117),Z5512,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1918 u117 117),Z6068,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2949 121),(R Z7000 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z490,(R Z4843 u36 36),Z490,Z490⟩,⟨(R u121 Z1265 121),(R (R Z5635 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z6340,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3317⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5255 u36 36) u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1495,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1495,Z1495⟩,⟨Z2401,Z6488,Z2401,Z2401⟩,Z3550⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R Z941 u20 20),(R Z5439 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1744,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1744,Z1744⟩,⟨(R Z2660 u99 99),Z6704,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4645 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1119,Z5543,Z1119,Z1119⟩,⟨Z1954,Z6120,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7529 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4867 u127 127),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1336,(R Z5663 u36 36),Z1336,Z1336⟩,⟨(R Z2186 u108 108),(R Z6376 u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3357⟩,⟨⟨Z758,Z5278,Z758,Z758⟩,⟨Z1554,(R (R Z5780 u56 56) u120 120),Z1554,Z1554⟩,⟨Z2434,Z6524,Z2434,Z2434⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),Z5465,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1763,(R Z5990 u28 28),Z1763,Z1763⟩,⟨(R u84 Z2707 84),(R (R Z6841 u28 28) u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4774,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u7 Z1149 7),(R Z5573 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),Z6240,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3058 121),(R Z7692 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4891 u56 56) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u75 Z1386 75),(R (R Z5686 u36 36) u127 127),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u44 Z2255 44),Z6414,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3415⟩,⟨⟨(R u78 Z796 78),(R (R Z5310 u56 56) u120 120),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1601 u127 127),(R (R Z5799 u56 56) u120 120),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2490,(R Z6562 u28 28),Z2490,Z2490⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42346 ok42346)
