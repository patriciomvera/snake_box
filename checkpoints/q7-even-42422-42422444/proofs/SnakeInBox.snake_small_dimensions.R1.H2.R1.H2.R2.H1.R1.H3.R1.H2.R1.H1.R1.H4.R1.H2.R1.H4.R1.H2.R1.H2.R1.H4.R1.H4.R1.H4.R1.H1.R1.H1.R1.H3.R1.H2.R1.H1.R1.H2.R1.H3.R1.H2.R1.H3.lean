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
private def s29247 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954868683447631936) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 9150449851752004452406) (lf 125906229436549) (lf 125906229436549)) (node (lf 581701) (lf 1130507969201946632) (lf 581701) (lf 581701)) (node (lf 69826572574823) (lf 101166478835754) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385041) (lf 774702706307989528) (lf 385041) (lf 385041)) (node (lf 97318390243469) (lf 981886980462428218) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 134702523744288) (lf 16040730831) (lf 16040730831)) (lf 1153058410315284664)) (node (node (lf 12147925125) (lf 9150593950447406153752) (lf 12147925125) (lf 12147925125)) (node (lf 9002857884217955877012) (lf 1008918474234003532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120967193) (lf 134703329247300) (lf 8120967193) (lf 8120967193)) (lf 3211569)) (node (node (lf 4228112411) (lf 1035922479812231212) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 8412724223781565628506) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 1044909887320539144) (lf 7181492323) (lf 7181492323)) (lf 3219847))) (node (node (node (lf 873787397950750852) (lf 1117004867103031372) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11208532105) (lf 963870382929657910) (lf 11208532105) (lf 11208532105)) (node (lf 663561) (lf 1103472078054785036) (lf 663561) (lf 663561)) (node (lf 62129856913457) (lf 909834889216999492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 927837191354318986) (lf 819738702179123224) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11879702699) (lf 918839884616663104) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1130507971080994852) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 69826438225983)) (node (node (lf 1677893641) (lf 810742498443296812) (lf 1677893641) (lf 1677893641)) (node (lf 136901614297269) (lf 8265105231896812109908) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853205) (lf 1130531062570352702) (lf 14832853205) (lf 14832853205)) (lf 3522875)) (node (node (lf 10625612834976808763408) (lf 918833287546896436) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028272) (lf 1117012562812010586) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 7453232280287582666764) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 819749693805658123))) (node (node (node (lf 73735) (lf 1117012563684425818) (lf 73735) (lf 73735)) (node (lf 15637815433) (lf 1035927976967716918) (lf 15637815433) (lf 15637815433)) (node (lf 120410416439491) (lf 1130488178797658132) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056371) (lf 882809985267433534) (lf 2056371) (lf 2056371))) (node (node (lf 10805715081) (lf 8486367048604578218008) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491191824) (lf 8412724209487914467392) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1744981) (lf 1130517866820010022) (lf 1744981) (lf 1744981)) (lf 3318163)) (node (node (lf 10404224882845061103626) (lf 8265060173910305767468) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9150449853405433594008) (lf 1026937270387376212) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364451359) (lf 1130517869235929162) (lf 69825364451359) (lf 69825364451359)) (lf 3293515)) (node (node (lf 123708011454609) (lf 981883683269722164) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595480224) (lf 125351842627684) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7047274597) (lf 999876089399001100) (lf 7047274597) (lf 7047274597)) (lf 837768496066019380))) (node (node (node (lf 1663115) (lf 7517061127) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 864793390553235514) (lf 102815948431523) (lf 102815948431523)) (node (lf 990906280989769868) (lf 1130494776270176282) (lf 990906280989769868) (lf 990906280989769868)) (lf 7986798647)) (node (node (lf 14161240211) (lf 9150539907251877609496) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 1116998269160849472) (lf 12550840499) (lf 12550840499)) (node (lf 8120885333) (lf 1130531061228175402) (lf 8120885333) (lf 8120885333)) (lf 3293467)) (node (node (lf 10403094669) (lf 8412697176895033917484) (lf 10403094669) (lf 10403094669)) (node (lf 1548475) (lf 981902374967394390) (lf 1548475) (lf 1548475)) (node (lf 53332689952801) (lf 882806691161735176) (lf 53332689952801) (lf 53332689952801)) (lf 3441003)) (node (node (lf 1351717) (lf 7896044233139708969014) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 1103458883646619656) (lf 117111747289283) (lf 117111747289283)) (node (lf 61030076604459) (lf 936849888300892192) (lf 61030076604459) (lf 61030076604459)) (lf 100064014286859)))) (node (node (node (node (lf 548899) (lf 105560230330379) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 918834387058524214) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094343) (lf 137997836664840) (lf 7047094343) (lf 7047094343)) (node (lf 69826438324303) (lf 882806693846089776) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647215) (lf 7527082313574408159256) (lf 647215) (lf 647215)) (node (lf 846773498580074636) (lf 1008908579568877626) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1071978771065200842) (lf 1130514567882424352) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2056379)) (node (node (lf 14429659283) (lf 1026904285441196056) (lf 14429659283) (lf 14429659283)) (node (lf 1396180759832092722) (lf 1026932872340865100) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1558297154224275482) (lf 138002266783818) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375413)) (node (node (lf 1319071) (lf 1116987273641803820) (lf 1319071) (lf 1319071)) (node (lf 106115691372719) (lf 1008926171754922074) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 828743704692031500) (lf 15504007363) (lf 15504007363)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 116555346771979) (lf 1409392645) (lf 1409392645)) (node (lf 15637815463) (lf 8412697182392592056374) (lf 15637815463) (lf 15637815463)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 1666396739890462770) (lf 1071964475802632260) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 7527109335172172431384) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 954868681635692608) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 1130525563267301412) (lf 6107603027) (lf 6107603027)) (lf 1720444884026638398)) (node (node (lf 12416393365) (lf 8043600165833586163756) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 9150548947436481200212) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 1130517868833275972) (lf 15101305037) (lf 15101305037)) (lf 3350935)) (node (node (lf 10805829785) (lf 954862084565925940) (lf 10805829785) (lf 10805829785)) (node (lf 106115691421857) (lf 9150612004428334268512) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029942616103) (lf 7453250294686092181516) (lf 61029942616103) (lf 61029942616103)) (lf 918828891312324652))) (node (node (node (lf 9739988966106397196292) (lf 123152416636939) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936280432230536) (lf 1116992771199942710) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 981896882577490058) (lf 1103478675661520916) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 1071961172301365310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027071633) (lf 864774699795087384) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 1008911878103760960) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364932) (lf 1103512761730449446) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3178765)) (node (node (lf 12550660251) (lf 9150503889449974857772) (lf 12550660251) (lf 12550660251)) (node (lf 1414164371814563866) (lf 1035944469642133588) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195735) (lf 1130525566220091472) (lf 123710025195735) (lf 123710025195735)) (lf 3424599)) (node (node (lf 2885984291) (lf 1008905281033994292) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 125352782200932) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642341) (lf 8781559983183671934988) (lf 66528037642341) (lf 66528037642341)) (lf 98963563118603))) (node (node (node (lf 81000834017446539126980612) (lf 8456585227) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 918836585679126586) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465227) (lf 1130507970409906202) (lf 5436465227) (lf 5436465227)) (lf 16712130743)) (node (node (lf 46732801155093) (lf 8412679151501408124952) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388643) (lf 8043744298613848326220) (lf 12282388643) (lf 12282388643)) (node (lf 6510272537) (lf 1130507971886301232) (lf 6510272537) (lf 6510272537)) (lf 3195173)) (node (node (lf 14832378005) (lf 9150566939844758159404) (lf 14832378005) (lf 14832378005)) (node (lf 12685058221) (lf 9150593984532266614870) (lf 12685058221) (lf 12685058221)) (node (lf 123710025113761) (lf 999900281473581064) (lf 123710025113761) (lf 123710025113761)) (lf 3482023)) (node (node (lf 12148056227) (lf 8486340043499488362550) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 1103469878763061256) (lf 117111747289221) (lf 117111747289221)) (node (lf 876621) (lf 936849888569327652) (lf 876621) (lf 876621)) (lf 954865384912748602)))) (node (node (node (node (lf 1335429) (lf 105561572507659) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 8412670160794827784246) (lf 12282290339) (lf 12282290339)) (node (lf 7047012361) (lf 1130517864806744072) (lf 7047012361) (lf 7047012361)) (node (lf 110621361578709332299202606) (lf 882809992917844030) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433745) (lf 810731503327019032) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 1035930176393625658) (lf 4228259887) (lf 4228259887)) (node (lf 7583965261) (lf 1130534359092019232) (lf 7583965261) (lf 7583965261)) (lf 2105589)) (node (node (lf 100066162573458) (lf 1035911484695953432) (lf 100066162573458) (lf 100066162573458)) (node (lf 12416639143) (lf 1035940071998275660) (lf 12416639143) (lf 12416639143)) (node (lf 122610245066907) (lf 134705745166440) (lf 122610245066907) (lf 122610245066907)) (lf 3506485)) (node (node (lf 12819095707) (lf 8486322028001467220020) (lf 12819095707) (lf 12819095707)) (node (lf 7084410014100092207262) (lf 1026940570264436826) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7047258149) (lf 828747003226963980) (lf 7047258149) (lf 7047258149)) (lf 774702701744422923))) (node (node (node (lf 11074084997) (lf 117654858416139) (lf 11074084997) (lf 11074084997)) (node (lf 12416589989) (lf 8412724203990356328502) (lf 12416589989) (lf 12416589989)) (node (lf 58829979607107) (lf 1130507969470382092) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 127555697705030) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 837753101091291160) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 8265105220901695832128) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1130500274633703462) (lf 14295916739) (lf 14295916739)) (lf 141303889002688)) (node (node (lf 88520954912905) (lf 7527109346167288709164) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288703129) (lf 8486484175180238897236) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810637) (lf 138002265882694) (lf 1810637) (lf 1810637)) (lf 3522881)) (node (node (lf 123705863954585) (lf 8265105214304626065460) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 1035951068054077536) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 855785093665898508) (lf 131407277777063) (lf 131407277777063)) (lf 981879282806915083))) (node (node (node (lf 1138699) (lf 125353654567012) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 7527136375461634375738) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 1103489670777962516) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007221) (lf 1044942872669372484) (lf 2007221) (lf 2007221))) (node (node (lf 1220755) (lf 8486421091800106762264) (lf 1220755) (lf 1220755)) (node (lf 12953460881) (lf 9150611986836148224064) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653250196) (lf 138001058709546) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3162383)) (node (node (lf 14698373275) (lf 954857686519414828) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 1117009263874359380) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025162911) (lf 1130531064717836382) (lf 123710025162911) (lf 123710025162911)) (lf 3211615)) (node (node (lf 12013838499) (lf 1035926877456089140) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 126452293779558) (lf 15235326147) (lf 15235326147)) (node (lf 136904835916005) (lf 1071957876316946452) (lf 136904835916005) (lf 136904835916005)) (lf 918834388870463542))) (node (node (node (lf 112711552868493) (lf 8456634379) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 9150539925943575281722) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1130517866014703642) (lf 5302214727) (lf 5302214727)) (lf 2039929)) (node (node (lf 117108257235091) (lf 963853891597418520) (lf 117108257235091) (lf 117108257235091)) (node (lf 6863008549520194945170) (lf 963882477960216652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 794709) (lf 1130514568956166192) (lf 794709) (lf 794709)) (lf 3309863)) (node (node (lf 990895282853200020) (lf 1008900882047959084) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 35738356244535) (lf 9150611998930776129622) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564942032) (lf 855758700689211400) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506547)) (node (node (lf 12148121765) (lf 7822284278442500816950) (lf 12148121765) (lf 12148121765)) (node (lf 954875284410613892) (lf 1103473177297993736) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 925741) (lf 882806693175001126) (lf 925741) (lf 925741)) (lf 102261695397895)))) (node (node (node (node (lf 1597579) (lf 112159515033676) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 9150539923744552026166) (lf 15503646887) (lf 15503646887)) (node (lf 860229) (lf 1130531058946473992) (lf 860229) (lf 860229)) (node (lf 131407076245678) (lf 999903583229689918) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 7084369463003828371480) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 102263037968442) (lf 7449468971) (lf 7449468971)) (node (lf 101553901350691461298487312) (lf 1103478676735262756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2007229)) (node (node (lf 117659959279762) (lf 83571340296216) (lf 117659959279762) (lf 117659959279762)) (node (lf 9076653869361651925158) (lf 112158642618444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 138001460543550) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3359035)) (node (node (lf 14966841503) (lf 864790091615698996) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 119854284488794) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108474179749) (lf 8781343810401557757964) (lf 128108474179749) (lf 128108474179749)) (lf 83569997447179))) (node (node (node (lf 13221601413) (lf 1035947770391609434) (lf 13221601413) (lf 13221601413)) (node (lf 15637880997) (lf 1008906380545622070) (lf 15637880997) (lf 15637880997)) (node (lf 99740291233317385788735498) (lf 1130517865075179532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 1044949475108126800) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 7896071238244798824472) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 963875881829974080) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134419) (lf 1130511269750145062) (lf 14430134419) (lf 14430134419)) (lf 3227907)) (node (node (lf 828750302635262088) (lf 837764096207568940) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526425) (lf 1008922871877861460) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 134705744511046) (lf 69825498701911) (lf 69825498701911)) (lf 3457353)) (node (node (lf 12953329809) (lf 963869284760207412) (lf 12953329809) (lf 12953329809)) (node (lf 141300197630113) (lf 1035953265735155812) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846502) (lf 1071957875780075532) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94567329038380))) (node (node (node (lf 614411) (lf 125352782102539) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8265006138411358617658) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1130531059751780372) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 1071971067906097222) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269907) (lf 8265096191712208519192) (lf 1269907) (lf 1269907)) (node (lf 3959857203) (lf 1035933475868033088) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248672326) (lf 1130514568553513002) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293455)) (node (node (lf 10805797013) (lf 8486466138791496826924) (lf 10805797013) (lf 10805797013)) (node (lf 9224227823600260169882) (lf 1117009264277127252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1008928926440472734) (lf 5460866824533992112136) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342687)) (node (node (lf 15235080355) (lf 98964503085108) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 136347495825514) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 828753601639006240) (lf 136355080093924) (lf 136355080093924)) (lf 100062672109579))) (node (node (node (lf 13758734477) (lf 8043555118842196099096) (lf 13758734477) (lf 13758734477)) (node (lf 3288703013) (lf 963872583295090746) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 1130493677161185312) (lf 7449731143) (lf 7449731143)) (lf 136905775456441)) (node (node (lf 12147957909) (lf 981868289167409176) (lf 12147957909) (lf 12147957909)) (node (lf 169328347742228) (lf 981896876067078220) (lf 169328347742228) (lf 169328347742228)) (node (lf 696345) (lf 1130531061630828592) (lf 696345) (lf 696345)) (lf 3260715)) (node (node (lf 1302559) (lf 1026915280557473836) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1117010363385987158) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564843680) (lf 8191237149027105013768) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424633)) (node (node (lf 15369412773) (lf 8412580088802280210486) (lf 15369412773) (lf 15369412773)) (node (lf 6912860231) (lf 1130500272620437512) (lf 6912860231) (lf 6912860231)) (node (lf 1957999) (lf 999900283486847014) (lf 1957999) (lf 1957999)) (lf 1116994971498381370))))) (node (node (node (node (node (lf 548869) (lf 963875879145439243) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 7822338321638029361206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047012421) (lf 1103489669972656136) (lf 7047012421) (lf 7047012421)) (node (lf 69826572574799) (lf 936849888971980842) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 647185) (lf 9150359763266782461976) (lf 647185) (lf 647185)) (node (lf 846773498580123812) (lf 981886980865081402) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972619) (lf 138001058627616) (lf 14966972619) (lf 14966972619)) (lf 1121531563521933496)) (node (node (lf 14295408773) (lf 1008889887871205400) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424645268) (lf 9150593979034708475980) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 991257) (lf 16443179078) (lf 991257) (lf 991257)) (lf 3244337)) (node (node (lf 6375596059) (lf 9150620983040286703660) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 8486511200076538052698) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504023779) (lf 8191291192222633558024) (lf 15504023779) (lf 15504023779)) (lf 3416479))) (node (node (node (lf 872488965) (lf 112158642372619) (lf 872488965) (lf 872488965)) (node (lf 15637733541) (lf 963870383332311094) (lf 15637733541) (lf 15637733541)) (node (lf 7047094281) (lf 1130493675819008012) (lf 7047094281) (lf 7047094281)) (node (lf 62129856716849) (lf 936856486981271620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 819738702581776408) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 918839885556187200) (lf 11879702695) (lf 11879702695)) (node (lf 114912791199888) (lf 134701180829732) (lf 114912791199888) (lf 114912791199888)) (lf 1720444884563640414)) (node (node (lf 2214797321) (lf 9150395803058917769260) (lf 2214797321) (lf 2214797321)) (node (lf 12953526455) (lf 8412679184486756958292) (lf 12953526455) (lf 12953526455)) (node (lf 14832853197) (lf 1130534361105285182) (lf 14832853197) (lf 14832853197)) (lf 3211583)) (node (node (lf 10625756950164884619280) (lf 7896161325630509187124) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 175926223028256) (lf 8486529217773582450784) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099005867796758692) (lf 8191102043237306908684) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 837764092583575559))) (node (node (node (lf 319495) (lf 119855223881735) (lf 319495) (lf 319495)) (node (lf 15637880969) (lf 1035927977370370102) (lf 15637880969) (lf 15637880969)) (node (lf 8043708269824413548682) (lf 1103469879568367636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 7674728344649111994430) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 864774698452910104) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 8486511185782886891584) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704818709) (lf 1130525563401519142) (lf 5704818709) (lf 5704818709)) (lf 3449251)) (node (node (lf 10404368998033136959498) (lf 8412634126500250615852) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638576050203) (lf 1026937270790029396) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 1130525565817438282) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342667)) (node (node (lf 8265006124671624741008) (lf 1008905279691817012) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933327044768) (lf 1117018059967381604) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 66528037642343) (lf 7674755338759085572108) (lf 66528037642343) (lf 66528037642343)) (lf 918833289358835764))) (node (node (node (lf 1155085) (lf 7517061131) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 9150449853951027707962) (lf 102816082649251) (lf 102816082649251)) (node (lf 990904631520952460) (lf 1130496975293464602) (lf 990904631520952460) (lf 990904631520952460)) (lf 7986667575)) (node (node (lf 1220629) (lf 954846692342661144) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 954875278302806092) (lf 12148170915) (lf 12148170915)) (node (lf 5839167513) (lf 1130534359763107882) (lf 5839167513) (lf 5839167513)) (lf 3326235)) (node (node (lf 12684845205) (lf 8486484153190006341676) (lf 12684845205) (lf 12684845205)) (node (lf 12953559221) (lf 8412724221582542372950) (lf 12953559221) (lf 12953559221)) (node (lf 6510223393) (lf 101164197134344) (lf 6510223393) (lf 6510223393)) (lf 3244399)) (node (node (lf 55528894341157) (lf 8043618185729653817398) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 1130480481410842632) (lf 125907840311491) (lf 125907840311491)) (node (lf 13355938164155175485482) (lf 1044936279357980704) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 864793387331960839)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562445267008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 918834387998048310) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436399625) (lf 1103492968507588616) (lf 5436399625) (lf 5436399625)) (node (lf 69826438324271) (lf 101166881488944) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 81605370723245044590002182) (lf 7822230218754297856024) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 1026922976736215098) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1130517866417356832) (lf 1712209) (lf 1712209)) (lf 2105595)) (node (node (lf 14429905049) (lf 9150611964845915668504) (lf 14429905049) (lf 14429905049)) (node (lf 12416639155) (lf 1026932872743518284) (lf 12416639155) (lf 12416639155)) (node (lf 1558297154224209946) (lf 134704134553680) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3391797)) (node (node (lf 12819112095) (lf 94566456573996) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372703) (lf 1026940568922259546) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 666609715362562060) (lf 15504007331) (lf 15504007331)) (lf 3441023))) (node (node (node (lf 2483134469) (lf 116555749425163) (lf 2483134469) (lf 2483134469)) (node (lf 12416508041) (lf 981884781439172662) (lf 12416508041) (lf 12416508041)) (node (lf 50032947060803) (lf 1103478675124649996) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 111063023042630) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 8043618169236979400728) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 9150539929242110165056) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1103509463061299236) (lf 6107619411) (lf 6107619411)) (lf 17249018081)) (node (node (lf 10805780617) (lf 819749697295401004) (lf 10805780617) (lf 10805780617)) (node (lf 16711622839) (lf 963886876946251860) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 1130525565414785092) (lf 1843421) (lf 1843421)) (lf 3375425)) (node (node (lf 12953329823) (lf 9150539922645040398388) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389105) (lf 1026943868799320160) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 7674611223571009454092) (lf 57731273252903) (lf 57731273252903)) (lf 954857684640038923))) (node (node (node (lf 10268778629) (lf 123152819290123) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432214152) (lf 100064014712886) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 981897982089117834) (lf 1130500273425743892) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 8560199081786545356862) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 7896125281440327368728) (lf 14027202705) (lf 14027202705)) (node (lf 12953460909) (lf 8486529200181396406336) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364884) (lf 1130534359494672422) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195149)) (node (node (lf 14698143899) (lf 918828890439909420) (lf 14698143899) (lf 14698143899)) (node (lf 1414162721943142426) (lf 1035944470044786772) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 1103509466014089296) (lf 123710025195727) (lf 123710025195727)) (lf 3391835)) (node (node (lf 2886000675) (lf 1026919678201331764) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1117018060370149476) (lf 5033746499) (lf 5033746499)) (node (lf 7584161893) (lf 8781650055176219508748) (lf 7584161893) (lf 7584161893)) (lf 1116991672963498036))) (node (node (node (lf 9887797121270329483274) (lf 9329164394) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 837765199679471754) (lf 918836586081779770) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465223) (lf 1130511268944838682) (lf 5436465223) (lf 5436465223)) (lf 16577781975)) (node (node (lf 10182981044251920580612) (lf 963853890255241240) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388627) (lf 8412679180088710447180) (lf 12282388627) (lf 12282388627)) (node (lf 991319) (lf 1130511270421233712) (lf 991319) (lf 991319)) (lf 3162407)) (node (node (lf 12684796045) (lf 981879285223211052) (lf 12684796045) (lf 12684796045)) (node (lf 1548469) (lf 8486529212276024311894) (lf 1548469) (lf 1548469)) (node (lf 141302345490593) (lf 1044936277747367944) (lf 141302345490593) (lf 141302345490593)) (lf 3359091)) (node (node (lf 15369281699) (lf 837769593363054646) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 1130491476527284232) (lf 125907840311429) (lf 125907840311429)) (node (lf 876589) (lf 828755801064947750) (lf 876589) (lf 876589)) (lf 963872580610506763)))) (node (node (node (node (lf 1597573) (lf 1008918473160097803) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 8486457137089800208438) (lf 15503515811) (lf 15503515811)) (node (lf 663621) (lf 1103503963624030216) (lf 663621) (lf 663621)) (node (lf 16040902862) (lf 104465953243198) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695889) (lf 9150395792063801491480) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 1035930177333149754) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 1130494776941264932) (lf 62128917192781) (lf 62128917192781)) (lf 2105565)) (node (node (lf 117658348617874) (lf 1035911485635477528) (lf 117658348617874) (lf 117658348617874)) (node (lf 12819292339) (lf 9150621000632472748108) (lf 12819292339) (lf 12819292339)) (node (lf 122610245001371) (lf 138004280049768) (lf 122610245001371) (lf 122610245001371)) (lf 3359031)) (node (node (lf 14966579355) (lf 819754095341912116) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327662) (lf 1035947768177016922) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 57731139018789) (lf 7010456379322219577356) (lf 57731139018789) (lf 57731139018789)) (lf 918817891967762443))) (node (node (node (lf 13221568645) (lf 117655261069323) (lf 13221568645) (lf 13221568645)) (node (lf 11879620745) (lf 8486511180285328752694) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 134699570216972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 130854232637510) (lf 2007219) (lf 2007219))) (node (node (lf 3288604689) (lf 837753102030815256) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 963875880487796800) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 134702523793446) (lf 14295916691) (lf 14295916691)) (lf 3187075)) (node (node (lf 101715631349909) (lf 8043618180232095678508) (lf 101715631349909) (lf 101715631349909)) (node (lf 136902151184565) (lf 981901274516242516) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 134704133701702) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10805780625) (lf 8412679166894570913844) (lf 10805780625) (lf 10805780625)) (node (lf 141300197744801) (lf 123152819372128) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365787996386) (lf 101164465569804) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 94565113888779))) (node (node (node (lf 106507) (lf 125351842578443) (lf 106507) (lf 106507)) (node (lf 32438747488291) (lf 7822284280641524072506) (lf 32438747488291) (lf 32438747488291)) (node (lf 5167996941) (lf 134700107087892) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 8191291225207982391364) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 918817893981454360) (lf 10403094675) (lf 10403094675)) (node (lf 864788446912544912) (lf 1026926276613275712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 1130507971483648042) (lf 1761367) (lf 1761367)) (lf 3211535)) (node (node (lf 120409073901723) (lf 9150539918246993887276) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 116556689129556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708973774) (lf 1130534363252768862) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277151)) (node (node (lf 15235063971) (lf 1035926877858742324) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1117019159479058534) (lf 14161633475) (lf 14161633475)) (node (lf 15638257893) (lf 828753601236353050) (lf 15638257893) (lf 15638257893)) (lf 954863182198259723))) (node (node (node (lf 11610988677) (lf 6641602569237720039448) (lf 11610988677) (lf 11610988677)) (node (lf 3288703019) (lf 954865384040333370) (lf 3288703019) (lf 3288703019)) (node (lf 6375989323) (lf 1130525562596212762) (lf 6375989323) (lf 6375989323)) (lf 206716307161192)) (node (node (lf 12147925139) (lf 8265123213309972791320) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 963882478899740748) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 1130517867491098672) (lf 8120967253) (lf 8120967253)) (lf 3162411)) (node (node (lf 990895282853200012) (lf 9150593961442522431532) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 35738356244511) (lf 1026938371241181270) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714698912) (lf 7674701293364533772296) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3252619)) (node (node (lf 11611185285) (lf 7896071254737473241142) (lf 11611185285) (lf 11611185285)) (node (lf 1026932878448541828) (lf 1130494775062216712) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827469) (lf 101166210400294) (lf 827469) (lf 827469)) (lf 102261695397899)))) (node (node (node (node (lf 1335443) (lf 112157702848519) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652258) (lf 954863185017077814) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 565257) (lf 1130534357481406472) (lf 565257) (lf 565257)) (node (lf 131407076245678) (lf 1044939579503476798) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 7527091320773662916632) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 102263038017594) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 1130500274499485732) (lf 123709085573325) (lf 123709085573325)) (lf 1810621)) (node (node (lf 1253401) (lf 1116976278525575192) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 1117004865827897420) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029609626) (lf 1130514569895690302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391803)) (node (node (lf 1318945) (lf 864790092018352180) (lf 1318945) (lf 1318945)) (node (lf 860289795624386718) (lf 119855224012890) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1099005867797004484) (lf 6272613637970259607564) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 83570400100363))) (node (node (node (lf 11074183301) (lf 119853881704459) (lf 11074183301) (lf 11074183301)) (node (lf 15637717129) (lf 1026920777712959542) (lf 15637717129) (lf 15637717129)) (node (lf 113813212455107) (lf 1130525561656688652) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 1071971072872398928) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 8043645190834743672856) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 8265123235300205346880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 134701315047462) (lf 14698569923) (lf 14698569923)) (lf 3252619)) (node (node (lf 1269787) (lf 837764097147093036) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 1008922872280514644) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 138004279394374) (lf 69825498701903) (lf 69825498701903)) (lf 3490121)) (node (node (lf 15100813457) (lf 8265123228703135580212) (lf 15100813457) (lf 15100813457)) (node (lf 7121298999747529801888) (lf 1035953266137808996) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1908841) (lf 7453340366678639755276) (lf 1908841) (lf 1908841)) (lf 1116987273641295883))) (node (node (node (lf 1155211) (lf 126450951569419) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 8412580091001303466042) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510062301381) (lf 1130534358286712852) (lf 121510062301381) (lf 121510062301381)) (lf 8523800679)) (node (node (lf 1466515) (lf 8412670144302153367576) (lf 1466515) (lf 1466515)) (node (lf 3959873587) (lf 105560633327680) (lf 3959873587) (lf 3959873587)) (node (lf 135254830145746) (lf 1130517867088445482) (lf 135254830145746) (lf 135254830145746)) (lf 3227925)) (node (node (lf 10805797005) (lf 963864885774172204) (lf 10805797005) (lf 10805797005)) (node (lf 12953559227) (lf 8265123247394833252438) (lf 12953559227) (lf 12953559227)) (node (lf 1004422578034032798) (lf 828747002958528520) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3514795)) (node (node (lf 12013887651) (lf 1116991671688364084) (lf 12013887651) (lf 12013887651)) (node (lf 5704884293) (lf 8456634474) (lf 5704884293) (lf 5704884293)) (node (lf 7449960523) (lf 855785095008075808) (lf 7449960523) (lf 7449960523)) (lf 100063074762763))) (node (node (node (lf 7527046280383705464964) (lf 8412490000317058220056) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 8265123232001670463546) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1130494776672829472) (lf 7449862223) (lf 7449862223)) (lf 141303956185273)) (node (node (lf 14295441557) (lf 981868290106933272) (lf 14295441557) (lf 14295441557)) (node (lf 101716973625493) (lf 9150566957436944203852) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120868889) (lf 1130534360165761072) (lf 8120868889) (lf 8120868889)) (lf 3309867)) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705567) (lf 117656200757334) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214430625952) (lf 8560172030501967134728) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3449251)) (node (node (lf 15369281669) (lf 8486367065097252634678) (lf 15369281669) (lf 15369281669)) (node (lf 6912925767) (lf 134702523547656) (lf 6912925767) (lf 6912925767)) (node (lf 62129856929895) (lf 1044936279760633894) (lf 62129856929895) (lf 62129856929895)) (lf 102263037575179))))) (node (node (node (node (node (lf 286739) (lf 981890277923356679) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 8043699250522946633782) (lf 1368103) (lf 1368103)) (node (lf 4765294601) (lf 1130511267736879112) (lf 4765294601) (lf 4765294601)) (node (lf 69826438324327) (lf 855777392386883626) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 774702707247513624) (lf 385055) (lf 385055)) (node (lf 846773498580123788) (lf 9150566947541339553850) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 1130507970812559392) (lf 16040714443) (lf 16040714443)) (lf 1153058410180968632)) (node (node (lf 14295670933) (lf 8486529178191163850776) (lf 14295670933) (lf 14295670933)) (node (lf 1499191) (lf 1008918475173527628) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 16845832262) (lf 1794139) (lf 1794139)) (lf 3260721)) (node (node (lf 6375858207) (lf 1035922480751755308) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 1008926170412744794) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 8560226073697495678984) (lf 15369789635) (lf 15369789635)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 963886874261880843) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 963870384271835190) (lf 12416589991) (lf 12416589991)) (node (lf 860169) (lf 1130494775330652172) (lf 860169) (lf 860169)) (node (lf 62129454063665) (lf 999906881764573252) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1140957193) (lf 819738703521300504) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 7896161332227578953792) (lf 12819243183) (lf 12819243183)) (node (lf 123159329751184) (lf 137999715713060) (lf 123159329751184) (lf 123159329751184)) (lf 1720444884563640382)) (node (node (lf 10805780629) (lf 7822239236948668891180) (lf 10805780629) (lf 10805780629)) (node (lf 106115288719513) (lf 963886875604074580) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810651) (lf 134703328313412) (lf 1810651) (lf 1810651)) (lf 3244351)) (node (node (lf 10625756967207516225552) (lf 8265096207105371308084) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926222913568) (lf 1026943867457142880) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 828755799320117260) (lf 1892455) (lf 1892455)) (lf 837764092583575563))) (node (node (node (lf 581639) (lf 119855223881739) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 1035927978309894198) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 927853687049044106) (lf 1103472078591655956) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 909831583300108350) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 864774698855563288) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 1008911876761583680) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 1103509463195516966) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761)) (node (node (lf 10404369013426501148682) (lf 918828889097732140) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1414164371814629418) (lf 9150611997831264501844) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 1130531063375659082) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178833)) (node (node (lf 1335331) (lf 1008905280094470196) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 125352782151780) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7584161895) (lf 8191264172823892541452) (lf 7584161895) (lf 7584161895)) (lf 954862086377865268))) (node (node (node (lf 9887652990688889487364) (lf 9329049706) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 783720904639398026) (lf 864793391492759610) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989720716) (lf 1130500273828397082) (lf 990906280989720716) (lf 990906280989720716)) (lf 16712130791)) (node (node (lf 29138736029715) (lf 8043744270026546003992) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 954875278705459276) (lf 12148170899) (lf 12148170899)) (node (lf 794711) (lf 134702523875376) (lf 794711) (lf 794711)) (lf 3178785)) (node (node (lf 10805747853) (lf 981879283881033772) (lf 10805747853) (lf 10805747853)) (node (lf 12953559213) (lf 1008923971389489238) (lf 12953559213) (lf 12953559213)) (node (lf 123710025212113) (lf 909828288926007304) (lf 123710025212113) (lf 123710025212113)) (lf 3285391)) (node (node (lf 10773348923200854310916) (lf 8264979114614571089974) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125908377182403) (lf 1130484879457419272) (lf 125908377182403) (lf 125908377182403)) (node (lf 925803) (lf 828753601907441700) (lf 925803) (lf 925803)) (lf 864793392365174842)))) (node (node (node (node (lf 1138821) (lf 105560632983563) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 7896161326730020814902) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 860231) (lf 1130514566271811592) (lf 860231) (lf 860231)) (node (lf 69826438291535) (lf 936849889374634032) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 8412526029114077249560) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 1026922978078392378) (lf 3288719403) (lf 3288719403)) (node (lf 7583965263) (lf 1130525562998865952) (lf 7583965263) (lf 7583965263)) (lf 2056413)) (node (node (lf 14429905043) (lf 1026904286380720152) (lf 14429905043) (lf 14429905043)) (node (lf 105015777091751) (lf 9150611993433217990732) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 138002669437008) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424565)) (node (node (lf 14966595743) (lf 1116987273641852972) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309487) (lf 1026940569324912730) (lf 105015911309487) (lf 105015911309487)) (node (lf 1035953273856082082) (lf 8559955859918876213260) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473791))) (node (node (node (lf 9463472261) (lf 1117009265149542484) (lf 9463472261) (lf 9463472261)) (node (lf 15637880999) (lf 981884781841825846) (lf 15637880999) (lf 15637880999)) (node (lf 58829979623499) (lf 1130500272888872972) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 114361557975110) (lf 2056437) (lf 2056437))) (node (node (lf 2214731785) (lf 8412553050711841521688) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 954868682575216704) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1130534359360454692) (lf 14430150867) (lf 14430150867)) (lf 17249018049)) (node (node (lf 12416458905) (lf 819749697698054188) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297241) (lf 8265123246295321624660) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832804045) (lf 1103509465208782916) (lf 14832804045) (lf 14832804045)) (lf 3408193)) (node (node (lf 15100813471) (lf 954862085505450036) (lf 15100813471) (lf 15100813471)) (node (lf 106115691389089) (lf 1035951066711900256) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 8191120057635816423436) (lf 61029808136231) (lf 61029808136231)) (lf 963864884028997643))) (node (node (node (lf 10268844169) (lf 123153758814219) (lf 10268844169) (lf 10268844169)) (node (lf 1400875) (lf 1116992771199991862) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 134702523645972) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 8781695118660283990078) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 8043699234030272217112) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 1026926275271098432) (lf 11879686289) (lf 11879686289)) (node (lf 1098995421161226388) (lf 1103478677137915946) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244301)) (node (node (lf 12550627475) (lf 8043735273822407524396) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1035944470984310868) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 1130531063778312272) (lf 123710025195679) (lf 123710025195679)) (lf 3490139)) (node (node (lf 11208532131) (lf 1026919678603984948) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 126451354255462) (lf 13624713411) (lf 13624713411)) (node (lf 8121032805) (lf 828753600833699860) (lf 8121032805) (lf 8121032805)) (lf 98964502642699))) (node (node (node (lf 11611021453) (lf 136347495825419) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 918836587021303866) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 137999044624410) (lf 6376005711) (lf 6376005711)) (lf 16577781943)) (node (node (lf 10268876947) (lf 963853890657894424) (lf 10268876947) (lf 10268876947)) (node (lf 12550824099) (lf 8486466156383682871372) (lf 12550824099) (lf 12550824099)) (node (lf 712729) (lf 134701986136112) (lf 712729) (lf 712729)) (lf 3211559)) (node (node (lf 846764701211852940) (lf 8412724198492798189612) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548461) (lf 1026938369899003990) (lf 1548461) (lf 1548461)) (node (lf 123709890896033) (lf 1071957875511640072) (lf 123709890896033) (lf 123709890896033)) (lf 3391859)) (node (node (lf 125905692565667) (lf 9150422830154240180278) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1103472077786349576) (lf 125908377182341) (lf 125908377182341)) (node (lf 925797) (lf 828759099599880230) (lf 925797) (lf 925797)) (lf 981886982677020730)))) (node (node (node (node (lf 1204363) (lf 112157300195335) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 954863183674900534) (lf 12282355879) (lf 12282355879)) (node (lf 7047094341) (lf 1130525561388253192) (lf 7047094341) (lf 7047094341)) (node (lf 16040902830) (lf 909831590682116158) (lf 16040902830) (lf 16040902830))) (node (node (lf 1302667) (lf 810731504266543128) (lf 1302667) (lf 1302667)) (node (lf 3154468903) (lf 102262098444346) (lf 3154468903) (lf 3154468903)) (node (lf 7584096337) (lf 1103475378200330276) (lf 7584096337) (lf 7584096337)) (lf 2105533)) (node (node (lf 117659959230610) (lf 83570400772120) (lf 117659959230610) (lf 117659959230610)) (node (lf 12282388647) (lf 112157703094348) (lf 12282388647) (lf 12282388647)) (node (lf 120410684874907) (lf 138004682702958) (lf 120410684874907) (lf 120410684874907)) (lf 3408183)) (node (node (lf 1564831) (lf 819754095744565300) (lf 1564831) (lf 1564831)) (node (lf 864796144299327646) (lf 1035947768579670106) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 128108474425541) (lf 7453178237092054122508) (lf 128108474425541) (lf 128108474425541)) (lf 1008889885857349643))) (node (node (node (lf 10000375941) (lf 117656200593419) (lf 10000375941) (lf 10000375941)) (node (lf 15637815461) (lf 1008906379203444790) (lf 15637815461) (lf 15637815461)) (node (lf 99740291179273090748661770) (lf 137998105100300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 936859785516154954) (lf 2056439) (lf 2056439))) (node (node (lf 5436088337) (lf 7527136356769936703512) (lf 5436088337) (lf 5436088337)) (node (lf 8781505959783715651750) (lf 963875880890449984) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 138001058676774) (lf 14698602707) (lf 14698602707)) (lf 3195139)) (node (node (lf 101715094446217) (lf 8486340038001930223660) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 981901275455766612) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 138002668585030) (lf 53332690034775) (lf 53332690034775)) (lf 3227975)) (node (node (lf 12953329817) (lf 963869283418030132) (lf 12953329817) (lf 12953329817)) (node (lf 106115557105825) (lf 1117015860944175200) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 909828289194442764) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 94567328989228))) (node (node (node (lf 221195) (lf 125353654616164) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 7896071256936496496698) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082885) (lf 1130525562193559572) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 8560226106682844512324) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 918817894384107544) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 1035933474525855808) (lf 1466419) (lf 1466419)) (node (lf 6376054867) (lf 1130511270018580522) (lf 6376054867) (lf 6376054867)) (lf 3244303)) (node (node (lf 120409073868947) (lf 954857687458938924) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 1117009263874408532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926708973726) (lf 1103512766159634536) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3293535)) (node (node (lf 11476983971) (lf 98963563561012) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 126452293828710) (lf 15235375299) (lf 15235375299)) (node (lf 16712016103) (lf 882806692369694746) (lf 16712016103) (lf 16712016103)) (lf 954863185889493046))) (node (node (node (lf 13758472325) (lf 6862963498122637312024) (lf 13758472325) (lf 13758472325)) (node (lf 24741897609229) (lf 8043744288718243676218) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1130531060154433562) (lf 7449731147) (lf 7449731147)) (lf 141303956300009)) (node (node (lf 14295408787) (lf 8412697165899917639704) (lf 14295408787) (lf 14295408787)) (node (lf 169328347856932) (lf 8265123241897275113548) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510256153) (lf 1130525564072607792) (lf 6510256153) (lf 6510256153)) (lf 3195179)) (node (node (lf 990895282450497676) (lf 1008900882987483180) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 69823350956091) (lf 1035945569556414550) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564941984) (lf 882780298453483528) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375481)) (node (node (lf 15369347237) (lf 8043645207327418089526) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 1130496974085505032) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 827437) (lf 909828290939273254) (lf 827437) (lf 827437)) (lf 102263910383674)))) (node (node (node (node (lf 1597587) (lf 112157702848523) (lf 1597587) (lf 1597587)) (node (lf 11879637157) (lf 8043744286519220420662) (lf 11879637157) (lf 11879637157)) (node (lf 7046995977) (lf 1130488178260787212) (lf 7046995977) (lf 7046995977)) (node (lf 7584210993) (lf 1071961177267748926) (lf 7584210993) (lf 7584210993))) (node (node (lf 1695903) (lf 8043600154838469885976) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 1116994970625966138) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 134702523777060) (lf 123709085556881) (lf 123709085556881)) (lf 1153058959936684220)) (node (node (lf 18143619751945) (lf 83571340345368) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 112158642667596) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 1130517868430622782) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3440955)) (node (node (lf 35736342700049) (lf 9150449850652492824628) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 1117012562409291866) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 7453205258689818394636) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 810742494416699403))) (node (node (node (lf 13221666949) (lf 119856096428122) (lf 13221666949) (lf 13221666949)) (node (lf 12416589961) (lf 1026920778115612726) (lf 12416589961) (lf 12416589961)) (node (lf 120410416455883) (lf 1103509461450686476) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 1071978769453793374) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 8265006119719660945432) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678124) (lf 981890278997311552) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569875) (lf 137999849930790) (lf 14698569875) (lf 14698569875)) (lf 3285391)) (node (node (lf 50031738740763) (lf 864785693569187884) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184537) (lf 9150593983432754987092) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825364451415) (lf 134706147213382) (lf 69825364451415) (lf 69825364451415)) (lf 3162443)) (node (node (lf 15101075617) (lf 981883681927544884) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595545776) (lf 9150621013826612281444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129454243941) (lf 8781505939988143390732) (lf 62129454243941) (lf 62129454243941)) (lf 1116987274916986924))) (node (node (node (lf 1269899) (lf 126451354222603) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 8486367067296275890234) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1130491477735243802) (lf 114912724033677) (lf 114912724033677)) (lf 8523800663)) (node (node (lf 1728659) (lf 954846691000483864) (lf 1728659) (lf 1728659)) (node (lf 3959840803) (lf 105561572851776) (lf 3959840803) (lf 3959840803)) (node (lf 6510272597) (lf 1130525563669954602) (lf 6510272597) (lf 6510272597)) (lf 3195163)) (node (node (lf 12684894363) (lf 963864886713696300) (lf 12684894363) (lf 12684894363)) (node (lf 12685107381) (lf 8412697199984778100822) (lf 12685107381) (lf 12685107381)) (node (lf 1843297) (lf 828753600028393480) (lf 1843297) (lf 1843297)) (lf 3424615)) (node (node (lf 15235113123) (lf 7527109351664846848054) (lf 15235113123) (lf 15235113123)) (node (lf 6778626117) (lf 136347898544234) (lf 6778626117) (lf 6778626117)) (node (lf 7449960491) (lf 882806692772347936) (lf 7449960491) (lf 7449960491)) (lf 100064887177270))) (node (node (node (lf 139275) (lf 8486276976612030644248) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 8412697184591615311930) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1130496975696117792) (lf 14027448523) (lf 14027448523)) (lf 1153058410315284712)) (node (node (lf 99516071190661) (lf 8412724187497681911832) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 981896877409255500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 991329) (lf 134702926594110) (lf 991329) (lf 991329)) (lf 3326251)) (node (node (lf 4228128799) (lf 1026915281496997932) (lf 4228128799) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 1117010363386036310) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 8781532959386884407304) (lf 6913040483) (lf 6913040483)) (lf 3539321)) (node (node (lf 125906229502117) (lf 864791191127326774) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 138001058430984) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574827) (lf 1071957877524906022) (lf 69826572574827) (lf 69826572574827)) (lf 102263910547514))))) (node (node (node (node (node (lf 548883) (lf 1008911878976176192) (lf 548883) (lf 548883)) (node (lf 10846928735012479320070) (lf 918834386655871030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 663623) (lf 134699301781512) (lf 663623) (lf 663623)) (node (lf 61030076833871) (lf 8560145027595900534826) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 7084360455804573614104) (lf 647199) (lf 647199)) (node (lf 846771849111306380) (lf 981886981804605498) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040845519) (lf 137999447277600) (lf 16040845519) (lf 16040845519)) (lf 2056411)) (node (node (lf 7822230218758660702340) (lf 1026904285038542872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578662) (lf 8486529206778466173004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 134703731900490) (lf 52232909840411) (lf 52232909840411)) (lf 3309873)) (node (node (lf 10805829787) (lf 94565517049900) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 1008926170815397978) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 8781587002582412951560) (lf 15369789603) (lf 15369789603)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 1026937269984591883) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 8265123229802647207990) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530699875680264) (lf 1103475376589717516) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 811091) (lf 1044942878038360132) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 7084387477402337886232) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 954868681233039424) (lf 16040468655) (lf 16040468655)) (node (lf 123159329734800) (lf 1130517866685792292) (lf 123159329734800) (lf 123159329734800)) (lf 1720444884563509310)) (node (node (lf 10268876937) (lf 7896026213243641315372) (lf 10268876937) (lf 10268876937)) (node (lf 136902151184567) (lf 963886876006727764) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 138001863196740) (lf 15101305045) (lf 15101305045)) (lf 3277119)) (node (node (lf 87046201075363972919787536) (lf 954862084163272756) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421873) (lf 1026943867859796064) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616135) (lf 7010528436916257636364) (lf 61029942616135) (lf 61029942616135)) (lf 864785690750451723))) (node (node (node (lf 1122313) (lf 119856096591962) (lf 1122313) (lf 1122313)) (node (lf 1044931881714614408) (lf 100063075188790) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 981897982156300426) (lf 1103475377126588436) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 936853181466984510) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 9150449835259330035736) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 1008911877164236864) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1130531060959739942) (lf 117112149942421) (lf 117112149942421)) (lf 3227913)) (node (node (lf 85232590957989897410068490) (lf 918828889500385324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 1026937271729553492) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658223678075989245982) (lf 1130534361910591562) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490133)) (node (node (lf 2617548835) (lf 9150593965840568942644) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1117018059967430756) (lf 1597507) (lf 1597507)) (node (lf 8121032807) (lf 8560199054298754662412) (lf 8121032807) (lf 8121032807)) (lf 1008905281906409524))) (node (node (node (lf 9887797105876965343236) (lf 136348770959466) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 837765199746654346) (lf 8043699252721969889338) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 138001058578458) (lf 1695823) (lf 1695823)) (lf 16712130775)) (node (node (lf 29138736029701) (lf 8265105198911463276568) (lf 29138736029701) (lf 29138736029701)) (node (lf 12550856883) (lf 9150539935839179931724) (lf 12550856883) (lf 12550856883)) (node (lf 8120967255) (lf 138001058758704) (lf 8120967255) (lf 8120967255)) (lf 3277089)) (node (node (lf 12684894357) (lf 981879284283686956) (lf 12684894357) (lf 12684894357)) (node (lf 1581245) (lf 1008923971792142422) (lf 1581245) (lf 1581245)) (node (lf 141302345490641) (lf 936849886690279432) (lf 141302345490641) (lf 141302345490641)) (lf 3309935)) (node (node (lf 11611185315) (lf 8412553067204515938358) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 1130488177992351752) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 101166076182564) (lf 876645) (lf 876645)) (lf 954865381221548043)))) (node (node (node (node (lf 1204357) (lf 1116998270033264704) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 8043735279319965663286) (lf 11745419427) (lf 11745419427)) (node (lf 581641) (lf 1103496267042521096) (lf 581641) (lf 581641)) (node (lf 110620845065368920025317422) (lf 1044936280431722544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 810731502924365848) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 1035930175990972474) (lf 3288719399) (lf 3288719399)) (node (lf 6510223437) (lf 1130531060557086752) (lf 6510223437) (lf 6510223437)) (lf 2056381)) (node (node (lf 14429905055) (lf 1035911484293300248) (lf 14429905055) (lf 14429905055)) (node (lf 12819308727) (lf 1035940071595622476) (lf 12819308727) (lf 12819308727)) (node (lf 12765570287405265141786) (lf 138003608961118) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3473717)) (node (node (lf 1302683) (lf 94566456623148) (lf 1302683) (lf 1302683)) (node (lf 105015911309471) (lf 9150612001129799385178) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 6272586616372495335436) (lf 1876069) (lf 1876069)) (lf 3539327))) (node (node (node (lf 10000343173) (lf 116556688949259) (lf 10000343173) (lf 10000343173)) (node (lf 15637733513) (lf 981884782781349942) (lf 15637733513) (lf 15637733513)) (node (lf 58829979639883) (lf 134702523580428) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 122058139484230) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 837753100688637976) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8043744292016778559552) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1130496976098770982) (lf 14698586323) (lf 14698586323)) (lf 17248821441)) (node (node (lf 12416393353) (lf 7084387488397454164012) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 8412697198885266473044) (lf 12953526453) (lf 12953526453)) (node (lf 1810645) (lf 1130534361507938372) (lf 1810645) (lf 1810645)) (lf 3440961)) (node (node (lf 106113677910169) (lf 8043744285419708792884) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 1035951067114553440) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798918) (lf 8781415867995595816972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 981879282806915079))) (node (node (node (lf 83572548509828) (lf 125351439925259) (lf 83572548509828) (lf 83572548509828)) (node (lf 32438747504683) (lf 1116992771602710582) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388921869) (lf 1103486372243030036) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007253) (lf 936856480001867844) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 8412634115505134338072) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 1026926275673751616) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 1130500274902138922) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 14698111123) (lf 954857686116761644) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 116555749605460) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025162959) (lf 1130534362313244752) (lf 123710025162959) (lf 123710025162959)) (lf 3539291)) (node (node (lf 11476967587) (lf 9150611980239078457396) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1117019159479009382) (lf 14161584323) (lf 14161584323)) (node (lf 8121098345) (lf 936849887495585812) (lf 8121098345) (lf 8121098345)) (lf 837769595577647158))) (node (node (node (lf 13758505101) (lf 136348770959472) (lf 13758505101) (lf 13758505101)) (node (lf 26941055131685) (lf 8265096210403906191418) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 1130514567479771162) (lf 7449747535) (lf 7449747535)) (lf 16577650871)) (node (node (lf 99516071190675) (lf 9150548914451132366872) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824083) (lf 963882477557563468) (lf 12550824083) (lf 12550824083)) (node (lf 8120885273) (lf 138000521019440) (lf 8120885273) (lf 8120885273)) (lf 3227943)) (node (node (lf 990879889287708812) (lf 1008900881645305900) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1564735) (lf 1026938370301657174) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 7231979435594699227144) (lf 141302345375905) (lf 141302345375905)) (lf 3473779)) (node (node (lf 125906229436579) (lf 7527136373262611120182) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839618) (lf 1130493675550572552) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 925773) (lf 855785095410728998) (lf 925773) (lf 925773)) (lf 1008908580441292858)))) (node (node (node (node (lf 1335435) (lf 112157300195339) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 954863184077553718) (lf 15503581351) (lf 15503581351)) (node (lf 5436383241) (lf 1103509461182251016) (lf 5436383241) (lf 5436383241)) (node (lf 16040706222) (lf 936853188446388286) (lf 16040706222) (lf 16040706222))) (node (node (lf 1433739) (lf 6863008534118911098904) (lf 1433739) (lf 1433739)) (node (lf 4228243499) (lf 1116994970223198266) (lf 4228243499) (lf 4228243499)) (node (lf 6510223377) (lf 1130496975964553252) (lf 6510223377) (lf 6510223377)) (lf 2007261)) (node (node (lf 117659959279768) (lf 1116976278525526040) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819292327) (lf 1117004865827848268) (lf 12819292327) (lf 12819292327)) (node (lf 9224371956933029675210) (lf 1130511271360757822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424567)) (node (node (lf 1826975) (lf 837768493851426868) (lf 1826975) (lf 1826975)) (node (lf 864796144299262110) (lf 1035947769519194202) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 125909316706469) (lf 8191048000041778364428) (lf 125909316706469) (lf 125909316706469)) (lf 1008889888743620632))) (node (node (node (lf 11074117765) (lf 1008926169741606919) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 1008906379606097974) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385855918090) (lf 1130514566540247052) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023651) (lf 999913478834339920) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 7822284261949826400280) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 9150548936441364922432) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1130507971215212582) (lf 14430134467) (lf 14430134467)) (lf 3219847)) (node (node (lf 101715631349897) (lf 837764095804915756) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711622837) (lf 8412724220483030745172) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 138003608223814) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)) (node (node (lf 15100813465) (lf 963869283820683316) (lf 15100813465) (lf 15100813465)) (node (lf 141300197695649) (lf 123153758945376) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108013067185963174) (lf 936849886958714892) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 94565516541963))) (node (node (node (lf 352267) (lf 1117018059967332363) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 8043645209526441345082) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 1103509461987557396) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 1044949469739221062) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 7896161310237346398232) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 1035933474928508992) (lf 3691421747) (lf 3691421747)) (node (lf 6376054855) (lf 138000118366250) (lf 6376054855) (lf 6376054855)) (lf 3260687)) (node (node (lf 8043618172539877081226) (lf 8043744281021662281772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224218816401005428890) (lf 116556689178708) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708908190) (lf 1130534363923857512) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3318163)) (node (node (lf 12013854883) (lf 1116991671688314932) (lf 12013854883) (lf 12013854883)) (node (lf 1017928978064244931) (lf 1117019159881777254) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16712016101) (lf 101165405093914) (lf 16712016101) (lf 16712016101)) (lf 1008906381418037302))) (node (node (node (lf 112711552835717) (lf 7822194189957278826520) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 8412679170193105797178) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1130534358689366042) (lf 6375989319) (lf 6375989319)) (lf 141303956299961)) (node (node (lf 10268876933) (lf 981868288764755992) (lf 10268876933) (lf 10268876933)) (node (lf 169328347856916) (lf 8412697194487219961932) (lf 169328347856916) (lf 169328347856916)) (node (lf 991317) (lf 1103509463866605616) (lf 991317) (lf 991317)) (lf 3244331)) (node (node (lf 990895282853150860) (lf 1026915280154820652) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 69823350956087) (lf 117655261233238) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746397716005126304) (lf 7674728314962298044424) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408249)) (node (node (lf 12148056197) (lf 8265006136212335362102) (lf 12148056197) (lf 12148056197)) (node (lf 1026937276964839556) (lf 1103478674856214536) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 630829) (lf 936849888703545382) (lf 630829) (lf 630829)) (lf 102262098051083)))) (node (node (node (node (lf 1597603) (lf 1117004865827602443) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 8265105215404137693238) (lf 12416508069) (lf 12416508069)) (node (lf 860241) (lf 1130491476795719692) (lf 860241) (lf 860241)) (node (lf 62129856913489) (lf 107764488126532) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695919) (lf 8412535036313332006936) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 918839884214009920) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751244) (lf 138001058660388) (lf 123159329751244) (lf 123159329751244)) (lf 69826975227967)) (node (node (lf 2214797333) (lf 810742498040643628) (lf 2214797333) (lf 2214797333)) (node (lf 101717107974297) (lf 8043744303011894837332) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305051) (lf 1130525565012131902) (lf 15101305051) (lf 15101305051)) (lf 3506491)) (node (node (lf 53330676293657) (lf 918833287144243252) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 119855224062042) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003056068993060733092) (lf 828753600296828940) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 810742500255236140))) (node (node (node (lf 13221798021) (lf 119854284357643) (lf 13221798021) (lf 13221798021)) (node (lf 15637881009) (lf 1026920779055136822) (lf 15637881009) (lf 15637881009)) (node (lf 120410282221763) (lf 1130534357749841932) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 1071984267011932264) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 8412580072309605793816) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 981890280339488832) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8043744303020015894674) (lf 1130514568285077542) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293443)) (node (node (lf 50031738707987) (lf 8043699245025388494892) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 8486529211176512684116) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451407) (lf 138004682096710) (lf 69825364451407) (lf 69825364451407)) (lf 3195211)) (node (node (lf 123708011454617) (lf 981883682330198068) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545760) (lf 1035953267077333092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500755045) (lf 909804095509413900) (lf 66527500755045) (lf 66527500755045)) (lf 94566456066059))) (node (node (node (lf 1400971) (lf 126453166243942) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 864793390150582330) (lf 102816082665643) (lf 102816082665643)) (node (lf 990906280989769924) (lf 1130493676758532122) (lf 990906280989769924) (lf 990906280989769924)) (lf 8523800631)) (node (node (lf 12013756563) (lf 954846691403137048) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 105561572900928) (lf 12282405043) (lf 12282405043)) (node (lf 712789) (lf 1103509463463952426) (lf 712789) (lf 712789)) (lf 3277083)) (node (node (lf 14832378011) (lf 8265123224305089069100) (lf 14832378011) (lf 14832378011)) (node (lf 12685107373) (lf 981902374027870294) (lf 12685107373) (lf 12685107373)) (node (lf 6510338081) (lf 855785093397463048) (lf 6510338081) (lf 6510338081)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 7822257256844736544822) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778691653) (lf 136347898544240) (lf 6778691653) (lf 6778691653)) (node (lf 7181262891) (lf 101165807747104) (lf 7181262891) (lf 7181262891)) (lf 1116992772475125814))) (node (node (node (lf 253969) (lf 774702705905336344) (lf 253969) (lf 253969)) (node (lf 95119232770189) (lf 8486484160886587736122) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1130500274231050272) (lf 14966989007) (lf 14966989007)) (lf 9445854497302812360888)) (node (node (lf 117108257235077) (lf 1008889886931681304) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 1008918473831350348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794649) (lf 138001461477438) (lf 794649) (lf 794649)) (lf 3178801)) (node (node (lf 6375612447) (lf 1035922479409578028) (lf 6375612447) (lf 6375612447)) (node (lf 96114251527134608856825886) (lf 117656200806486) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 936823494653034504) (lf 7181475939) (lf 7181475939)) (lf 3187075)) (node (node (lf 125905692565637) (lf 864791191529979958) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436399685) (lf 1103486371437723656) (lf 5436399685) (lf 5436399685)) (node (lf 62129856929871) (lf 855785095679164458) (lf 62129856929871) (lf 62129856929871)) (lf 954868679756480523))))))
set_option maxRecDepth 524288 in
private def p29247 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ca605b846f1e510b06160808a9e6b019415d87018d961e043804f3380c23cc623e80a09e5f2b7c56d860515ad3cb63b986d49e571a247814f298116188c160c6d905823c9e36087069e4b015402b8c629e4702dc0578c109e430abc34481951e070c5c1cd4ed98d1e1a2c344808f01763b6212ac6891e450476347868904aa3c0c02d811d1dde0abc79082831e4707541354f219dde3454779c68907560c341c94eef823a32b466581c700860954136868f0d123bbc03f808502f23bcc6488eff19f60a0c155839b072e3c46182839d1d2d3bbe12a8eef19f60654152868905960e5a777c11d195a332c0e38f0300b60954136868f0d120adc14182ab04d6006c1fc8c7700aa3c4478480b319223bbc68a4f1f89b6044a788c2ab1e06016c78884671dba02840cc8d529e130a3c021868901163ba436a839d0d760e4c3778305040d04760ca811c872b3bc41ce8305072504761ca811d19221a247848392823b04747908c1a823b3c0c12a827f19c63c7c1578ccb03960a0467d828d00ae1a241ca8393073a0472790c2371a293a5e15d8e97040d3c7e0cd8f0304aa0a04347868b0d120e6c1cb8f1d86460f1278dc7810db93c0e12a8f17054a1a247818f19832a0e5a781c2551e063c5e3478689050a0a2402f82ab1e253c4612a868f0d1202340478091072e0b3c78882851e2b0a24789c1cf04d53c4612a8689011e02441cb82cf19f60e7476d8093011a09b4347868b0d0e01c405f80bb0172111c6a78c91078a306c6a38ef3061a010402c8ccb051e3b8a787c18b0d121a1c2ad8553013e06f41cb4f0d88b2115c69f8d2f07fe353a77fc18b0d120a941d7839684ab095468a4efb8dca068a77bc68f0d161a241c9839b054a0f12777c68903160eb41cb425584aa316e0ca87af8d120c3c1cd43f983223b4a12ac2551e02338c02b868901360a2c15782a5199633ec0e5826f195a0c3c1c9839d075a324408e8237183504761fc811b023a316c35ec0d102210fe60598ef30086068437286b30da21bac045820907f234fa12ac689032a3bbc1ce8f0119c61a1c3448efb1266259412a87af1dee015c31f86351dfe027c152838919f63b8c35e8d4f192239c46a98edd1dd202bc60d812b1e17136c08b4f09875a345277dcf011df6338a781c3ab1a293c063448ef980be3be277dcefb073a065477b868700ae3c0c6a98f09013e0a2c15782a5199633ec0218f009e13015c1ce868907360c1418783171996010c0e58295040e1bac37786b30d761bfc36a8f0b19f63c2415d4f0b9dee0b441d78c911e160284233847f011602d46a74f0b8d1e1a3402d805d02e53c0e02b8efb073a065477b86891dba3c0c1cd8305061e0c5c665804303960a5410386ef0d761b5404580a31e120ebc64880a7016a30fc6a7805b1dda028463b847d0a0e351a784c0a30d1e1a2c67d83c5015202bc61f8c1b005a3c1e095804e9e073b743438097013e0a2c15782a51dda332c67d8c7700863ba42838ee301523c0c6a34f0588ae111a781c4471a9e115c61f4f018d7a3b8c6488e711a9d3bfe3448efe9d0f01847434eff87360c8c68a4efd8de2022c36086d89df71a247774ef98556099a77bcef31922345477ac689061e0eb41c94ef382f21a24343817b18ee3bae02e8eea9de3072c1034eef872a0e4a776c6890d0e3bae06c81569dd30aec773c08b1dcb1bfc3bf86d09dc702dc15d86ff0d661b44045846b1a7d1af634380b305761bfc38286b30d7a1b44373808b1dba354c770c5571dbf15740d24edd88ee34fa76dc689011e02441cd4ed9878a0e5a76bc5e513193b560fc8b129da71a243438ed180ba055a731c6551cc50e561878d1487270e5404d83929d9f1a24159861b013a0e5a758ceb10e313b3632786809d97075c0ec86489d4b0d9c2988ea49d9301bc2324ec78caa1a9a762c7770e171e0c3854ec38ca20b7c17f4ec181c60bda75fc6690c961ab419386809d7b3a240104ebb8cbe1a9a75cc19f07453ade1d183091d6b1cac389c7870e251c3632784ad0a5e03ec26546c38e1a0e8c361872e9d671e14758c7870e113abe16b82f69d5b06f42bd4eab8d861c5c1844ea98ef61c32753c53100de06ec0b94ea5837201bc0b94ea386ce1a72253c2a904c9127e24f8093094d3a86326859a9d3f197c1bb83069d3b0d4c1ab805f039e0aac1324b138ca20cbc1b182fc960f2c1c74e85bd0b922c4a74ecb1b0b7e2c42583cb0d1616170c58346858d561a1274dce911b0a10346bf4e99857e3a5e3758e958efe1bfa1abc68906ad3a4e1b2869c9d23107c2038d809d1f0304098804e9d1b0d7417082fc9d1702640104e8983a2074c3244e878906112a742c6670aa53a0e24380a09d0314a42304e7f8d5a1a1273ec6650d05126623484989cf714a42324e798c961a1273bc5691ceb11fc252456d8d122a622b3c56f0ada1a722b2c5670aca1a72739c47f094a023c2ab4555981a141c60a444380c20f3422145538aaa02742a94e71831a15a423f85569cdf0314027444388aa11f422141ef840207bc0104e6d8c7e18c4735c53106da1a72734c5310d39399e294869c9ccb14fc28784750d45398e33986a50eea39863c387849cbf397c59d84e116cd397e27384f3164d397625884b30041396e16d837106892c0e0ea82a904352ac627584fd1561124624884951605) (q (ReplayFast.packedGroup 6 0x181c2fd86051eae1d8c78b8c3512d624ec0548f2c9eaf01f434486871a6a2e7c54d80b71e5b04f478446bb823a16b42d48d3b00fa0a4c344826f04e2329461a823b0ec634d4791846f0c461aec302825115351aee0e580430d121a1c5cc8a951e5a04f4359808b0dfe1b5416186bb073a1bbc1c98f55860a3bc239ec1951e7a0704790811d0e7a3cee6308f058b5a31b239ec11d1dda178423a81951e7a3c940e0807d05263c847828f3b19863bdc65e85a70796331c139861d1ea20afc37f86b30e7a3d2c21c4f518d0e02cc05b8c7b1ce2330279dc6871e753d2e36886f304b2096c0e4813d1926022c11d80af17e53c1608e8eed032a3cf4792807d04e63c12796c6d10de6022c09e825c9e0b072c02185e105261a2412c86f30dea1acc35b86ff0dda3bc41828393073a187415e4eed838204747908caf0b5a335a74cc0570086072c1d6898584b21bb43c086f492c73cb43774935837a0f120e0c07d1e9609cc0e08f4b00ae3c8477b86350c7a16e40ca8f3d023a01f4149893518c2072c1d686eb0dda1acc35b86ff0dea09642f08c6f0ec631c405b86231e0924d63478f4b049a24d414181f50382015c7908ef70c6a18f42dc811d00fa0a4c3438963130a3a6477686230c423d7c6608d351a9a072c1d6847904761bb479186b71e121bd409e82591deb17f45cb4eed80b6065479e82930d121a1c5e68b9515222f540368f5d00f218247918447013e3bb274cc0570d121a1c6a08f53197e02dc31181cb1e122e5409e8a9092c71a3c7a5824d126a0a0c0fa81c100ae3c8477b86350c7a16e40ca8f3d023a01f414980bf0ec63d4c4c28cbf03960eb437686b70dea096412b8e991eba258a74cc6870c4217f46a28b97047604f460680af1e1126162f08983979a17b45dc4963997e30341d680af1d3124d679086350c7a16e47aa811c83833d2c7908ef70c6a18f42dc81951e7a047403e82931e2e070449a8f5700ae309460e8c1f075a02cc0bd8efc926b11e47ab8c348383065403e811d0d0e24d40e0846f08f611e469a8e711a6d24d6343863f0c6a028c05b80af015230e45f18e710256013c0078f1e83833c5c7a580571e423bdc31a863d0b72065479e811d00fa0a4c3448687130602440498397126a0704138855712c5260e78b8f4b1e4218d431e85b9032a3cf403e811d13063d541388c351872102c7ae8be293073bd477b81951e7a0a4c34586870c7e18d43168e7112c609c434084db130613ac4ac496380ae309460e8c3b1ea20eb249ac2930d121a1c4b1893512fe26142fe8eec9ed705ec04580671ecb1b443bf86c89e973d947908f4b1ed32fd47b3c40f19ad3d2e344805f0556099c7a58f169ecb0654347868b0d123d9402f82ab04ce09ac1cb839b1e2e004418780b9009e04ac1e24f65832a3cf47ac8f63818a3d727b0c0a904ee0afa7afc689152617f45474f5d8d1e1a347ad804f0256049c0b84f5b8d1e1a34016802f02e93d6666b840719b53d5e1388f5592fe26142fe89808ec711f43b14f5388ea11e46984f518dde060c7a7c6bb1e9b1b540454f4b80b6065434482ab04ce0e6c13f830f04893bb60ca8f3d0d120e5c1cd839d060a0b0c37f86b30da21bac045820b1dd93d0600d81128e6f1bc43ab87369e0b1a245e68a9104a20afa77bc043008a32f2776c13d18c11b06104860f838a09aa1d6c1cb041101f6790811d19620eb4776807d014606547a58ccf1e8200b430786c119e602d47838c7e8d8300b40e581951e7a319402d829d1dee1bb437886b70d823c1439b8cf51e9311fc7a280430d0e1d8c6788f438ab6134c67785ad1e7f0f2c1fe4ef7832a0a7479f83051e0e3bda7a0ccb1032a3d2c66781cb1e7a3194051807d053a010c3438bf9015a02c463f8cf31dea39c41228cf5006e3c1435b86ed1e913c1602d8f450dea1cfc7a0876319e217842838259086e09b4226807a8ec7016c3438f048c1f00b46588ccf0396016c7a2829d00861a3c344863d0c6a18b412182370b6a33e464d859d050616a403d82090dde1aec3b18f4319e6187c4c0860f04a22a427a1c45d08ae33ac67885930bc22ee2776c195075a016c7908cb1023a3d0c7a58ccf03960a740218eed1e913cee2838b9b0c022e62776cf3d18ca3d1414e80430d0e1bbc35d86d501163bb40c18f3b18fd3d2e02d868f0d161a24155826704fe0e5c1cd826b0646004476c83c51e0e09127a1c68900aa015c6328ccf1da60aac00d826a9e7f010c34482071de2071466782ab04d50eb608e8f451e4232c414e80430d123c5c6168f0100a6333c79f83ad1e963d0c045839b012e3bb463f86871e7a31940c18f3b99ea39c479d8cf29ddb05ec7768c649e97072c14e80430daa1aec3778f4984123d1e2d68cee875b3cfc3448393185a029c63f83ad19cd3cfe7908cb11e2e3c0466781cb185a04747a2829d00860c1410386ef0d761b5479f8f4380a605e40c5808b014e31fa79fcf3b19e632c478b8f01199e072c14e8043060a081c37786bb0daa30b40298f451e7e022c0538f4318fd3d1623c8cee9e8730b402986871ce233d423d808b014a2fe409586871ce23cf4347868d0c7e18d40ba80d11e3d3d0623d847d19e233bc2f083cb0a0e10e279fc6871e7a31940c1817b19ea39c463f4f3d80ba3bb279dc40719dd3ce6488891d0c0a245279bc4791a6d) (ReplayFast.packedGroup 6 0x261c6318eef0452086433f8c7512fe170c4c44eef98c20a5474c85a50c0218547774fa3806e24ac78ccf950d123c627cbc92b1f2a1a244c582cb1e3124ae7cb862d0c8218f431a8f3d18d224ac16589fd1f460dd45ed8fb506320874114821918ea16745e885bd17893ed6316863d046208fc1958c750b3a2f742e48bc49f473e5c79e8c6912560b2c4fe82c50c8218d47da8219063208fc7d18c749f6b18543598c7692573cf46348f970c5a190431e863513160dd41bc893d12560c8c4c38319043a08a410c8c750b3a25fc2de89769f67262c1bc892a93fb27f41b8837915b927f6525837513f93e8e31e862d046208fc2ce8fa3044a18d45668adb0b7a16dc56a4fa385960cec4c389770b9226227cbc689126e0b2c1628a9514be3e5c79e856d0c5a18f43448c6906ee27ac6338231047e0cac63a859d152e17245454f978d120e5c0c88f96806f3cf401b8f979f46319a01bcf97006e15b431686410c7a1a2479e8c6918ce08c411f8c5f0b3a2a2c0f1899716260c7452f8fa986ee27aa7d3c21d06313e5e79e8c6718ca00dc7d38c690d1215b434786870d163ea404d809f1f2e317c1378c63055a31dc3508c730aae2a5415c8a5f1f6306f41e04f97806e3e9c6348c651f521a243fa826d043e3e5c630809f18d2319414886890fe61fc463182b503963ebe12e86f70ee61bbc7d6c3ad1f5716943094fa985221a2401b87f30fea1fc4136826718c609bc62f821f0472318463a81cb04ba1bdc3b986ef075a16942d4861518ed3e9e7ca8f8f18b6319a01bcf3d006e319a7d2c65d0a721a9a01bc0371f473e5462d4037806e3e627d0c2d905e93e7e67f821f044a32841378ce89f3b3a3c68d4f9b9a3611d4691424f80ba1a241274f97839e09a23a0c191073500de7ce8036849f09a4133801b01363b4a01bc0371e7a09b43448c63049e017c0e28268849f09b4343868918c6017c13482670022007c0e781d50122027c14582a1055a112c62f8c6118ca31dc63782770086081c02c8475183a1bc403d8757089a1b643a08435079231ac22e8c71016e188c045837b17b500de136824f1e7a3e7c7d083751f2e319c7cd821f047208c45f38c6118ea319402080af1de209c43758c1d0efe016c01b86ff0586189463880bf00f6117420e8c6a9f2f317c1378c6518ce18b431e823f0b3a3e8c4fe8a3b03c63e5a7d1c323063a26640f18acc9f430dbc316863d14963e8462f826f18ca3e9411f831d1f453e96347862d0c8218f431a831905fa08a47d1c9d90b3a078c5e24fa198ce08c41918c6515ba0ae45ed4f9f9e7a0dbc136868f0c5a18f4345830506f20dc44358add1f3e319c11c8231065e0ce463283c113b224641388c1d0312044405d803702ca006c03d8c41040603a42cd83e716a53e7e31686410c7a317c589826f13b231940f18bc50b3a08fc6334f9d86f217c45ed4f9b847a08dc632826f18bd3e666348f3d831e3cf27cbc323065e264a7cac2b31f270a9403e4f918f5e0f127c7c1911e793e361598ec78902185a3c2c7870f0a3b1a7c4cc630bc231ba2aac55517cd3e1623384850902121c7c28ee9016e35246a0850718e13e1609e854118e53df6243861681073df415b868f0d161a2403e82b301060e4c1cd818b0789020e7808f7d1d9e0adc03e82b30d120c140ca8397073a3cf47928f891dee3e140518083015202dc7c686170132121424084871e46330461c8c711a92350469a8ef1005a01ec1e585070de211343ab874108653e366148cdb00b63e2e24080a09f130a341478cae9f0b3cf47c24c979dee32bc66b820b040e16ac0e38ce10476325a7c2c2bb0e061dcc3778ef71e4a3e141058f878b4a18527c2cef718c2185c23384871dd2060c6614ecf856e01f4159868f0d161a2476783c503160e6c10c86149f070f2c0054ecf8d120e4c10c8ece9f0311dc65e4f7f81a60fe27becf771ef70acc3d78f79813a185a7abc1951ead3dde15b807c9eaf0c3c0884f2d85b23cb239ecf570e7a30a2784c05f05561a24133826b04da07147844f758d0e111c747844d0046019a7b9c1cb0b5a08327b8c9631de13dbe3b986ee9edb02bc0548be29eaf09dc1388c968d8f1dcc3634f4b8bc232fa79dc0b701153cb617a8eb1068d3bb63c387189dcf188c3108d4c9a7716a42d68d3a9d8b02741cd4e8f8d0e01842238c3508ae34d2649c47919791ade05980af17d51ace56a8f2f0c022b721cac1cb00861a2412c86f30dea1acc35b86ff0dda0e5415d4a419d8a19ca4b5c6210b522f3239ec26f1845181e0178e8e8383292c5238601148101f6790811d0d1206540e0807d05560e6c1878d050b5a32d215eccbf0b5a34c203ec1c1032a3cf408e807d05263c847928eed0e7a3cec15e8cbf1dee32f423c896b0c0e17ec3028c928e031c040344cc78f021b2a649c6890d0e2e7c54d8251027a1aee77382be8c0f3c8403e896b023a32f42d38cc70c0e1aea4b5c0b7015233043b18c248d7704747908687197a11e477b807d05261aec15f86ff0d663d2c5cc46bb84de324c11c8cb48c0f188c3008cc10ec63c5c612827113150af608e8f21032a3cf40e0873d1e763bb4792811d0b5a072c021807d05261a2469886bb0c0e096437986f50d661adc37f86ed1de20c141c9839d057a0aec31180a91a6a1d8c61a4607823a16b403e86890d0e))) (q (q (ReplayFast.packedGroup 6 0x1b443bf86c9032a026c04a86891fe61a847f8850719b2099c7d9826d1fa230da7f9c055013602543448cd304ce3ecc1368fd118613fc60bc855f0a893fbe3438cd319b21a842838b969fdb027404d80950d0e1a24225801f079a09ac7f4ccd5080a335a21bc47b1fc605e4020805501161b543b986ef0da61e0439f86f50da21dfc3648195013a0254343863d0c6a10dc223844b0b7211347f483cd09161d8c7f78fed1ee93fbe02a8cb9184a009c0334fed80823fae2d683ac9fd306247f48c8b0816321a7f4c19703121a2c3468577012a02740ca847b02f2010402a808b0da61e0437a873f086e1b443bf86c90d123fa4350834315262a242b08f750b5a33027f4cd1d1fcf102c68c443780aa11ec7f28cb704aa346c28385e1086d3f9634486a10686177454c4fe18d0e1a247f08c849fc706240ca81971e7a026c3438689015a02bc05280b118ba32146468c9118fe307c6458fb30ec631f47f0cc89068617842838a809dfb3bf4104443784b217dc21b4fdf88f2321a7eec5e119a53f6e14e8041015e022c36886d50efe1dcc37f86ef058608242fd85a50d653f6604e809b0c2d3f5e2fc807c8edb1e0c3b6862893c71a1c34489e306e20ddc54349f58d0e1a244fa8abf06f2295a7e9c0411fa50df61a1837c9fab09b47e842558136025434481c5039609527e9c02500913f4601180649f9f169430d4fcd99c63dec6564fcb80ca30927e4c297051a33a27e3c2971a313f162f08d429f870a7c6714fc1873e0b0a7dfccad043e3452517c09b012a1a2477882070c1e31f24b1c47b1db9082e4b1820a93c71a1c3448a2f06ea278a63ccc7d1ef631e27dec47301153eee10a8a5e8df71b6412b87570df53c4e3448c9b199e017c7894fb99f7231da7bdc1cf1ef53ee61a18ce29f6f073c1424fb5854232ba7d9c05b0d1209f41334fa9854e185a7b2cf6501153e8e369808a9f1f333c1a18ce89f0b017c4574f7b8d12017c13d82689e53290c1bc8bd49d2b18f431a85b68d8f1b1c3664c418a6a2eaa55ec2a5072d2a5e76980d302ed292e1ba83a094570a8413548af8d1222ba4fec78913d71e0c38d46cf8df61d5c36749859dfe3192495c7790e5d22be0ea82a904d51afe3ab86be90d71d9436b480b8caa19ca3fac7890e971e0c3a547798ef61de23ecc6d901151bce77f8f168dd73cf4633460d85b20bda01bcf3d006d10ae67f8621045a34821cac2431a4109561358cd2842b0e743448254806f0e543448c69042a00dc1ce825593fa3ea42b64037806e0e5463482150dd624ac63282910d1e1a2c1b983bd04aa318c792886b0506318411b81cb17ce096405786f31d2a0aea12ac68b0d1e24ac1ca8c69042a0dcc1e083bd06720cbc12a809b18ca00dc346862d0c7e0aa41568c6118ee010c405860d13b2246408880d108563102306c2910d0e0de41bd86a10fb231cc7948e7118e10dce34487f4842b09544958c65072a31a414880370c8218d4182821518c20c640218323063a0ca41b9824d055a31dc3068c5d02fa0e7c05988091dd211e4636460d98ee319414886871016183456e837b0d4231cc7388c7110123ca2405cc7718ca1a1c344856d0d4231cc7388c710e33188c54a460d8d1a18b431f837513b2246416c834b0e321e1c38482f701c610ae07484cb16a50dce0218c631e4a072c4c28ef084ab0e5449580370d1e1a2c12a8c6106e610ac0c483c084ab31a4306868f0d161a2412a886b101624dc4c58375127a0c8c1de480b8d1e202a435cc690d1e1bac405c283043e319a3fac9fd14bd1bae3448fb3126d10ae01b892b0c1a0e54347868b040a0dcc1ce83bd07820c8c19d833908551836347805f00b60a143da442b808624ac632839518d20a4401b86870856183452587d914563bbc375877f0dfe0aec05180b7014231c47c28e7118ee1a84639460d885624ac632839518d20a4401b868f0d120de44c58bdd0222006c1358c6305063a6411c81f518ea16fc5e2442b925631941ca8c69052200dc3478689126e2a5c088801b04d6318c1418e99047207d463a85bf15150dce6308043125631941ca8c69052200dc34786870d12183462e83730ada2a0449b87f50fe6297c1bb89eb1dde319c37886ef063a0ca43ab8773132e22bc35f86f704b6318c135801f038a073c144816500f231042248a6901ce0394637842b00150dce3068c5d157a0e54630892b18ca31a401b8373014602bc7ae8be686e727f418280430522202c1ba837310d63bbc37887570db23dec434808a9ef7119c0508617019231dc2378c709ddf010c3448eee9017010c344880b05761c0c3b986ef1ddf3bc4103860f18c518361ca8c61008624ac6328c69052200dc344817d073e02cc52f880915ba0aec77483790e06119c3b986ef0416185c3068c76957b2af4767c18918b92af60bc8c61008624ac632839518d20a4401b8687073e02cc4048abd15ba3ba429f819718e50e5649586891f2a01f41ca8f79072d0e5649580371f1e31947678c61051e010c0418f1700b601f47ca868f0d161a241ce8f7b1db20f140c5839b01420c14242848118de31c402c80b7072a0aec631870304d61dcc0e286ef040d3b3e0418f1700b63e5434782551d9e087c141492b9e7a00dc49586891dde0e4c7cbc3ab18cd3bbe01b8f9712563e5431686350d163e8c16583ab1e02) (ReplayFast.packedGroup 6 0x1ad612a8d3084a709bc041413f827e04f412986b51a3e0acc62d8d0e8d6b0154344834319ba017c45782ad1fee09ac6618d43038a073c14d8ca9004a1ad47638d488d6b0104058846901161b4c3c086b51f0634da129cf6b04a63464159900084a73dac283813f027a0154020868708ee3b647fd848b09023e347e18d1b014a008c0308447089611341e380670d9a1b2c3b987810d721b4c005825301153fee2838f6b0d1a1a1c7fd8061090a111c22583cd08ca018c80082b308163f0a800c5071ff63ffe24286169ff7346c1598ffa9db33b642408fe319a63ff615986169db3088c34686871ffa018424284471fee112c66983cd0566316c23280a1017a3b627feccd91a360aac7fdcc5b1a113dae28383431ed6335c7fb8d309ff302fc1444ff78d12017c156826b003e1a1c242844a9feb169477e4f6b8686141c09e80550446010434384771ed63fd424580c909023f8c66c860300c2111c052802301421134033828b1ec93fd628382230d1a1a1c12a8061090a111c22583cd08ca02ec20580a1055a336a7b5c4770a0e015402086870bfe122c2408fe319b231f43018061088e02b4011844d1ed63fce14586169fc712047f0c2ad0c2d17fe283868d0d0e1a2412a8061090a111c225801f079a1194031840b0c060ab4135425588163502111c09b013a3cf411180a50162095460e8c710ec6185c2ff4255831209527e3cc3f0ec6353a7e1cd1f1a3a30c42838fe28c0733746148cdb0a0e1d8c66c4255844602bc056825518fe180c7798c828c07088c05680a5183e02c4645876304aa3e1463e8fd919223f840cb8c8c8447180c1118fc304a90b061a1825b8bc20b0412d4fc3844a34127cfcfc71f0a335a218c4311f3d3efe2fe8a829f3f334c14c8d229f3b10141e68d1695bb3e142058cda8d671134223460384aa088c20882250452344a2ffc2551f0a3cf42b6c0371f1231da21cc5e1087110c614b8fc28857101466a42738d1e1a340b94223844609cc677425b84b617dc21a42c1852e0d0c0038009028e10c412e4273844609cc2088cf884e7088c12a822d19cd088e04e809b0c2e088c1398189192109ce0208f3d04aa088c7908f851fb60b0413985dd085509ce792803704e610ae0c48c7c84e705e41a1856d0d4209cc37a87810da6022c7ef8479031a34da139c27304b50b060c48c848447095404e809b0c2e3c841608223073e10ac691422384aa027404d86171e421a2c347819b07820b041118f851fb63cf4792817900821a1c34486030bfe31dc6718fb9125e295c52f82851dd23b8c2178d4f0ec6351a2ffcf3d04aa3e147928179008217fa301cf3d04aa3e1479281790082348c2ffcee906e717fc3018adc8447027404d861704aa3e141b98d2319a618841378d21044632821b9c2b9013a026c30b82551f0a3cf43448f9d14be0dcc7dc82190d653e7615c809d0136185c12a8f850d123e7453285fd19c609bc7df4f9d813a026c30b8f3d04aa3e147dc82510c4233841168cd085831a2c347819b04aa027404d86171e420f047c2868905823e7456f8a6115b609446718cd30d42065c66e4f9d9f0a0e7c7cf8cd2858309547c2809d0136185c7908fdb0d161a3c0cd83c11e7a05e4020868d05823e74031817285833c9434482c115be298456d86091f72348a7cec09d073e348c7f9846f08ea11e47ce4ff39e7a09547c28f2502f2010435d4f539ea634fc2388d469fdb1b440454fe38ec6346a497c39f068624ba7edcfc90522334a12ac09d0136185c12a4f379e4a318c789c1cb1df93b9623b8c6c9dbb3b941614d2f868629ea12ac19504aa31e663c829d053e32da63ccccb0536348a12acfe3031206540cb8f3d02f2026c04a80410d12095463b8c911a46354c76e805501161b443bf86c518f2338c13581cf195a048c7e94c799e7a31dc02a817900823b7404586d30f021b7404e80950d0e0d0c0a285071a8e112c69f83cd086f101469742559fc606540cb8f3d04aa330c68f8c73086e33741a18f37086e33740e58f3d18e601540bc809d012a0104343808b0da61e0437a825d0bc2350c517c44b1a6e0f342028d2a886f3cf4639805502f2027404d809500821a1c344826b003e07142258d4308ea3bf42d68d3684ab3f8c0c481950d1e1a1c3458a2f078210dc63c8fed04aa31ec65b8cbf19621a847f942559fb61a2c347819503120f0404d80950d0e1a240e281c704aa09ac78986a118fa33647f9c39f0a0e2afa7edc47b02f2010402a808b0daa1dcc377868b0d1e06540c483c11dfa081c2d683051a321a847f98fdb1912141c4f14ff38d423f6c1cf8ff313c53f6e02a847b0d0e2afc7ed8ff38a0e33c263cc68b0d1e06540c483c108f63cf40bc809b012a1a246308c6918ba319463186a1073e09ac40881c51fb510de345868f032a062451783c108f63cf40bc8057086e31846348c5d18ca072c1cf8fda945f11ec7f18f3d013a02543438a2f006e318463c8f89089631b47f8c3cd1e0b10146354c799e7a05e404d809500821a241358fb3038a30740298f051df928be23d8fe3031206540bc809b012a0104344805501161b4436a86d70efe1dcc3b286c50dde1d4c21b8fed1fe231ec6428c8918fa31e4350850704d63f4c2a3801b145e046c269830502293fc623d8fe302f2010402a808b086e3fb436b87650ea6)) (q (ReplayFast.packedGroup 6 0x1ae09f82bd00d61c941bf8299014a02c47908fc2853301ac09f82bd0e4a0dfc2ff829900c2258c0c1805500821a1c04586d10efe1b243088f2119d234642058d1d1db23f0a359c2710d65184609f896300d60af4392837f0bfe088c1518d2300aa060c14c86111a3a3bcc68646118546010404586d10efe1b94111840b1f5d0dfe0c180550686316c1518add00c21a1c62d809f08960f341518297049a258c020868f0d12022c7a786d70db21a843b287570e4e1d9c7ce837f1f561d8c142893b1f06184467582b919dd3e0e3448f8299d7184415c840519d5316e030822318b6028c05780a5016202847e3847d0d4233cc7f280b10446018405180a108fa34d40578cf30b4e08a46a64fe58c7a18d43448a93045216ca62dc297049a1a1c4b180410d1e1a2404586d70eca1c9c62d8f4f0d420dfc7ce8fab0ec6110c1428a9b12760ae4675840519dd3eae3448cf315363b9c1168d0c9f3b1a2454d86231f27102c6774f4f92c60a5c020808b0da21dfc3648d3f19f6102c03086871f8e353c76cc27108fa1ace3598f0c98b73b643508f4e8e4b04fc15e806b0e4a3e740308687013e112c1e68f9318b634627cec0610d0e027c22583cd068618d431e85b90d123eac21b4725857a088c7ce8fe5015a02bc05280b11f861c946918eff19153f96035813f1f3a3f947fd896300aa060c2ff82990082022c36a87730dde3fac03e8cb69ff701f468c4fe5827e258c02a818300d63e742ff82990082022c36a87730dde0af41118d231fca088c344840b1ff334647f4c397075634127f2cfe51a693ebe68c8faf1dfe15846434d2380c2348a7f2c299044601043448cc11a3a072c2d6839b060a08327d7c6891a320e5c77f839d034a321a7cec13f0c6a0af431e85b900d6060c02a868906863e747d5c6a11f553e0e7c18a989f3b3e7405280b11f8d3e7666581cb052e1a1c03089630082022c36987810dea095c76c8cfb086e09c41e68c3f08b2112276ccd3f00c2088c2058d4f1a4711f45e8c0cb014110ae2d58d57047e3452035c06b08563e147908cd2885701ac15e80610d0e10ac5e8809f0556112c7ce8d1898b7101468b4bd1885604fc03585ff057a088c3448ed917a231e4149829d072e32c41d58cb497a31a1c030868904d6007c224844d089611f4133826d12c6060c02a8bd08bff0474691442b80d6334c21582bd00c21a1c04f844b079a3fa2215cc5b19a101ae15e80610d0e10ac04f844b079a01ac7c28fe880d70af403086870856027c225801f05161a242ff82a104d201ac56ec0af01621c96789876319e501ae136813f0d0e0af4030844b079a111c4b18183086e1a8456e848b0ec60154020808b0da21dfc36480610d0e111c226806b1eea309461685ad0e492b7634686b580f2119221bc4371a7d17fe09f8cd719c6102c35a80a50c0510ae15e86871db217fc7c28cd715ba110c2154ed980c2088c05180af014a02c430180a108fa33cc7d98c388bff04fc1b78c790d0e0af4030896303060154020868901161b443bf86c90bfe1ad4133826b003e112c224847d1db13eae54c8a931f0717ec54d4f0d804601a276cc44d04da2f46020808b0da21dfc364806b00f230e42058c348d6b1a8409f896300aa060c1b78c790082022c36c87570ece18d431e85b919ae32bc2d68bd10bca18422ffc06100aa1a1c3448ce304ce09ac136801f039e1124656844d1e1a00940348c3e857b141c35a8ed90a0e0af466c813f0bfd3dae2698116857b04fc4b1805503061ad414580410a0e0a8467880af012e22bc6a382ab1a361a8415e872581161b643ab87670c3a184235ac13f0a0e351c3928cd90532258c0c1805500821ad404580ad015e32246788eff1a360d0c3508f4f145d1ad609f85071a8e1c9466c829904461a2436a87730dde0e0468d839b060a1ad47908cbe87031b5c3b287271a8e0a640c186350c7e0d0c350838106fe0c147b58cf1073e3224684812d1e153dae5178d471e9f1a2454c863d0c6a2a6c11485fb0b662a4a517cd470c7a18d43448a2e8e4b04fc2838d4712c6060c02a8725015e02946788fb3186d3b667ca8d1a945f16e415e8a928e4b0104344805f115e09ac65f81c5053a0af477e46b580823bc22ffcfe51a8d04fe34385ff027e01842428a2e827f17fc09f80550082350c35a84810e4a0a2c15382b105660ab467a8cc31a3e337405781cb03023b642178fae9db31204497c041125d1c9676386b58bfe1ad46a446f78756343a35ac5ff081634da2ffc0550d0e060c28386b5012e027c14582a705620acc15685ff0dee334c68c8d1b19d2111c22a80af1f563b6237bc5ff0d6a0ab415882a70516027c04b8507030604fc02a86870e4a111c3b184551fd23c4c02086130b4a3b6465e86f719dd3b6602084771e9e3b62789c0af014a30b276cc0410dde10141d68cb88e4b0ab415882a70516027c0208cd919e232fc05786f783961a2430985a504123bf4377853f0ee62a6c37b872504ae0ae41bf45ff8d6a0ac4145809f012e141c0c180550d0e17fc76c844b079a3eac7898d351a5310146944f138306015402080b108da102c7898cbc9db301046a08cbf016211b40e5892f9f563bf235acec70d691b2e61b828504e224ba35cc68f0d12017c133826b0142073c7fc46b59ffe141c35a45ff8a0e1ad47fb85ff19ad) (ReplayFast.packedGroup 6 0x8344b18d5308f23f92106c4671f51068e10684211f6a060402a804104463ea463c808b081e1b443bf86e50d0e155c2ae8d351ce2321c09181a29f6b0094343863d0c6a11fc24380271f8e33041c0c5b90c1d0836210802504461a1c344820d1f520e046618cc119961a840658a87108e02841a18fb48703060402a8041041a3ea463c838101153b660659002870331e401286870c7a18d42dc8fe50702183e2d68b93172e17f45ca43818da61e0437a802500aa1a1c3448ed90686072c7d58a80841b10848028c791fd6060402a804101161b5c3b28753004a18f431a85b9041a330c66584d70a8d08360c080550082022c36a87730dde027c04c80250d0e1a241c085ad14fe2e5c1a183790d423374307820c8703060402a80410116009411186870d12354c6a78ed908fa0e04803c3430bbe2a02802c4210902103c69a500380be0a84050444780c2111a236c46d1a6d3f5e7eb8b9aa0031b4c3c086dd0302009402a8ed91ff30d0c0a245478d42151a7f5c0251fcb1a1c31e86351a6e34fc2dc86a117362e5c7ebc5fb173d3f4665782c1184934be245868b0d1a15dc01286870d12354c6488ed90ac234ba7c1cc310582334a003c181004a015400383cb028e0d0c12a406b88fe0282012cff91fd63f5c7f58fe500d6088c7c1802502761a3c3468fd11fea0a940658ffb8142016c0b94ff99f0600942ff8ffd1fd53e462ff82b304461a241cb86870d1e1a2c7388f909fcb122c03582231f063f947f5807d1feb1a1c2ab868d0d163bfc2bd4feb881e009468c4fe5804a3e0c2078ffd1a313f563438d1d1ce232127e9c68902f63c0c6424fd18d0e39c477f8d1c9f9f1a1c7e6c06108953f2e3448a990c022a427c1c02500d6121c7c18d1900fa088c04f8689004a3fe47c1c02500d6121c23f840b1a3a01f4111809f0d120094035847f081634741cb83ab1a192a463448a909ebf188c35d4a919ebe2a42012c06b0d0e009405680b1081e3e0a7e3c47f1a693f0e15180a0886f35046a785e1086d3ece3438c7f1ce233ca693c687194a39c463e82c1183d329661c82c119b5184667182c1187d096e36e86f50e7e096a21bc63d0c6a1a243088cc0804b10dc01280610d0e01ac241844b079a349c09d868f0d1a105c6524fab8bd6095a652ce8f1a6a018c6524025804a01ac21b846b1a530184343848308960f3469487631ce21a3c346813b02e53dd6030868708960f3422382a31a46028405e8e7a804b10dc030806b0906009414b80550302010404586d10efe103c36484211ee910de2078d3100d6009421b840f068611a421784671f563ebe7d48f529f570dbc34786870d161a2469a8cef1ce2321c1e08a9b873e297a21bc025052e060402a804101161b4c3c086dd0dea1cfc207843704b634c221bc40f00d610dc69f8d2b15353c861518616953701ac21b8025052e01540c08cbd039624bc69f470180823fd221bc4871a7d096e1a182970302015412d42bf890e34aa013c47f090e353a012c18100d601543438689004a018424184470896113400f83cd15363bcc7fb826b04d20a8413684371a7e33bc693846f004e3a3c38082be886f11e421b4ef38d0e04ec347868d19ae11ac66d8cb98ec63296738817295371a1c11184830ab6134c030844b079a0f1c00f836f00821a247b388af1fee09ac63c82a101161b543b98735086e2a6c6528cbc953701041fe84050b5a32e2012c06b15363d4c0128f851ecd0096779829f030201ac7908025081e01ac0c08055197a0a7c020808b194b017c36a87730dde1b443bf86ff0d8a0a7c11180410d1233bc15f826d04d2006c0e281cf040e32941828fd31f3b046c08842bf853e1a1c15d82bf073e188c7c1cc871ce234d20f2c1e50bda0afa611c1c51df9009602f80550082022c34482a11ef60b04133826b04da071461186d10efe1b2402a8ca5186a00940324c2380aa010404586d10efe1b2461180251f963d3e020872498471b443bf86c900aa3f446114f21853e01540c0804101161b543b9873519b232bc66b822300821a1c1e585ad07fa102c2698cdb08fe156a779c06b1536103c69f4ed98daa1dcc37786d10efe1b14671805f115e332c1b78c79044601043448fcd0542071c7e9826b040e046c00d830502212a6e2438a9b1a570ac430b4a9b8e4e2b7454d8ceb98b634c466b84691fc634d262dc47108d633647f18d4095bb0a4414d8cb09537121c0c080550082022c36a87730dde103c66b86c10ecf0ab47e746c180821a2465e8cd700be0ab4360425599b23f8c12a4727890e3ea2392c5ad1df91bde3448623153604fe3028a9480d701ac09f82998d0e34dc202840b1a56110c6a4413f827e01ac6a9863d0c6a1a246a18299015a02bc0528c8d19ea30ec77f8d1f058233742f083431a6e1bdc2d98d510b4e2a3a37bc23f1a1d18462dc837f8b5a2a3a160c2a11f650a660358d430532347c09f806b00fa0af61118689054a1bdc1cb4299827e01ac6a9847500aa01040c0829f01161b4c3c086dd0dea1cfc14c8f850582337214cc13f00d6354c23a80550302010414f808b0da61e0437a8cc3053233742f083430396097214cc06b027e354c23a80550302010414f808b053233d430e805f053e1a2435d826d04d2073c13c8ca88533017c368877f0d9201ac02a868905423ecc1338fd51875)))) (q (q (q (ReplayFast.packedGroup 6 0xa660038f85041a336c669838119c6095402a8041061a04747ed808b0dae1d943a986d30f021cfc01282230d1e1a1c345831113c627d41e08e71053204b47b585468703083412a805500820c3408e80071f0a3f6c04586d30f021b741588381125e3474240861b0b6234642088d20925f0094362c0551ff10e061588f8519b6120430d85b119ae10446704007841a095418680550082001c63c808b0da21b4c36a877f0f021dcc36286dd0dea1bbc20783811a320094106824d1e4231e412a80550d0e1a241a18a81028e001412b82711d1e24bc7a58cca925f083412a8055004a0d0c0a38001019a088c0208ef100920c147ce4381881e34642078cbd081e083412a80550082001c63c808b0da21dfc37f830d004a1a1c7b3820b1a7e3f5c34386890c0a18041c08a808417017c04586d10efe1bfc344820b1dfa0c140e289e304d209b415d46c19dea11b2003c20d04aa047402a800717a21b047e48ca7125e32da653c05500821c0604586d30f021b740128ff88d83083412a800717a23f8466b4255830205ec7ea81a2800f001c12a811d1f92009402a804101161b4c3c086dd0d823fe465b46c18daa1dcc377848100823eb212ac11d1f920c34106802500aa010434786870c8218d43458689198234740e5818106861b0477e826f0b56329c6a6823906320ef44f18a56800f009402a80410d0e1c042408fe31fe6334c0c0808b0da610143c08cd50dba1cfc22180070c2e09540488433150711342514701861a08343448cc119b6347414d805f055a09ac1338181038a09b4360448d8b6a2e5a186c11d081e33ba106c20d08ce11ac2378d3f1ffa11ac2378d3f08ce185c1568cd7004a1a1c3448d1906861234541420d823a083403e830c87030dd4161430d861a102c1c08d191f0a083420580250d0e1a2469f8cd70c460d0c5414381861a0834205802507011b0602a804101161b543b986ef004a3ba4103830513c50e0631e86351a7e16e47ba430d823a3e4a106c40b04461a2410682b307360e041868d04870304746778ffd04461a24159839b060a01540208487197a34dc14781831e12022c7b88cd6841b102c01286870d120e047c28d2b090a08321c0c40b0702102c7cf8faf00aa1b0465b8fe1051e24bc66946c180aa01042058f9f0522022c36987810dba3ebc01286130d820d0c0a380050e0232f2360c40b1f5e184c2d280550082022c36a87730dde1b027d7c0550082027c24381a3197a346414d808b0daa1dcc3778f87197a01041d686c09f3f0474677492f839624ba77acef517253dd6311846c972b18d431e85b90d0e33a46588cfb19ea20f635085ad172d11b63438b9f173218145ca42bd99d23bfc67d411d8446047415182bd08ce11b441e861712c629d665c8d36907b11b423382a308e211dc3078d231f5d183e3438d491a823dd42ab446d88ce1a1c235846908da155c7ba8d30857b047415182230d123c0c20782bd023a0a8c7c2802504463c8430b860f14ea20f4795460f9a3a17fc0658d230c1e028241ec6870d1220f2795c68719c6334c66d86a10196211c0504f219f8e335c6978d191a6e3bfe343868906861a845434d2f9a7e2f462408d34907b0d0c54387ed0d4202840658d4e9073121c2408d48857b04741518223057a06047e98eff1fcd0af641c82bd023a102c41e8d2b14ea3462307c60f1a3529d67c2802504461a1c3448d370aae34fc7ba8cd706862a042f08d30907b0154020811d08163e7c045883d14ea346214cc02500aa354c66e82990872350a53ac2bd023a0a8c7c280250276088c343868914ea031c05087ed108e1a847dc4a758dae1d943a98533023a3e1401286870d1234bc3508a870a8a0d0c2b08c7c907b0af4790811c857b0af441cc11d04460a8c7954439879610e2218c6870d122a1c53d853914e90af620582bd0703060468c42bd8816346408e8f85057a10c402a80410116102c01286870d12400466b834315023efc54342bd823a3e1401286870d121214205820d9a32335c8038d30834706040c18d1e823b088c0d1820d08ce0af47d482a5023a11e469a8d231ea50af6233848b08d63fd4236420d83460a9411180250d0e0e0410682bd1982032c6918fa9014232fc08e805f107a178465742bd83461a241528223072e0eac682820d0702068c34482a504460e5c1d580250d0e18f431a8fa9023a16e42d68d0d10722f42106c38103460a941118eff004a1a34343868b09163fd42bb820d18f6330c2b08b89170a185c5c385fd0239083677f820d054a0dbc15e86170bfd0e061c081a30d120a941118fe8857b3f742458223054a1a241cd83051dfe1a3434585771f6a0af27eec223054a1a241cb83ab1dfe320a7dac05500820a7401286870ac22e245c2860504150e060d18223054a1a241cb83ab1dfe0e040bd8c8287030e040d1811d0d120a941118397075632d411181a3054a1a241cd830500aa010414e85ad04150e0611181a3054a1a241cb83ab09020e04686420b8416022a1c0c1a30d120a9411183970756102c682420d830605ec64641a3834600941068fa907023462307c68700be3f7441e43818bfe32dc343863d0c6a0e02106c4210346347465b80250d0e18f431a84811a3216e430785fe8347108401281a308ce08347d4840f19731a1c09d868f0d1a3d4c65c8d34841b) (ReplayFast.packedGroup 6 0x88c04080af0702047479e8381015a01fc0428081000e088c020868918c23194044805f1e020aac135826d072e0e6c0e28f108113001c04081570566022430b40ad816202b208ec081023a01f2056c08104461a2405680af855e3c0a056c28b1e7a02bc0568081000e261462e428b88563cf4344808104460a2c1cb800718c20a3c7cb8c6488573cf41c0808106de001c6328c6f18c210ac239847508d231cc7c88c708857001c63780590102088c020868901163c2436a815718c61dcc15986ef1eaa0e6a1c0c081000e088c34482a5072e0eac3754081800e02047cc430d88e23462058c007061a02c2040c00701620204186cf3d000e0c347f88fce861b001c23e840b18e104760038223090a3f3c00e83cd1da631ac2028c6c8103047418680811f0a3cf40ab41a1873e06821bdccf1199e178467d4081861a020463c8f3d0c6a18f42dc8f53000e1a1c63b8c6518de31842d6838102fa009462e8e7118e22a44311837b17a90e062d68059000e319405780411dfa10440e38c7518be08e4633430da00a3cf40038c6f000e3f8463185df006d0af67e48fdb199d02262408c71081631b2040c0071f320474040800704461a1c0448061089600741e68ed31e090226044808108163cf4003822318e23b640abc0070ad9020615e8081013e02247c28f3d000e00dc1118c7118ee348c7c44081800e0af4186809f013200dc11186870d1202046978c6d02ae006c1358cd70bc234c46918d34861b027c04c8007006e088c343868908fe009c2418c711a82055c2f0801b04d6336a040c2bd013e001c111830d1a460202186c007004a022463c8f3d08ce027c04c8007006e1a2463b8c6118de3e2402c82c104d630740e280a51e9d0af6205811c84ab338c2d68cae843b0a6c6574089800e028c044811d800e02c679e8c6c814712047d440898816020679e8c70804b061479e8c72800f088c00380a3015e02c401280811e2633cc02d807d010f0acc7c54081804a001c0568fdc804b001c05880af015a00940408089010e3ecc15e8cf4810f02241118025000e02bc05280b10102021c343863d0c6a04741518d23043a17fc68d8d190bc208a469085b30b4e2e4a10ec223004a001c05780a501620204043811d0546348c04480a30d0e1a241a18a810fda3f0c23f821d1dfe3f1210ec0250102047434486870c5a18f431a868b043a0894114859d1aae16cc33f8a7d14fe16fc542411d8112088c0128007015e02940588081010e047461885ff0ec6346c2f08145996e17fc343863d0c6a16e468c85ad17250476111800701461a24343802501120d0c3f680b10102093408e80a1150e2a04320863d0c6a16e453f8605199634fc2d58d57059208fc18c8478823b1a243438a87150218f431a8f210b7229fc302842b1995022600380af0112020405880ad1f660094789805b199e22bc5ca8cee8113088c0128007015e02940588081010e02b431e86350c22349c7c180891f0a0a8c66e8d231e563c841148ce10b66169c7f74089800e02947e880ad0162349c0408611004a020431e86350b723fac2d686870d81021e343863d0c6a1a246798d1d1a9e32941a18eff15022a1c6a485e10c0a350453f84830c1e16e2040c007016202bc01282230d1e1a1c3458689010e12047d4825519d20d0c0408479077a0ce4455811101a2048462540818446021c2408fa9000e02c4057825519d20d0c01280a31e26016c05082b1196201fc0408144810f001c05880a5015e00946798d1d194a0d0c04382251a19021e15386870c7a18d43448f8714fe16dc11f8d0c800f0474043807d010e001c2338ffc810f001c08e80250d1e1a1c34586890702021c4b184390d6602241a18a81150e18246a98e7107823244106c39f14ad0226003808712c608342ff85b11a3d021e00380870562119c30b4087881e34642078477061a0e0408e80250d1e1a1c34586890686021c73883c114ae0e7c643408781121a24343802507020d0c003811d04461a3c345808708f20ef419c88ab022203440908c54810f0d0c0128087198502261c083430d1200943438a87000e14ec53d8f81023a1a3c34580891f6211e2044c025010f021c044814580aa01041828ef10de21d5c37081448d7309c44994477841a34d4003820d08e211dc6a08d291a9111e64f189f48703001c106811d004a0e044b184390d661ae423c8a748d8b0e7c4fa46b98d1e1a1c32086350d1617fc6718d5300be22bc73883c119220e7c09189f511760ca418c46b3800e258c1068d4f1a9216c623c8cb888733d1467d4381800e0a6466b847718b63bcc66e429988ce3f8212accf3199e0ab435c4007823a001c03e8007056608341118689073609547638317198109561868255051a088c003868905660e6c182820d00aa010477886f10eae1b6404581831072185a12ac30d041a001c1598f8d04461a241cd8305072e0e740208cdb00be22bc780826b198209b40e2828f1d2d001e186820d023a009402a804104aa001c7c28fdb01161b4c3c086dd05320e0468c82550d890e0614c8381041a095402a8041061a04740038f851fb6022c36987810e7e1b443bf86c9004a1a1c2d88d1d0bfe10e468d80610ec611f43598c308b630a64106825500aa0104186811d000e3e147ed87008533001c7c28cd10532335a2a3c621173d)) (q (ReplayFast.packedGroup 6 0x1a3c01283c10156010c0028273017e10c41a1844f1eba001c343868917d60e7c52f8a57085a294422e8c0508023022227c025015609cc05f800717f200b4673812f009d10c634384810aae157456e8ccf18fa0e7c059818100aa069437387650dae33ac04540638dae022a002c0430d161a3c01283c115ba060402a8689041a09cc0318343089e10c42838c8d073e02cc52f842f01161b4c3c086dd0dea00141378ca9046e343a218c02d0861113e0168cf50a0e10c624b83cb825e39ba031c0630d161a3c1e0848b15ba060402a8ccf18fa337430180b30d8a11cc04583050daa1dcc3778c96841b001c343868917ea2fe45f5855506860832055c0250d0e0f2c23b8caf068602ac21884870aae16fc6588caf19821a3c3468689050a1184612844f04e224c2218ccaf068610c46614477804a0f2c34380ab0282121c2ab85bf08ed183e2348f3a8b7f00b406085b1836e013a23bc6870d1e1a34344828508c23d641a1847719e630e41388937126610b4498447788ee101c61a447786860304344844f126209c413a8c9b0256112e018804e8283010c56e8181089611dc1a184311a9211a40a044318d1a18d4345863f0a0e136c2b884308283015467a80b701161b4c3c086dd02ca050462a4477805a030466e8507092e04dc027444b8d1e1a343438689050a118422583430a7611dc6798d4904e2141c499453b8d1e0a143438689185a30ec28389330e7a08dc24bc68f0c8218d43458319077a11e223bc6870d12113c4988a6704e2141c67a444b8d1e0a1434386410c6a1a246678c2919ba336c283844f127e299c57e873d06f208dc18c8a04815700941e5868d0d0e1a2c0558432886f10dc6798c8b1a9202cc7de443788d2022c05b80b518fd10ce347868d0c6a18fc0b880d1024e3c7a215c39f0a0e158455d43cb95ba060402a800717e630445fa8bf9008602dc23483430396022c36987810dba1bd412b827117c60f2c0b28be50283033c0a043cb86861a34343868b043a02ae243857b0aad00963448025012a026c047809d02f202ac6348c6f18c20164021829b079615b463b8f7b0582099c23a8c5f183a09b4015842b028a029c767442b889a113c2518c70879702747d443ad9a9e30fc6ab844f160d0e062f08fba8163001c347868d1836155460a8eff01622fd210ec68b0d1a15dc00386870d12155460a8c1117d6158453d40ab815602be00380ae81570094055809d1f52351c347868d0312065c6a186a1145e0d0c66c80b1858205ca055c635004a02747d4868f0c821a2c0c48197051608f418c83bf011302b423c407f81123372012c025000e02c2012c0250c6a001c600807f0d12017c150826b00360b04347868d0c820e02012c18100aa18d40128f531dee1a2403f805f054209ac00d826704da0b047bd868f0d1a190410e837f01560e0611e83190222049c0ba437f819601aa10ec0250d1201fc02f82a104d60874145c6350c7a16e4003868717e6306c6048555107a3052012c68900fe017c150826b000e0a2c2438025043a2f9a012c07f0516121c344805f054209ac0038025043a3002145c2a10c2d009602a8025014601fc02f82a10d12099c136826b05823dec1268ef70e4e33ac10e80ab800e02ac606421d8036190431a863f047a0c6426d81188157001c5f98c1117de2f8c14d802b089e02ac0a2cf6500d101fe31e86350d1201fc012856d0302346c65b8cd30bfe17842dc8d19028a16b409e8a8e804b087463487270049087639381a2815f300411e8cfe80ff02bc03f821d0ad9095668f8c850d1a1a1c34585771a3a15845c242238592028210ec08101863d720abc4371a690206003863d0c6a1a245f98c01181a306c1a185e10b720dfc604407f9f520a9c003863d0c6a01fc5f3824104a901fe243807f000e18d431f81570102088c60a4157800e18d431f82231819020677b848708ce01fc05780811e4a18d431f81570f021b4c045821d0447136c11142558b6e1852111c12b0c8218d408b823d0631087628384870146001c34686870d161a246008c110686125c2b88a7a82af141c24384670132031c051868d0d161cfc08e812b02ae347468c83cb086611342278c31005a01ec16585710385055e24386f50dba141c3438689068600142f58a80823b1bd40038bf31802072c1a185df04b901fe0518081023a31c462e80b500fe3ea208ecfa9014602bc040848700fe047410e8157191a02d441c421d9a8202d4644415786861a2c34685770c6a18fc28384db0861047668e80b5190902be0038bf5047a3342044cce30c7a18d466b85b904aa3fba040c081052e0a5465b4081843a334a03fcef7090e119c0518f25000e022c03f8089010202bc058cbe7047a319a057c4671dee022c36a87730dde121c00380af180232dc68c8241075a16ac69040af860a001c23c8555047a3424056c5071a1d02062338ef701161b543b986ef01320a9c0408eef18c102062338ef701161b543b986ef090e190431a808106323bc465b8cbf1986141c23c4005800a095a040c4671dee022c36a87730dde1b4c3c086dd090e001c0408343000a08f41038bf2800b00140e58147197e141c66140898d161a3c1df82a7047e021674a86148103001c11e8c0080ff1b5c3b2875308ce33646318cd719b6337463e85070ac2135c2a140078d12) (ReplayFast.packedGroup 6 0x18d434583bd010a303465f8cf11a8e350c3508243041716d46a286210b522f52042c68b004a1a3c1de80050002001c31e8635010a082c5f98cc30397090c2da81ca84170214040863d0c6a0a2c12183230b6a072c6a886210b523ca454841cb8d0e141c350846d173617ec5cb4085800e306c09b8323031218d431f8f0a810333ec67a85070d42001c5fc8cfb19621a1c31e863504863d1c246407f800a0214000802500fe02040a38140810b00940028085000210bc03f41a584de24ca042c00717f232c4667843102810016000802515ba00140428cbf19e23224021839f016606940cb8d42810b00140cb8084838b332c0218ee8810b1a2c34780250782000400381c517f232c463f843919f633d40218084800b1a2c34780250782000456e818100aa1a1c0028cbf19e2351c6448043073e02cc0e581a51a86082c2ab8edf0dce1d9436b870501160dcc7e0420b88ce095a0d2cc89030201544b1808b0da21dfc372855f0349072e6788c89073e351c345868f07821a2466c834314be29940cec5fd14c10016345868f004a0f040008add030201543438005033a071413981cb18f63244641820b0aae1a2c346800717d600b41e5857a8417010c7ef805f0d12027c23f8267191609b405b8f5e83972b740c080550d0e0e7c05981cb1996324c10585571dbe1b9c3b286d71dee022a105cccb0c7a18d423f8cc10b72082a0e5c0b3073e060402a86870086072c23a808b0da21dfc3728ee104af010c02f8689013e099c1368ee88397010c059839f0302015434380270aae3b7c37387650dae022c2388d3e804f010c02f8689013e009c133826d1dc50716345868f004a0f040008687038a095c1cf81cb1996324c6618507100a021212bc6871922323428386a1092e090c2a38c8e83971a2c34783c10396010c23a868b0d1e0f04042839f0c7a18d42dc8d370b5a176c56a41cb8166010c56e818100aa354c4b185070116125c36286d5060a1dcc3778237040e071c65641c5800e1a1c60d8beb0aaa30541cf86a1157d0676345868f07822b740c08055000e1a343438bf9196231fc21c8cfb0086021467a819d0396155c2bd81c519de16b47a487370411071602f8689038a071c134827f1935082602182088397010c63f805f0d12027c23f826b19e633bc0e280b50e490676021818100aa1a1c61680a701161b543b9873502ae027c7a1415780be1a3c3448f1504cd021656e818100aa1a1c28386a1092e2afc09788fb033e06742a2808b10d61d4a002c68b0d1e00941e0800115ba060402a863d0c6a0ad40028085015a09cc02d80b90142119c23f8ef70b720a641a181570c1e1b4c3c086f504ae072c12d8cca84af1a2412b825d04de17846568c91073e08ec53086251aad0a666718c7d19b60e7c105c6231e5d02b6003868918362fd45f585e106862a6a042c0250d161a3c1e084330419001656e868906f632c46678f8f087233ec3f88a9914be0ddc12d87810dda3dcc6774001800e000415680ad000a0214606811d84863422056c001055a3de2002c68f004a000402f82ad0d12099c13581cf0512001405d8add0302015414c80a10902121c77b8085023a082c12180ad092d082e156800717e615547918f87041504760038bf906fa33d2002c0010d120ab402f826704da009456e818100aa001465f8cf11912010c1cf80b305323ba2002c02500020ab47bc868f00be0ab4344826704d6073c14481c504da2b740c08055000e0a640028487014202e408e8bf8800b1a2c34783c115ba060402a868d0d0e001408e80b9014212042bb8ef7086e330463d842b198510de02a818115ba10dc36a87730dde3e1c104437d8a0e090c24b411d800e2fcc5f586b700860e7c7744005800e1a34343868b0d122fe463f8cf50172141c05084810aee33cc2b08abb14f60dd45c440019fb2009456e818100aa000465f8cd90086072c1a18005023a001c606802d06fa113e09b8d0886fb0304027411d99b233c434786870d120a1461b8271015224cc12b893b0dea1e04369808b0a7e350c7388d4108d634c2002ccd9068632fc0e58007181a33c456e818100aa1a3c343868b0d120f04644839f0166297c00280b9005a02ac24385570aba013c08d81a70dce1d9437c8faa81571a1c3448a5714ca1a343458d430a6e15d452c400599b233c434786890d9500060128687015600147388001086210bc08e8147805a0324783411d81921a1c738802515ba01540038bf30aaa010c0e58497023a04b43c086ed0e46051c7aa8478828f016c1a1818100aa001c316863d073a0df418281110036003c06681470dbe1d9437c825704da09bc03d8bef08ba08e4197859b040510be1a1802515ba060402a868f0d0e1a24142844f0a7609c405489330f4624dc283842f1986022c0e586fa889f001c34386890aaa1ae45f14431868603243438e71000e1a3c3448bf919ea141c24b8137046e0a0c64d893304ea10c4616400181921a1c7388add0302001c5fa8ccf195e337402184730a0e125c09b8001086300b40274001800e2fd402a8c290152022c36886d30efe1e0436486dd015201540a1823700021cf40324005815612040128add0302015434786870d161a241e08005195e32c463d8343073e02cc3f18a5f14ae10bc283808b19861b442ab877f0aba1b940d240058d16))) (q (q (ReplayFast.packedGroup 6 0x1740c9837e80033cf40004027803a003c1fa40258d1228aa002c00717f900060038001000a2f9c1158c66800b00040038025000a066c0008f850d1e009c03f8343010208bc11582210506342404282bf01121a1c73886350c7a16cc68a8d0d0dee2a42044c68919f20dec67d8fb30c3e2a52042c3430d0e1a246738d0f0a0e24cc1378c9e810301fc1a18027000a00047c2800701020214044821f17f902260038bf90d1e1a1c3448bef05060692042c007057e1552040c00717f230343438c1b04ae39c4040407f80023e140038bf504563342013c001044e001c1128bfc800b00140008007004b30041158cfe800b1a2c3478005078200047c28689004a33c46448cd9073e0d0c5328a5f01560afc0ce8d46804b1a3c00080050d160f040128f63004e0004002868b0d1e0f0401281811f0a0af40448343045e08ac110862d0d1618d433f8f250c7a3d4c2d9808500fe02e47ae407f8c7a18b42ce868d08c20eb403f85e11f9502266678ce318fa336c1cf86230bb62b6a03fc07f011231fc0548c1e811302cc0538c2c810b0114682407f81161b443bf86c900fe326c616802b04ea019203fc73d0d75009e00082b1000a1a2c34783c1004a34ac2438615043208ac04440259f0a001c5fc820d057e02b2002c001000e009c0008007004a00140008227000e306c0038f8517ea0d0c2f0868f0d161a2454a8fcb044a08641df81c0800b00041518f7d0002001c0028027844e3002012c227181900160008005044e02c2002c0011f0a028c113800717ea0d0c10e4001800a00040038be7027e319a002c00118c2010c6378059004a31a456e8c65006e1a2462e817d073e02cc00280270ada31dc02f847501161b443bf86ff1dd23f0413685fb184609a2013cc6918c2009c2388c6c804f02cc0be804300b2022c36a87730e6a121c34386170c26026c2d2855b00fe31b2002c025000231a4345868f0782318456e8c6718ca31740598c6f00b205f40218c731dca022c368877f0e8a1bfc1cf800717ce00147e0802718ee090c3108c74804f010c24086170c260ab42d28f36800b31cc62e80b3000e2f9c63780370d1a1a1c3458c710aee158455d842d093218941218c748003009402a80011a3632dc6748005033602142ff8f9b004e3f5405b813d023a33fa09ec5ff196e18f431a85b91a323dd42d6813d152104760038c01046e32840e3828f00863bf42d48394804f009c042c19b010a3f542038d18810b32dc02a81a31a3e11cc2838cff000e3004316863d026e08dc04280cd1a2e16847f18ca119d2001c600868f0d0e334c141826f12c2164c1ca40cd806639ba042cce9000e300411b8ca1038e0a3c0218d1d016e3bf42d28085055a1852042cce9016e32840038c0119a609bc35d86250729001600080251a3600140428cff000e090c60040858bfe33a465b863d0c6a16d469085db12d5009e0038c011a3e141c013824319fd009e2ff8ce90c7a18d42da8d210c4211b2002ccff19d2321465b8005061a001c60082371942071c24380b302f60a3c02180551dfa1d9c66980b302f60a3c021805501161b543b986ef090e009a03fc4d31e7d0016642817b00aa347c23980051fc6120467480b300860a3c04586d50ee61bbc6698027851e010c7d64005990a05ec02a8ce90166010c1478d1f08e6022c36b87650ea61b543b986ef0a0e17e4345868f07821a3434386891a3a15dc12a8561157629ec5c485430cba1a943c487830e36177c1a28e5b05ba081a000c007000a0004606844f01820472000c001004a1a1c002807f1ce2190431a8027028202140668319028e176c10a4147828e1a245308adf06f227fa0a3c6231a1903360028007019a04fc5f940cd80aa06040128add00020014343807f1ce2009c0a08475010a033431e8635038a090c2da8ee71a76051a0e2c0070d0e39c460884071811033631e8635019a090c2da8ee71e5d02160428ce683831a241a18380828334540038c1b027f030409b811d9eb6013a013c68b0d0e39c456e818100aa1a3c31e8635073a0ef40138475010a033412185b51dce04747a88cc105861c1c3ab86d91dee183a08ec2430646047469d8bd4823b1a2408e8379027e2a4208eca430c0a0702066c00717e63c8c60880430116188c76e40858336001c316863d0c6a2fe46588fb3046e090c64d85b50b3a33e42d4861f0b222eea040c0070d122fd460883430bc21c62013c39d0d0e39c40c68007183633ec6658d4f046e11a405b8cad038a09bc67181bd004e155a03fc001004a001c03f8c0d1a8e350c350811d1a8e33c465f863d0c6a082a03fc085000a00040128007019a020403f8141182a072c1218d0e8397330c31e86350b6a354431085a91e5e051e548837517a9050623a8add030218f431a85070d42125c0c4812d0396015400381410176070c0b2855d17ca1514067875902861ca437141418d0e210c0ab8f6d0122022c0e186d70aba1d943a9854480ff0094000800501020214066825700fe330c66e8141028e10ba03fc0250002001404280cd0a0e3bfc03f8cae84af001c5fa85551dfe3052040ccf50a0e020424b40cd95ba060402a80071836332c6a980c10086258c283849708f204dc11b8305195a06240e381c3040e157437887570dc21d540a18543019a134c089408580020094003868f0c7a) (ReplayFast.packedGroup 6 0xc22229c45306ce1da60da83be8ecb05cc058817488a71c3402d805d08a60dac07c87710156066c3bd87650ee5114e03080010e1a016c02f876f06da0a141438771056e07843b487731b62385467e869d074214c4396870b08a63e843e1477b8faa13cc3eb4773900213cc403477180b6017429581b702e51dbe386876f0ee213dc40047718cb20b6c02d805f00ba0dc43b28dff1b620c240cd8715086e02ac385872f01c60e8417b82710f3d1dbe38684f70fa91dae3ee85ef0fa11da63b484f310020dc43ea4769900e0dc43eb47658cb20b6c1b88eb68ebf005404a81110ece1d6408c80970ebe1a541b6836707221d923b3c05b00ba04b409480aa8ecb017c3ae87df101e1ef41b88dff04a2219a3afc015012a044408c8759012e018402d805d0ebe06d4058811d072205d434985310eba20843ef880f06e236c42298e148ebf005404a811102321c3402d805d015605cc07180f902521a4c29885250eba2084420882d0f9612a4306871107960f6c2624759802a0254088811900b601743af812901621d643fc875d0d261a540b94759802a0254088875f0162046438687e900b601743ac81730a5613cc3f74759802a0254088875f01f21f043e7865905ae038c1b382f70fca1c24389875906111d7e00a80950222046438687e900b60174055811d036e1fbc3b286950ebd1d9602d805d02ea1a4c3afc4f30ff21d7633381a28e430d94390469b8d360f123adc6670d5a068a3acc3770ff91d5e01c807a8eab1a4434581db83b60774324475386da1bc23a6c65b0d491d26063818b01411d1e2fa898c8e8b1e143ba46cf896a1b3a33ec4ad0cf914263fa85088e8700ec083459f8d561a7221ac5e1086901062cf80408e83017c15580a08e7f0a941cc40df81be3b4212cc28d039209bc12c473d831e036408c473b85be0dac105473983220d3415583908e6b02f403d47339d521cba398c38305ce05ea394c53100f205da393c3c50e4b0dfc2bd47238a5615d2390c2cb07891c6e07c820a8e3307c40e247178d5a1a72383c52704291c0625a82988dff17f435246fb8c863a8237cc2ab07311bde25782148deb1ab419e81a287ef01e414443ef87de004c1fb46f1817e01ea377c521095e0ad2375c2e106ad143e29e850e8dd312bc10646e786ea0d22371c15102e91b86256821c8dbf0d8c0fc81ca8dbb0b5c1bb83088db712b415a46d987ce095236bc36304151b561f382568da71c74754860c8d031a0442e46d1837a0efa367c15105311b2e2c380208d9314bc10a46c58a6e142a360c2ab072d1afe2c3858500411ae6326869c8d6f0d7c34e46b3837606b40504685820a0bf2341c0fb05691a062f2885a8cff0b641a5467d820a0ad2286c4a90a1918fe155834d0e8118a62988ea506ce3fea1b9c3bb06e518962238fcd079a39ea035c18d019201aa310c52b02ed15e66e485ad1b7d15ce2bc86930ae5187e0c7861982520442308c3290231183e25a851f0a9209ca301c58d0c9117fe297869c8bbf0a9416943b986d607121dac3b9076a1a722edc1070a5e05ca2dfc4ad0429168e31b81c08b430b7c0e245698ad2070a2cfc6c700cd16760cb81108b230e5c1cc83610b21008e05280230081166e296869c8b230b9c1ab456d86da0a1a1c3c38701410dfe152819906fd15560cc853e8a8f034408c4087832a021a2a2c49707e914fe1598e82886710cc36644a7816600a4253453b85b20d1228ec52d0569129e13884a68a37024404783968a33007c1f9451788623bea101ce8904051346328864b0681133e1598618899b065435e44cb8bda21ea032c02900c9132605f845d00f5129e03286cf04b1126621783a2892f0f441e78648891b1c4c384446b815200ac13b846a88f30324250447781520a3c01581c704ee081c3768cc700c911b6337831888d7014c79a414580a60512233c5bb1d35113e3448e9c8893014c7864295852a3a62024c4211d2101060208048840f010c103406980a601a212cc05704b1050e02a814280cb014c032443580b210d21fec04507f9019e02980668147192c05144458ef61d7221cc77b0e9110de3bd871688671dcc36d44318efe3fb2217c7330e6110b6399872088571d6c3a643cb8eb61d1a1e1c75b0e750eee3b4875e875b1da439c43598f0e0d621cac7650ea50e063b286e686fb1e04374437b8ee218a21b9c76f0c510d663b5862886ab3e543d743538cce3b321a8c05f094d0d0e3258684861b192c73e43038c9639fa180c0c91ced01ee02d807a85ff19342ce42fd8ca20c0216ec06108890b0e030844884d7017c135426580be0992133c05f04cd09a602f8268857f1a241a942bd8c9619f215ac64f09950a66343851885171a1c28d427f8d0e1472139c6870a2d097632685a284b719342cf42578c9a168212ac64f09a1087632784cc842b193c264420d8c9e133a105c65105fd072e3288302838b194417e41c18c9619fa0d2c64b0d05068e3258680833b1a241ac41818d120d520bdc68906a1009602f802482df19447464007800e306a0b6c00717f1051e0038bee8283001c5f1413f800e300209ec007183104760c4812d022102c60c481250d7902b622e84a2815705bc34d816c8147199c33e408b852202cc1cf82ba8113155c2ac84b50a3902161e186950775020639487428017002c35f86f080ff)) (q (ReplayFast.packedGroup 6 0x32de19581c099630b5c17a47f987a61fe24a4c5e90bd62522657c35b05ce0e0c15f4a918cda2a42656c9890bee2c5a654c2b70505329e10c85b698970ddc6254ca588fa0b72650c66b0b65317662e89d8893312643c74c9b83ea0a0a64bc8630bda213a070c3d301c23a2c7e64c9390c632462f38852991f14b422a847d042a12c42578fcc8d6f1a2435b4c8d88fa129260fc365183d322e0308e5d042a0ad41e680f5004132260a68174990f3f3423e8464990b13f428188fc990702741cc4c7f8a722d7238bc3650e2d2fce27e84eb16c92e4e5f98b9298fb006c00e826b013e3f32630c09b013a318263dc191072d31e609d867e98ef0074009810698eb179c5c64c7386de0c1a61fc36d00f230fa638c19b0745167e325859e98df17b45cc4c6d8cbe0ddc3524c6b83520282634c0e3027605d2633c3d51f99216e25280c902e516062c0865710b53196758853a98c712141568c6083bb07740e782fe98c309ac00f8fcc980330043c54c5f8c8618dc26d4c5d86ee264a62dc0c9094931562f2899498971b0c7574c3f85962faa351c65b0c021a8a61ccc39169d30ee33285b2987318045a44c358bfa18145d74b1f8bfa18145a544678a6e14e458f404988ce0122618c4df16d10b3e16782888e2f192c38b4c2d8136070a612c67f1d623e825a6c5fb1699308e2f28aa88bc7160430285e2983f0b2c1444c1d952a17b45454c1b8bda2a5260cc5d305fd2fce2f38bf2982b179c2f28b6e982300fc2324c0d96da17b45bb4c0987d630160ff825698031de4405474d8c021d325fec3eb08c92fe60fa825697eb0dd47964bf38bca2f1a5f7c1f505fd2fae0fa828897cf242c2f3891697cb13945914be389ca2c92154c1d5055209aa5e8c4e711ad2dc65be85ed16e12ef62f385e5159d2e6e47485ed11d92e5e16682888f0717f43c14b958bca179c5a14b9397b217b45e14b15930a272e4e585e5139926162f685e713a91f7e29587de894f196c4c2428d851a129a42ec48b10b914fe02d853e80d300ac034485588222152499c40f12651f4632787d0962306dc3914749854a1d22287c4ab0a1d2bf62928afc8a27064c289471b86d61c6a35ac5310d691fc60c487f096130ddc75d46cf8a4a1b3a30fc0d90c3d1b7e19786de889302942244abf80aa01646378c6d00ae318c7c28c611fee31dc31e8635157d14460c985108f530da43d44b078d561d7218fc0f9063d1d6e19e875a95fb05441454add80aa015c33f4ad5890e0ab40504abf8b5a16e43404a9b837a15da54cc5d105792a461738318951f045c2a38138811709bc0454a87950a2a1c2f785ed16112a1e5428bc10be62c52542c5e50bd2179c585494f929e17c45a74a7f8a4e0ad22e2c5cb0b8a173c5de485d88161072233c85d08cd012642e80491b092176207885c8a230384288453f817214fa103c1c70536081a53dc4af053129d62c5802094cf0e6c1cc835b06ad0d460ea835094cb038428a8ed08a27120c28985568c3303647ab430b81a20c2c30c4615832a0e620e6c1cd0435184e309809f0c29298627184e909de2cf252fc033009d216e42d8672900f16b44034a578a6205da517c52d041928ae32687ce8847115422186ef07e110762118417083a395a211ce4f08463942033c029014e019a504c643041927d633585b690ab102442a406984ee01a24f1c1c7040d261630085ae92d718041bb874c92c7258c6b1841b1c3d258e20784011ac124fe20684191ae924ee20784211c5924ce20d84251ca124c63008e328e8b1d14405492f9ac6101c6b348af9b0210046bd48ab980e1004601487b8cb221ae5208eae84a7094c7b4486582a20b9c15f485d8842109472b485b86b21dd242ac4031aed21462c182fe9073194441c42f98e160be2219c40f1c6103ae32a86a280cf019c21980ea864f19a419387ae908738bc2d68e3c90830e8441ec42f0f1d1ca61b6872890730dac734482d8a4a1a72410c5830b6d2066321864703bd203e1af82be900f0a7410448058d92041a400c02d0172013a30dc0930122186a288c5111da11ff61b08e688ff30f5432447f5811a0f3401e80208fe3049408947ef8bd228223f6cb150bee261a3f4c5e916211f9606485748fc717a457247df86da05cc31080d31da11f762f488d48faf0c8c1df473186b61cc23eac68906b61a723e8c4ad0cde19223e7c6af1d251f2e25883f28f8f19a419581a28aef14ac2bb431f863e1cea3e2c18b0e811f0e19d87ae8f8319bc26d47bd86da01e414247b986ee0e8a3dac6650f5f1ab40e047a980b6017c0fe82868edf1dbc3de47a386c607123acc099011a018402d8758879706fc1e2437b87960dea3cfc53108c11dfe2fb877e8f0f1ea42f487b48f030d9c02d805d0f011e1629386da8f070de473147818a5606f40b9477f8bd620623bdc6630611176e02d8015001a01742ed80aa8ee7016c02f82868ecb0da43b24771867e1d723b7c5f110dd1dae3b588650be21ed23b5c5e50bd61ee23b3c7670bda179c432476790a2179442a476583e20a1a3afceab0f151d6625284608c5312d413f44538eb2005404a81110232016c02e87670ebe18a422986930d2a1d92314c75f002a025408881190e1a1d6404c809700b601741b7839106ce06d431487710156038c07c876b0ede1f1427987c68edf196416d82f7091a) (ReplayFast.packedGroup 6 0x23404a8d169dcb0184772425383320afa0a3c16d0002094c0a34ef788fe1562595c14f16552a5e34e8a9702e53bd6044828a9de7063c0894ef1807e3a82041cf01010609c47b44eef85c2082a774c18f01b20442773c1911da10fe60b9817700ba0fe40698f7f007a0004772c3cd004129be27e84f714dd3b8e1618585079a095a770c2ab04d5094e77c825287f3007c00d86871da20fe404e8edf9f9e0002361c319032a044a17ac6c305e93aae32386451d5533be0478cee9a7734ec13f4d419a8e136a54ec18902e11b7632f86dc949f2a741b88a4e98cb0dd41d1445f887e117a16ec525097a053c16e8c019a8e09fa16ec52518ca0a6416e814f1d151236658848d0db927b60a5829884a30944600466d8cda27f432448e793da239a151c2a30b690bbe27e82ee9a7f2aac1ba8a70967b03743244a6385fe19142c2858705fa2806079802085c70b8c172802093fb0ba44fe44c9807213224b9c97309e2254a4fec2eb0041239e53183791401231e70b85631bb5119e23388e68d4f350469f84ff16790d261ba86a713fa0d2245cc8b9118d3b7633784b905d6192276cc52f1cba008407a82b49daf01e43cf4b2d81f2072a4f0c37506ee2782459c3711165239e590853d1659239647288f30a7a239a6abc4f11aad23c647d853511e1294e59d84df16cd27c6529837913e127b61bb837513d91aa61ba834513fa1aa22cfc52b0b3d3b3e049809d03853b360c6855898d706cc6354ec983160e5a70dc53108c53196292827298033e841ba8c64965712f414c438786da01e40fa828681d730040754385870a0e1a552caa509f2137c4784aa5965613b447148c7918e2aaa45ccaa509c22a9427d88b89c1f13bc46f4aa5954a13bc45b4b7d9c3613e47074ab796aa246c2718b7c918f2adc27188c69d6f1184312843b1d0d21de27b850310ed237627b850311b9235e27b850311ad2c9627b84eb16493ace2758aa49c372ca427688e09c1f137c477459d8b3a136a6f1cde31c1e0e7c70d4eb18122023c1cc4eab87ae0bb2754c5c117a51f5e35781bd06c20e0c3eb4ea78a662c22752ce8f03893a761bb83a08d9f15243674e9b8cbe0ddc2fe82b910812bf641e86a4871f0ddc24c8c6c871b0e341c78afc99df024c2ad4afd86c233bc22781511d4e028421e854b15f93a662278e9786c214ac344859e9d2b127424d80a09d2714bc15a44ab86ee12aa748c66b0c9229d62c48a748427162c1094e8f83d207dc01049878b1216da35dc5f50bda179c4c340b7816e188c14986ba997b13ec27088e68a130ddc2fe8cbc872b018c1ca854289571974255853d0a121a9a6a6ca2706ee2e2252bc07514ad30d661a8d4d176d0bde16b80e905ed1bd629786f50c721a0a746c52f0b7d113e22789769d070cfc0d2497792ee17942f585e712f139fe29b853916bd39f65848eb31961239629b853911c939ee19681a28e673ae439982f69cef00d40834e7181ba0452737c483088d398e25b86489b63137c27c88e69aaf139427f88d68403040410082fc9aa700e40ba4d518bfa31b26a7c32b0349113e4b7844f09e2253a37cc3570df20afa6a6c5fb17613526150817a9a8f120c16e4213842616da687c1cf1a1d351619c813899e7004400f83f0928325046794d4387c6095a6a0c4f91a7d253e4a785e50bd625425fec53100ea2ff24e3c531002601d41f58c86934b26944e384f11355269627e84f7134934fe48084f111c134ee24185589a6f179450b4d2980ba3482618cd29186134c6176817a986334c427b8c309a6b1cf40b84d31964213ac59e4d2f9676179459c4cef80ba005c6774d2b8192333a694c4f109fa13945944cad8bca246a4e0c58703d6095a37bc01b0231113e656852f0dee113a10bc5b70b66085c30b49af935e270429a89b8935f14e429b89ae9a4f173c4ea4d238a5e0952690c2bf0302017c1764d1f80ba017c0c04d1d811a02540e185da85df140c27588e685db0bb417780209a37017402d81749a33161c0ef4d17838605ca227c52f089e085267cc17102ea02ec0e1444f8fda12c4323864306c214bc36a844f19f2321e64384629a2b118c05f84a49a1f0a841324d09879a0b724c5c98b0bd6343a656c3e70fdb1fb42f485eb0bca251a4b2c965173217ac4b349658bca25924c4c9890bd63b5a4a4c949195924b62f585e5125933d62978cf4999703ec66545d38cda08642c185d30b6925be684896e9083210435249418bd617a44a04d0f8bca263a684c5eb0bca25c2682c5d503811ed62ea87b4861b1754186498b97b617c44c5493d95b617c449e4cff8a421bda4a2c3cd05851fb63f685ef0be2251267dc5370d4526265ec85f1131125962f8896492ef33ec2f685f112ed33ee5e085f5130d33e60b0825492df25bc2f88bb299eb03ec12a4cf395fe17dc4b74c7f8a6e31fa678c3771f4933be1ab82bf05560992675c41f083210347274ce98a7a2d8a673c4eb16c5338e1e68ce1807a0fca66ec58703d60bfa66dc66b0c91335e01f803b04193356325868905ce19a43244cd385ce06721d2c2b7074933461e984da999f14c47644ccb836a05da3fec6890ff9330e01f83f4952308645484af78bd22bda660c6670c9132fe315862f0b650d6616b866106b11b2e12e82ff07d61b2a65ec84118d932e62c18ca78cda329a1d2c19b0749))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192c328800b1206273a005c6510c9a13ec3a3888c800704b4325864f0ca2000c44585031355000e001864d0c96193c005850107f9002e096800a8007000c4b940e58bda2cea001c12d0006002e325864f11c2193446d85e711b9000e09685c901c618cc34c864b0c9e047c09080e501ce140c5ac800310022fec5f48f6b0646056c18782bf1a7e2ffa001c6970d3205d400183051dd1000e34b869902ea3ec47d98c1717c208b411c823f0c32014c5f88bed17ee2ffc021829b0016000c1034fb3847a08dc121822b19ee32ac61e847719893ec66888bfb185e090411d822f19ca327423b8cb29ed7192c3288bfb1ed62fa27d7cb230bda2c9a7d6cb571f5317b45a34d07837a15d2607c5ed16951d1e32887378bda22421fecb450bda2d521e3c1b50789082612083c4825b04b402587470c9e19341fa83cd025e0f1c3258c0f0bb208ec11782410b4a32746598ce51a06341c0e3828f08e2082439b83fc981f1724096812f1a211d1e096812f1a021004681412d981e3ea409687469f57071c4d2c28f04111d1e3a38932825b34cc09686990c9e19341f7845d134934ce210840f1a653ea66078fa5881e340a607cc0f0b921d1c60b4c0f9f4a2fb4326864b0b92305c2ec85a50c9e0fbc2268bfb045a08fc5f88bf7051e071c10486ed198e01a45f08c0f180d3e962e48c1704722fea607c64d0c9e10042038c03181e3e7e22e83ee9753301c2038c0e934b038c34b817692e719343278b3b0bda2cda2a8c5510ae9224e34b8691036206642ba47478e8e3494680840f0486300a3a3c4010836340c1218c068c431944325864f134a19344b981e3168a13c45d445c98b923e947cf889301c61a5c32686990d22192c2788747178e2ea40db85750af618842a780bf0946115c22e8e1b0be225ea3a3c0e30d2e1a64348864b0b962ed40db85750af618842a780bf0946115c22e8e1b0e8d3e7e326864b0c9e3e7a7d2c64d0c9e246e27b85cd0b9e2d0a449c89309ee193432785030b9a236a449c64d0c96193c48d88931f3f2d142e58b54912703a4449491b8c9a192c485c90b0b96246a449c64b0ca213e44494f9d86460c6272dc4fb122135160da8d4496e31a5c34c8176920717b44ed45c98c9a192c5b884f70c9a193c59185c9164d23c627d88e891cb2394478890299530dc472d83a1049a32a22ffc64f06da17fa28cc0110a313e6e47e85ed11fd3da629683e7042932de3348cb684a7064c129446b873e0a442354f37803e005c00883611a613cae2978f68805b00b47954ad99dbe0f34000437d8f0a149c1a2c03d042907961bc82db068900262438ffc800709dc054800900061bb47b7837d0e0607922d0c31d0b41297602f82ad1e6d084e3358213130e00824fdcad914ba0de44fd4f99855a09aa41ec83d0f711f963f2857085f70d8c17d83c48e0b0e043824f9786ce05ca7c9c5270ae93e4623e84a29f1f023c04e84a281bb037408c4d0988fa34227c1c00f1f050d1e16d83469f13065c08b4f8780ae01546c74f83803a0fca7c0c01f003a0bc424b4f7f88fe128a7bec45509453dee060818903853aae755817a9ef31aac2bd4a9d953a33e2779c0d91de53dd601781069ee703040e14c198b0630627b8c80104893db60688114870b0d6c14c827f09060f341c28d209ed706f41a04f1b8d56028a3a8c6670349168e19b81f90ea2071434a85a305fd1d4632282fe8e770b8c01080ef041516be082873a8a87190c14c827f07aa351a0a1c54302863c6c3a8437386e616ba7b4ce5d042906be0d7878d871602121ddc3bb0f193d8e1b18f629ecf0c940da80849ecb0c6c7614f63863616827afce8709b53d7601f8ee49eb71aac15e448d8cbe123275dc5ad0b5238c23afc65f0ebe3aea7acc06b09b53d5612f844e9e63061c02e80c91e610ece1a184a487530ecc1d4869c9e9f3d3c3964a7b8a4229ea7a9c65d0ebe3e927a8c361057d3d3e4f582d985b20d1a7a5c4051ca93d2629682149e8f35742d68d629e8b282412b400b838e002c1034e1b80f2386a596c36b16591a0e297868284030dac1004a9b8d5e2a6a29fc1990a7d01a6054806896231aac5884065814e01920a0c51f02812cae2928b2a9ddf0d7477747f181a21fc273dc6690d5639ea54cc66515313d0e1b6859e90a307d44284f3f805e013a79dc5d505791c661b487189e6f03247c54a07940e17bc5234b179e6e2f642f78b169e6f17942f48b1a859f0a2414382c704d501b603682ce9a2f017402d8d169e6b016c03084629e5f0174030827e9e5b0f9c7504d2986c2017402f8095012e1644694410982120082795c0b900f51e5e27e85030f2d077e10881de9e530d9c0de8620898b12a42624f258a6615d244bc375112d3c8e25784b31da1062e360818b032205ca790c52f1a3603ec68e4f1f8b0e07b417f40d781ae05d20eec1dd04d53c563798000985b02446164f13830e3b42788c17702e6034c3a14f0d807a041a570c14f01da05d2527ca4f15c13c2e010814d1a410f5e25b83d69cc719bc7314f0981f606dc2ba80ab0a220ad2783c18b0df13ace1b5817702e603cc780415d8a9205040ae85748e0313dc75941418a921c02041c16d01060502782c0fb0ddd3c0e1f284b104193c0602e80209dff062c28d81c29dfb017402f83569df71a540bb4ef99c2238943508e289a2f) (ReplayFast.packedGroup 6 0x14dc4da89bd0d0e12d44cb872f0e562c5421b8e610c9a25ac4e8866b0b06192416a8308932f03644e1855f07451d6e06c84e5138517262eb8e82858f1d6c44740d9858e275c06c8997067e17244474997858e265c4eb40d981b20b1c4eb8d078d56068a06cc2c713ae199c06c49979f8e3c6a2e4c4ed1369151e16d877a81b30b1c4eb85c9032e14ac2a3801d01b203444cb852b058e275c355864b13aa17c434e836d123d265e343868f1d0e05c478780008a8f044c73d811881bb03742a382b48e4f1abc29583670e4e1b42163c9d91a4e0b1a3a2c52b1d590b1e2e485330e8a0dbc7e8899706ea266435781bd1a120d9c0de852b0b9227542f885ef1a0e247c4cf8687058e01e475b807f02e53f463448d0713aa172429980eb0c0227443a285f9133231742e98b148b9327546d885c90d56275c7e884f7134d3f464ea85f1123e1d1c58a4fcb8daa190c7b445c98b921c8c4cc4d079a0e2c527b0c4ad09b5341e32689d50be2247c7b087ce8e4714ac68345c993b2275439185c90b76349c4eb82bd0cd219944c989d10c020e3a2e4c72313aa27642e489d70caa19cc3be842f0be2319448f899706be1a242f78b15133e3cee3268e668b9317243328f3a8b931c8c4ec89d113aa180432d85c9132e17c42f78b15123e267c3268fc98a521ada391c19b0e453f1e2eb8b149f8b0cfc1a14fc3836e15da7b0c5291b6317bc4cf425b83d6096a64dc3650596326a5efc7e5094615c25eecbdd17a618145ec4bdd8bfa18045e74bd797ae2f7c2fd8bdc9aaf148c21f83e308c52c8624084a48e071bb47b78cc70e0601a42f78f608b17162c13542f181b60bc21ddc57d0d460eec25348d789d6235a46ccd571b6223642768b209f8302c42ba40c7818e070a7dfc0d10b3920b6343882c9f7b175c19343d1855e086a185c3630666071431d81a2825312b436d8215007a0fcc00e83d1079a136c0cb81291eae044418580010fa13ad675a83069f7714bc0bb80ab06c23c8a23ac3df07ba2b921e4c47507913ee600d801f19e61b2c1fa4fb5807a15123eac6af0fa93ece0b9803502e13b0e35f81fd04ad3aa61908ec293e7179458e49ed93c227ca2e2c5c513da17342e38bba93db17147548bc68a9b15344f64fb18c5618d43e74ea98b1e17147544b2d866a2cb212dc6bf04b53e9e1ea82c29f2317cc2f38af89f1719a40d2436986d20b8c17e4a2f87d228ba232c69308c93d961b18f6300763d925cfc36d02e12ca62f68b9e8b6716242d945a186d207c42d0431b86c60b7c7b1831b1f4e0ef2530ca61165213ec2808b20965329845b48a6109ea2ca27bec53716cd3bee29a8b7e997b2e1c73f8b9e97a317b45b948f591ea17b447c48e197a2240447084dd11dd2f465e88cbd11b12f462798bd08da31abc1b386d09deb032c73a4d8d895a3da26c5c6891f2a0e5a342c36b0d0928c62f68a309b132eac2f68bb69af717b45d54d598332156269fc52f00ea0fa42314d3d83ea306244bc4591289092e44b824b06ee0de44534d0986ce0f0266dc6931df510d61b18f6487930f2421a4cd380723b92664c05b06c201d47854cbb88b21d5a569c47d1ef92a362518529094928fe0658a8c93f728fc4fd8d58952714147e64a8d854e3e2a4fdcd8b13f610346c64a5b83b609aa527c195023110c60be82910861291622a8d08852b09bc14a4a3f881e362a4fdc2431b111a9e35389f989ee140c27e88d893d327ec54983711489279e51f8ad306e22a32459c8b313f20de452d48b386ee0dd44f348a593f60ddc1ba89e88497225c45988c8839b07341254897912e2292473c8e7149d29664fb837914b127b629289ec9573355469c85ad1989226644c85a90b5634f244cccc90b4e32ea0d8c1b10ae9225e44b889893cb0dd41bb89e48f87155c3e180a0955b031479f4a73943629cc1b88aac94f329e451283711571217e20583ff1af52146008801f07e91dae2568cda8ecf0414669418183021d9a308c611027106063b581810b76171c2e7885110bd334e1b5852f1a35299e07c8d1a90df07e460c476580b6017c3b246eb8a5a0f9c79a4097812e02541cd86ea907b20f4584486780c2016c23047c38d0e026404a806100ba3bd23b7c6930d2a345a229c05b00be1a5414341818302114c69f831d05be1c643b74453833a060220ec63b0c8a16ca0cec35d08a506060c0886f0bca219a0c0c5bb0f86107419f8a67012e025402f805d19a60e640ce81810c761a540e04cd380be01747c88cd294cf16ec6a78452883b16ec20e85db0d2a32dc04a8015022110762dd87c3012a023400a81c31e36044a208c5bb082210723e1c097012a017c02e83270f861bac31d8a669a9f19a46a74f918cd2025c04a81c1072e1a541738efc997316ec65c4f6b812e02341694d3f8cd216ec6a74d218d26028a375c45300be01743754c8f80be01741af81808dd70d6c0c0435d80be01741ae86ea980b007c00e82f097cf07c45964a098a5a0f9c50486d495fb0a1c8018288948306d407d8728939f0d7c4e782611a61273e01081551a4125ce21e854b04e5240e1f68c049117161c0f686d48e8f0f9c363c6b5191e386a2e4c37515fa319222bc6c708910ff6060844a840f16e42ec412d9f8616d2005c659148232c2001c003025a002c07484f70c9619345f340e788ae02fc7c8400b8c9a)) (q (ReplayFast.packedGroup 6 0x6062e781808e4b14ac39241818b86060447685c7169523b62e388ec8e4b1abc75145c399720c2a0c0c30b03021c942e1890f09f617945a4490f8616060439285c30216179448747258616042c0c085c71cb62d2a2e9c5e50be225fa1e5c9150bd622021dfc5e50bde2c3a0c0c64d0b76160c10c85d3130e266476e818083f707ec0f58020830306042dd8c1919ba07ec01041bf837e0f2c1df87250ae93f062dd825c93032f342f589809f672f6c2f48b1c967713f459d46fb87ce1bec7b44ca787c63a82365c25d07c61b2a591c535176123c665388f1164523462f988d09997147c34e407b801e01ea5d5c36719952e065d58b809f633ecc03d8f969f33193c324868d05693e2e3278687095e19227c3c34500413dee017820c81e314b47b882b5042a0f840784f718a5a12c472e80f107d209521a2c345056932961be83f314c523b62708b7486171734185466d9b163b7a280cb2709f623b2185c6710b8a08642e78ca50a020c2c5a1810b09f62422185c5bb130e19bc0c0864f095a1e141be830b0cda26642da4f4f9cba03c453f4ca789de138446d4ca58b9e13ac5b74b418bca2d0259bc1031db125ce19187268a97152c13989731536110465245018a022e9c2e18ba31e9e329c59b810b09f623f27a7cce70a03173c7a7850112113d3e2e784f309ce2d0c3868b6e994f14bc0c085bb194d298607a8a60994f329c18586da95230e0c1918a9095171794545446f88de1b0a4b6cba70be225b2748c4b71d213d2e19c87269e630ce41e54e8f8a623a3a792ceaf01b13c862938fc10f093c5e294857a9e270db4787c0790a6205ca785cfbf0db51d4e3b387529e130b2c7b88c1e9c9b393403c8eb49a131abc0de8d0887971abc1e54727837a1e0439387229da703e47694eeb8c761672769c52b036e063c0b84ebd8bfe113a75dc4ad1d210b3616282cd01413ade0c481169d6b14bc37782b5096636166c281749c9b14bc37782b504aa12cc25883f31c9a00e46c24ead9da23e5a753ccb11d5e078407183a49c9b25e41f943a58e520e941fb4c4b86da393254ecef3153925ae7748a9c8ea714bc0828c4b05690b46297896b0d0603ec0db8d230af615d401c845d0a221d4a111c2d104453a3e03c87290d6a386c79881749d0f03e43944e8383c2307a727c1b71ef1393603c82869c970e8412682b70f79381e05e82d28dc70d8437140d784c214c403c80d7079e0f4c23140d786c2264c010834d01ad361678981769b030f847a44a01820228026a9c01b04c23c4a089c0d1022524d6357836712691a1608286850c8e0ad2374c5210dd12c2e7ad863914fd21961b088648ea705c43a980aa87ef0db41fb49bb820a0dac10e8647041525e601e8d5290bb25e42fb8b0a881310246c28f4b1cad102642e84091b01172633385c89363393472585e11c0d26be4d789b1137538fe357857496772ed427b8b3a9c1f0db41444d9580a601646ca435f86be05ea530ce5d0419238653088e0978717945e14db18d0e1924694c4bd1a5135de0db852b173d34a625d80209a4f15ec0c68570996f175c65b4ce98a0613ac4764c8b89c2383a56ac05f15a931d651983fb143d2726047809d094926c64e4853d13612eae6748baa8b37193c2cd4c5d9c7e3aec6fd49b9937213844d64bdd819612925ebcbdd17ad312e32384b109663a3c342449989321d32606c19309063b4c00e8fce97eb01e46434be782762f9a5f5ceb507451f8e3f18b4e97cf3d3c1d14b7d98963abc0cd87090aea3984753492b874624ac40549a18bca17a44d04b3d8bca0362590ca9514d717a45354ae58bca2a9a382c1e703e6008215dc0b305761c140d34a63895a1c1a523c19b1e490d1e1b88346947b2b8c2f28ae493cf0cac3ae49078bae2fba46aca3d0bce291a467c8cf1212179c48a48cf8bda1794483429b919e17b446a429785360a5c6f549d983c22fd2459c8b313cd217e31d86330c82191c52d45bd982a303207fcc75173103c607880ff00410eee2de83ba8813102442f476b8c9e1daa2b4c18d0ad10b7600d82dc80db0d9c03649d78ece3c821fcc68907f10576295815c93ab032c59047238d5e1c8a4e8c5291f61270e1968f8a8b6719ac2d940839e2e020a4b9c51f12e526f619a8be6936b04ac7bd49878cd6261a4d3c4851fc106be19281ae91af006446b499f80a63e1a1bec4ad06f9063e0c78eea8b47175c2d149998c6a18f42db8612932f0dac531499386c23c2a237c2eb16790b3e1b282ce816f11bc05b42dd801e0b721fcc68f07f125ae2958f0882bb1a540ae491f8a5e322a0a3c689028d235e0068d2888bf148c22f424991ae2df2070c51501c107360e68248911f00ec75e4459867e2c1a1d8c039079a11641f943a7874e0ec434e475b8eb6103c20384011aed1d6e3ad841b082635fa3adce4f084235d22a3c5270d5615c2185c10301ea29d2163c6ad061503664ea80d913860b1c4eb854709e6269a2a3c75b136a36c46c68b14860f0dc42a342d5886e0c1a163c75b136a199c06c89c309fe223c4ea82c71f8e0692163c2c713320cb416a42c7858e1d6c4da478f86ce06e616881b907890c260e78f98858f03644e184fd09fe0b1c4eb42d59326317416a8c5d13b2264c584878f162a17c42f7842f0742247c4cf82b706da01e45f542d593b2197c06c89c30a72) (ReplayFast.packedGroup 6 0x31b45848e650a823a741d180b30526145a1b4c00b05fa13bc07e80ef0cb20efc33987770e160b8c6bb89eb02760d1c534815115f22bbc2558b1885fb03bc32c83bf0ce61ddc4f584ef01fa002c38582e31aee04ec1a3855d0efa10bc3ba8e61023617bc4308863152a2f6c0a8837718da2c2474e8b99074611ec05982930a82145a07ec4ef001603f438682fd15fe13cc57142fd801617bc5d984ef01fa13cc38687e285c7038c07c8f2481fb03bc0058659077e19cc3ba8e6101fa17bc4f484e7176503f657f8b1919e22bba077c00b0cb213bc1df80ef036e03f40058a9f0bde2b6a077c00b09de03bc3868aa709e62b1207ec7010afe1ca2077c00b1566139c56284ef05a21384553400b89de03bc596800b0ed6179432c83bf0ce61dd438985eb13161b7449040ef92ee002e07e836d0c1213bc077876b0c12002c07e8d8d0cb20efc339877d085e1ddc3858ea70eea398427b89ad1aa226a207ec6090ed613bc4de83bf0cb219cc3be842f0eee1c2c7538b1481df1ea40fe80fd01de323c1f182e283fb07f417e83690c8a350a1b4c1fd0f520bf41b4864518111dae0058609177a363427b8c228c1712b47a446098cb22a841df86730efa10bc3ba8e610f061574277811b0bd227cc1bb8c6d1612354474e892b0c16182440d881d01661daa3c1c5e50bd213f4580435989520d62380c1b71d0d002e00584ef165a13bc00589bd12ed002e32c8701077e19cc3ba8e6109de21ac00588a70f06222c2708887136d229e00589a08b0313ac4f4400b8cb21c041df86730eee1c2c00581e110d61df421785811f963a9c4a7489b8ce230c22c0c6590e020efc33987770e163abc071886b09de160444d87ec914313ac593489b8e7a35da2c0c7ed077e16042f28e5e8b031964339877713d6002c0f0877d085e0db4654870b1d5e038c16b87750e261a0c69189d707da160453548958bca23b2445c9a9110f35444dc486b92ee2c5438083bf0cb219cc3bb870b0efa10bc7538a848fbb1bac4458f711ed11e0e37583e71ed227047b84701956213bc38082d18f061a541b082d08f9706dc295836d02ee01cc39486830f96348a3c1c52b036e03ec69a476d965a13ba30ec4af180229ea277c4ef0c3a140c450476b82fe145a30ec65909de0efc28188c30ce61df421787751cc224646368e9d0c3a24522bfc0d901c621aa277c57f0ed615fc281876d09de36342f4889a89df15fc277476d8afe140c751476b8bca2dda277c5e509dd15fe2bf85031d791d1e27588ca8aff19641df857f0ea61d1c33987751cc2140c27b88e31972237a3a3c57f0ea62e5a2bfc659077e15fc33987751cc2140c3a383bf0afe140c32c86730eee1c2c3be842f1d4e17943ee4747912232e444a45819cba191c40c8261040a31cc1af457f877e140c2bf88a7118a1e0c464457f8a06221c16b8659077e19c43a388b7117213cc45e86cf11762324254880b0b021ddc460876d0afe34f445f47478a06231475d87470bde22d22c1c5830ed53ca650486d51e47040c07a86be9dbb1ad47728ed694d717945354ec380fa00022e3c63b0b8d2ab655684051ad508063d482009d7b17941e547ef8bca1fba75dc5e7117d2a862f28aa0903339741308818966f14bc12b8f451382161459b4eab92b23a962f88b7490ff21fc2f889149d47179c44f4183813e060a74fc6891d791d9e00b8e9e8e8b1abc3a241ef8ece07ba727c52b1c9d1b8e29286e28ad303242b442dd803a0b721fcc68d07f1329e2c28ca69b2b01546ca40258d1e0a2401282868e070a3c38143859e5e0e1268fcd1f1d55060e04c8f588287060c0a14e9f80223ee2218c0b3086134c6791868299a3199c6684c8f8f523b0a4e7cc8f139d28ee68f8d3091ab23542f68a3a9cb7389c71883ff1c712e5e27b8503116d23ae28184eb11d501c60388b969aff004c03b803d190d322e1448c8b050d35d662583f719170b141354b3b89ee140c471473b8ce22cea19ac4f70a06237a171c33505c61cea10bc43b042d29fe72e8a7e98ff06f42958f2901a63e5a5dfc0fb0a5e2e7a5cacfd9022128ee2f28a3a8cfb14bc33e4b8182b215ca39dc73b00363a92550c5e915411be60a886f88e6b0cbc393428185021cd25bbca1709f6228a5a7cb95169d265e4cb8a4e8a03322c2804b4785b60d2a277ca2309de228a551c36505963cc2536c5fd177d27a657885e916ed265e0688138923731fc5c048a5914a27a2342cb4709f624322e1caa306e229b2080c10103ee07a42e145c78c8e0b942ce410186d60ee40e5810105c5170e1b58a0105c6082a100c99705fe191410043bf9236171c2e785cd17761a142dd85c303ea09741f383be8d0b246c2e785c709ee2d2a2e1c5c71236170a0f7c52f020a3c0c34282b5096607ba48dc91b0b9a173c6ba84eb0a0634f45b7870d121135d63f685bb123625dc2c18f2c965b07e459648558c9e3aea20ac801048d104620888551aea10546bf491b923634f44a7c4f7129d0e6e7ec839a99730ddc37f4b498e121c4c74f48db8a0613dc46d4a3d87ca3b624c0c36d0d7125fe04982d28fc728f42f787e28fd3008435f8e628ba7268406c45c38ba626021dfc3bf0fd22f320c0c5cf03010c2e25981fa8303171c2e1818106162f344bf83e70fd125fe2e1830b1f8207d44c0490f849a326a476c5eb1241))) (q (q (ReplayFast.packedGroup 6 0x353455d4061810605a40fc8061066e002c2d78201047e0fdc58b4331910a13ec4aa41698106002c030833702d2020c0308337001617b45e142fb995a245a172c54d014106460bd839902f606441ab42e18bea2542158c501156d085e06585df1a920b4a105c377179507de2f88b5483df29242f28a4c83d316fc3f1406186d601820e5c96d02df17d42f68970827f062406e41179f12045c0c485748203065c54740f981f20de41bb8a5081f327741ba89ee81e73234231406180c205bc0fc82e101f1018607985a300c203e638c897680c3018407986410b3d03ce07986130106002c1c9843a81e703e4105810501e61c6c03082490d560da207cc0f300c2040429580f9036e34d2080c0f305ca0452079c651027e1a241ae82e102de3bbc08081f701e63a4209fc0610a56072c1dc871b041607a40fb80f3027e0bec0808f0100b602c40b9413f8396082c07983b903ee07a44378061160e14ac041823b027e006402d80b11d6504fe1c984170016239c09f41cb8cd6018432381cb0a92136a0e5ced30b8d071604f8c8281cf12dc660406180c20b8438c844e80c3020c0308101038a14c40e54061803e0ac40738061194e25da030c2b1003e039c03087a903dd07c62e78b1f1871039e0f88d7480c3018407385b30106002c10b841d0e361c0210bc589042d039e04180610562002c2ea88e70d620e4c07383cd000220e2073c5d50b1226ec07383d71861039e2ea85310026007400c80e718620cc4117839a83df17640f78b2d0d4d0ac615885a3150d0ac6041800b162d085e2ea8c3a83971d9426541c594ce345a030c1cb01060e4c0308001038a1ac441c4061838a020c03081010016121430b861305621b7c2ea8665042d1b7e041839311ce1ac441c8641133204fc11d83b8858f2a245648371147107160e281cb861a184a0e2c6df0ea6071438c864705ca1cd20e2c2c70ea6072c0e280f30c8e1cd631d859d11c11b7e4de8b2d050119f633e8a788d4b004c00f80611b62111a16ac65f0d4a0b543c5467d93da0de44f08a548b9f2d5c5a68b5287bb33ac1ee8e55080e39421eec4130802395a1edc3dd07b62d122e6ca7313e20dd41bb89de842f162410b44cb8efe1e1a1edc3db07be2c321eec3dd07be2b9a05ec0bd099622022d7c00b131110d621a890a85370a6c2f785f3121113363438cca8877239c5eb8e1c886b173c2e68908877b027c4bf43a981860a221b1c09b011e0b4a197cee9099a0afa193cc4117210c7e2fd8a6c863734ec14c42fb972a16ca163c1f905030a042f885ef0bda250a140c85d0be617d44a3419d931e17b44be4169978e179c5ec40bd8be217d4484408381061cd40b440838c821a2c0418363065e2c4c10582330c0e0bea041c2c706c61944197819d1ec63d9404181bd0f0214ac35789350da20e2c1c48a97017a0a040508e950a9e2a6a041c2c7033a0cbc18f84351ec605a41de8327046a1a2c1b1808302ca1f2a0b4c19d058e19bc19785af0ca210d47b1831f0d4e1ab4193831b046a1f2c0b483a8833b067421d89bd08760cbc16381010e32007425b8eea887725dc36f8977058e03e42e38ed4882f19442ec8e9102010ffe4bd85cb13190e6e3358a750b7105b63448d0902da0e6c7bb43bd8cfa1a9a199c933127e1db2198c33107fe101420b8e468663390c6b7840b1c810c0e43b895309f2220a163c363058e0cbc181833106661f2c11982410f450cce1fe87ae86070cbc3938303065e0b1c1b184350396082c11982e50666293c0424333836a0ff2181c0f90fc50b1e21d86ad0666068c31a8303058e08d43e583630c76082c0b4865107520ef221dc32f08761c9c3f1443b81f23512073c9c9093e007421f80e708763b4442d481b8a5e14c41f743ff9ae20ffc6b948159e921bac72e47e385de1c022d5c5270f9d16a63f185a90b5638ca3f1cdf30b4e37f23eecdf3081637da3e5c36306661ab41e247af8c0e072a3d1c3330f5e18ec3d14783807a0fd222dc45b07dd0cc6198878306051ea62d1897688232c945bc84df16a109ee13d8d0e87370acc1cd440988221022041c08307791e0e11d82c68edb24cc457476b88fe15d2219c4331ad51c0638084ff09ca23ba380c90109da2da2378ce3b1c6a1784701461d927624ba307c3e7093d15060e38703134913be27785408c1314e4717457f891e2c6a2a0cb67176e14f465e44ef9cfe3bec65e44e7813e3b12270c4e109e2137c5b244e197c62ce21b4c665066e34121a3c6870a4a1ae217ec6bf13fa1f42171c7570de233bc2b942d18a0613ac47441418f0a298c30781410a9229145c041fd81f61f2a07ec4af0c3a0f3413f40ef87ee312c1508a5a8017002c07784ef03fa03f427b8a1483fb03bc0058a3509de07f4510870d09e628520fec00b01de139c51a40ef81de002c27b8d3681fb1c3416840ef801603f449684ef0fba03ba07ec00b11a903be3f7800b81fa002c06c80ef127a19641df86730eea1c4c36e898a81fb1db44bb80ef8016196427783bf06da03bc33987770efa1c2c4f5842f05c603f429880791d4e05d406c813b03fa0d1c60e87290a620db403c8175029a047477740fd89de002c0778659077e19cc3bb870b05c61df421787751cc21d2c4f5811b01fa35dc2ae813b068e0bf440b881514d2054457c83690e1a2b8c58c84a906ee) (ReplayFast.packedGroup 6 0x15fc35785810e4225da2c0c1bd0aff3afc3f14573809e297c7bd454b8bae353a2a1c6c1157a0a12280c4830aad13ce78f802103fe1b2a266c6870a461c5a25dc187018d12460fa864d19363c247c287ce88df149c7a78e5d07ca085222fc52b01f61b620e0c6690d56070222bc6691a0d114e32687d4874f10fc1d3430b84b63f2c1858f68887713c45f241af8b2a06ba20ec60117890f1e7728460874f12ec22f85231dee09ca079c0f3093d0e2e3fc82c283bf14bc0818979043901ee35789350da21e3c164838b03be01ea1cdc6690c96190c323846e85b73bcc16d831a84ab096c76c83e9020609521c4c51d07e6087218dc52106350e16248857f17690dae3828818863712bc18d433584c23cda17cc24104760fda171c00d00320fd479a41e780360ba410886c2839f00cc1fa40758a6201d4608416f83ce07cc530870482db002c01bc061077e0d9c172816f0c9e1aec5208079006e06f42d5833507f205b201bc2e50a6205bc1718777070a0dac1f083e90eb2179c4f582e50a6205bc32786bb00f20d9c06c82f902ea04ec01b83b50f7a0fdc12681cf0cfe17b4010814d15290be607182f8870b0b9435d82e30eee1ca407185e705f301e406c8e8305f10dae0b782e50d8e1aea1aac74508ba0fe4392416d8e4a0d541b58005047e05b21b5c725027a0d561a3804e866b040c52b416f866a05bc0da89f885c7202c339865905c505be172816f00f214c47cb83550c7e0b2c3de435585ca05bc03c853106a90d9663b8f0d190d0d667ec8a3f1ffe3b5a1aac3670596307c04283391e210d2e4008462868f0314667416f82de0cd61728531066a01e40de836715463c4460f433589ee0daa177c36706720f1a172c58f150d077e25781de80f70e9c03d8ed085c713f451c41bf8d5e06fa167c0c50945039e32580e685830f9c40a42a986da3a3a0f4c01103d1096e2588d8084070db472641f980c2080a06bc05f01ad07a600b825a83cb05dc0698ee683bf1e04295854b05c906e62be8358832700b469e87ec80fb0db41a3406d83ca252a016c193005a01b433886b1037214bc30981df0fda0db42ff834705de3b8c31e864100022cdc2b9807d1f2a07e416082a883bf077c22741b983d2064e03681b9032600b43f6836d03be0bbc59b82cf07ca0fb4256866f021e350408682e285df005c02d8c8a83bf0b9c46b8b3707da0f9476c858704c2077a171c3e506ae0bf20c9c613036e1c3478280fb0d060e6c2598d2305860fb4177805b05c629fc5df819304222062177c52b1f76336c7c78d26837306e417741939da2026c7c78193083906e6036810b03710c963b5857a85df0bbc19285e50b010c962758aee85df17bc2c042cf99d217bc167426b96ea17bc57641e988ae1cea0dcc8dd0bca0cd20d7c6431e4608720a3c9e90bde179457740fd8bca17bc469402d871200b2039c3ed07ca0bf2016c06d04d60d9c297802d05060a2407e805f00e62cdc1f28ed9028e0d9417784ad0cde1b6c3aa81651e39051e29781af01f606d46988b9e805b14bc1b3806d0ce200b41c2879705de07a433786db07da0f9407a89fd0d7e0bf47c5868b1dc6051c000804f07160d540dc402d864a03ec0da834b005a04e21f8c4fd12810d2e2978baa80f701ec1a543a7837a14ac1b38fb087130b2c3f642a984223462135c06d06ce1fb41418289064609ac7b380851002056c1228caf055109ae1c4838304d50e161918934869706f42958c7f1d590b6e0cb8a7a835706ac3c642cf8a061d1a0f2c5f70bde263a07ec3670a5e193434482da80db01b43f78a0680db0efc26687ed001601b41678c9b049a079432c80fc83cb1964339877713d62c840f28fb284d709ac67989c085b717fc2298b3707ca0fb476c826105060e9c51d42cf899a1fb4005806d0d120b3c2ff8453166e0f941f68ed904c2326a167c659077e1cec07ec6730eea39842f285ef1a7a2bfc57c8b0f19f62c62036c7ed05ba002c1b6834708a601b428082570a4a0b3c07e813b077e1964339877713d60b6c64d824d168e179427942db8fda0b74005836d068e114c036850104ae149416780fd02760efc32c86730eee27ac0308c9b049a10ec59042cf8fda0b74005836d068e114c266806d0a02095c1df86590ce61ddc4f5852519e60b3c66980731a5209fc09d8a6f05b6243c1a5406d8a4a01b41b681510a86095c4bc80fd07e20f3c1c244cd899a002c03687231efe1d122b9c90314791536165807c899b133400545018b0e1afc03982ce89e717bc53444cd837a0d9c3268725082e18f4771825700020fe476d875688af17942f784fd15fd0d961658d3d06ca19342d584171dc6184c761402388ae008a15dc291073e0aea265c67d07f62292244c1c70e06201a21dc67f06960b6c4ca441d8ae61224359430f8cde19241878000882f1abc26643cb8796179443f43b9892e0ee2208c017003216321dcce890c050e6e2938f0286f314c45fa40398072322a1b5c5ed05c10da674a8e8086bb1fe4231431d9c62389c5568e5a85bf08841ae804e83f331ec7648172811b0234027406183f2168403042b1856217b447841f992ee07e416f8060858f10442f282c685bf0c7416f435d8a360c621abcd8b00010b7e16f83b8866f031412242c789ee22820b7c5ed02de17d4279895084030b1c4f28a5882d3)) (q (ReplayFast.packedGroup 6 0x32d41848df708fe132422e836d0aca1282033c0ad1be20be41568dcd015a37c42618df9008237d40c18249010237f429f85551b3e01742288067019e374a040c2ad015a37e40cc824906b211fc3a0819b01020dfc02e805b015502060208df51bd617846f882491bda041c11d8de504b21bf40408a830791041e6f88dfb080637ca056cdf906b2079c6ae8df3015a10346fd40ad8332092423f87411bd608ec1208de51bda02b47c68dfc815b07240208df5055a373412485e1051a02b46cf40a583f637cc124812b009e00cc083404188520104156835905760faa020cdf51aba1f741f5824915a500a66f282771bda00a46fd840d1be500a61ac82ad1b9a00a40c18241093e357422680a500810da629383ee85770f340198422834302cc0d041a783060924235839f0576367c0d3826d19760da43724107880237c2017c0d1005e049c083438785ae2d2475742ad87d637cc156840f1ab90ab601e8249024e013a0c1c24902360e1c6ec82ad1bee10c46ae8121031237343f880b10cde11b40e18ebf0d4e12b40c18c5a88db32d41c38dd9055a37dc2188d5d024237340b38cb30acd10c61568df7023603341f5cdf106cb10046f942ad882637c408d824914be0d92132c2ad04c90e1e1c3811f1b990e1e0918d5d0236092479f410780c2041a1b4cdf500b210c21b2c4211ab9092612483599bee0c262038df285f3106c6ae4249818a07ee6ae81e7881e37ca0eecc5918ae1a720d9c66106ee180442041a982ea093463c413186e20b62092c1f5032503b607682a706b103b61fb83090f79035665381fb0d95034e33282bc80ff046c011407d93fa11b2012c63d0d0e1a3c69e81f517de184c12b80250002225c1448241047e0012012c54d1e31004e326807900260094735863d07f22fe2012c38700fa1a2c009872906da3c3c069805d00f2193401282f107c6355c70d87f9069e318406f402580261ca41b68f0f01a6017403f89c70d7e009203fc3f705420db40098f0f00ba1ca406986cb1e5201f434580790c9a05440a58a5b096a14541b485d7186101f6009836d1e1e017431c838703ea0fdc150807d029601fc21e82cc80ff14c476b807f04e501f61c3836d00263c3c02e872901a618dc60481f5004b095c1f1802104c2063a009c013035206cc0128bfd00fa07d41b6853100f205d43cf8c4b07ee400c21e8d531916053476e407d824a004a012c01300fa009403c853106da07d42eb87731e3e13cc64580ed1911009603e8013036e01e4298836d0eb20354012813102ea07d417c8f1f09e6053464540d5802606dc29881b300f20db409981750a621d6461f807903ea0ca462583f701e61ce4150823f07d6077478f8992804b004c0db85310eb201f40f380d5004a3ca40858c3083cf004c0db85310eb201e41b68f1f09e603b40ba814d035b07d46454025987e002c00981b70a621d6403e81a9023601e4226826d01aa312c1fb82291a7a185c52e80251ada008c6dc40259e8e008c01240d580f214c41b6859905e22b841bc407d87c616145fc40259b6616b46cf401380f214c41b6864d00fa0184012801f003a004c1f18d571dba386c2b383d30d1214ea012c06100fa01e41b6864d004a126c2b386f31dbd00960fa80d5003601e403e8bfd0a62219c35a83e706da30fc0128c8b1e860bb40a681e7021a092206ac0790f3e01f45fe853110ce035421e86b507ce0db41788e8b06ca312c6a9817481ab06ec0d6836d0c9a1894416856b16560bc457e407d987e3b3c25e853100f20db432680d500c21ac43fe8e6b00fa39b477f8fcf138e2b6400e853b900a361206acc3f1d9e12f42eb8ca701a912f676b80c90a7503562988759097a30fc7678fcd1f9e035225ec5d709e5035661f8ecf00f214c41b6864d029e12f459581751d9a15a40c680d50cce1ad406386490b2e0fda29dc4a51dad0b6616c80e30c1a1c243858eed0e5a392c29d42d98a6201e41b6872902ea066c5f3413b86ea01e409d872d0e1627ac3068c6905b104ee6328a4b03360adc78783f70276276231fc3230e41185e5e785e517a5180e22a844315a614641f78f830fea1bba107c8e702da22ca08ec4db097204720ebc20f03ae06422e7c89501b1171e2f888728b6719c40c08037068116be28285528287033c28381428b5717c458e45a38c9a1fa22d0c5290ae916263bd875f086e14cc3978c710ae9161e35685d71cf115ce16b83770e6515262eb8f1a8a3f12b43338fbf1d25055e0ab87bc811b17547ad400d801a0232178c1ff03da00820e8c1d105e112ee022805908e23d32248c28f13c500fe0bb817301a63dd201cc03f0071099e227826688a735946b485071ab50c5618a891b16e50e6e3578f3a864f27e42a4851f1c7d0c5648d832685b71be42ad425582ee12ec0ba41e79e0e203a081c289050101ee03d81030fc601ec1cd866903ce236433481a30d2a1a4c12a80f50d860b9c16d83151002181c2b98173011e037a18ac49f0c39040e3f186690736068c34982b511b101ee22988d9042201ec3f1849101ea040c0108f2b0cd2192c18a8496892323641b6852f1539061e34a869319b605d40c38f7288a7236414082110a5a095203dc57f1f7a09242bf8fbd0c9a0c8c3f186af0a4e124422983671cd201ea12ec3e704b900b6504802c8b031a4c34d457f8646) (ReplayFast.packedGroup 6 0xf8403c8f5f1e2a0fe203ec4ad0c9e251418740738a5e0cac02d866f0c9e0a7c24b87d10db612b41a2836d00c203d40428b0705c2345c0e981db03b201f4141856d054a0584087859080b7191402d8bf900e501de2e2831c80e72a1c02d808905d60ba417386450a5a3cd403b802107ae3c4c21f833a80b7031c17482eb019e016c01083e10c8201cc54340cf81120b9c067810f02821f7a067c2e905d6033c54382e905ce0db40d640cf895a14b43ac80ce818f0ba4173836d0071022617382e90112031c03bc36d095a01dc517803b1915031e044864512062a1a044c6410bfe12b4044856b0f81022634984ad056a04a432786930c82031c1da81ab05d20b9c337836d095a05940ac828514b6027c7b0891f0111031e08582e706da04540b2810f018d0456349810b05ce0db41a0810f02b6031e0e180c701220452094c2eb05d20db41db89d70042006434982eb0c8219bc1b283e100e604a21b2c6930b7d0d060878cf886770bac173810f1da10c5640083a9009d0b8668e8020853f16fc34989e683cf2cf415341b59c16384c1cf8dde822b217c14240e5866a113a06dcb93162e004c4c4408586760212007c4ad0b3a036c25c801d001e1b847cc85950711021603080e5010a2cf2072c061022a039404284ed02a9045637a86ad03460394042863b0e36079c4d440e5810a1ab43ae8061136d0216356875d010a068c08a8341036a0dec0728e79164e175c5b783df0afa0b5c329829f0bea2d7c2f9895b099a2bc2072c1b506ca02143568e790bae0c5426f84e501ca2a8c170437b836a0214356875d1d7e0bbe51184df142d06d60da80850d5a39e40d186390eba1c1c67f855309de3d24177849f06f6106c2098d8286f7394c2108d7886cb06d435681a30c721b24356875d0e4e23620dac1b5010a1ab473c85d7062b1ab43ae8b6f09ca1c9c5d341b58b1e1ab40d1863512ee206c38b40858bda06d404286ad1cf21d741b285330bae206c1bd872706290dee3568e790bae068c31c82730c0618743c78a5e86cb0dec1a083650d461e2438581150d5a39e43ae864b0bae17bc575860d0ffa29da1bdc34106ca1a8c3c5844508721ab473c85bb0346194c1fd84a70c4e13621b2c6ad1cf21c9c1b285d71af50d963568e790eba13942eb8bd0802b00547c140858d5a39e42eb80850eba13942f68c1516d90bbe120837a810b258c3568e79022a090404283650f1e0bba042c7b50d5a1d7475f808502563ada042c085078a133c1ad84e686f7087410a86070b010d962c383410c021c9c6bd42ef9ba20bbc79f43418d5a39e42eb86ad0eba1ed43938209068217b42728b6a868313945ba4209974617b45d741e78e4e082208ac6ad0eba04540f381a301c639e431c8e930bae3eba08ac6ad03ce038c0d186390e4e045428e82f189ca34ba08ac0e31d7e1ab43ae81a30c7239e42eb8727036a236410e8f830229079e39386ad034618ec07186d703ce0bc43568e790eba175c4db85ed13650bc60f386ad1cf21d7407485d7036a2e6a0f3c1e705e203a40da84f111fd0bc635681a30c76038c36b820883cf1ab40d1863b01c61b5c0f3820989ba08020f3c6ad1cf203a40da85d70bda139447e41b586ce1ab473c875d1d7e079c0da8209132d0b1e16382f1068213ac2de845f028d0b1e33882c685e3226c1a080fb05e213f45f985e719cd0bc61a086831a4614bc1f383f106da346c25984b105e20b7a1acc4fd19cd0d0647585e519d10cf62568fbe861330d45d6401580360054078802680f719a46a7832b0bae01ec34581a285ff01841a042f985fe0be418488ac86170efc3394309802621d42f888b085ff22a42f788b085f317b445842df9f96064a16cc6db0d260d4a15dc52b1301072635581c8834305f40d042ad8dd60c2a0f4c01b03d10a9e04589da806300c416f41e7867a079a14fc4a906f6131214bcd210db50a4e7d0860d03c2038c60c802c851b0604405425986ea0b62124ca3317620ddc5614201967a27120fdc6650ba220820f3c6ad0ed1072635682008353220c49180e912a5069e36a81928307307c358417b9f023382046c665011905560aa817b1111055639b888d02aa22420bdc5ef1121055600985c682a73bc417f41439c26103c6af412d8cb62102092c5a918b9041e34e863302f5033e12d8f86807f200401f408b8b9e022c056c0130249029e32685230faa1a1c1738caf0e620e0c0aa815304c2029c4e785a307c60e9a053c1ff00ee307a052c6870c9a004c227872500160b9c1c68864811726144e64087893a333a040c0d9162a004c44a40678a620db403c81a9189501964738dda80bb0244153812c805300a40528dd880830d34770402986b20fac0fd80411bea00a423982ad1b9a157c032805d0286374a02ec05d1be600a42af80411bea11cc0bf805903060924022840d1bf608ec1208de51bda02cc0d385171bde0a4c0438dfc80cb135c6f94029808237d401484711be500a60148dfd03ce357403280671bde05f46fc80411bea0164124819715aa37cc6f58297008a10343ec8dfb1e4e08ec1208de5011637b2032cdf9016a029c0598df71b3e37b402d8197147d00a60fd80811b3e0ab46e680a700ce37bc14f817d008237d402c81831be601142068fa30a2e37ec663855d047600a4032408186ca37c46fc82491966)))) (q (q (q (ReplayFast.packedGroup 6 0x3be0298057065a3692055c14f01de01ac0b0805300ae39bc07a80ab1b5a111c0b0805313f60db402b847d1d9e07146d581771b363aa42b0852f1a5e1e54074820081570d340558ecf088d03d60b0806b029e39bc02980ef13f61a243258fa7128a0b0c22380f507a61214767816319aa33440558165069e0e2c332868116060454472846701d201844d7416580a6015c6d78dad0d42369a0a7c16100a603bc4fd805902963b3c0a7415d80b2014c3508dc90902370c2b0816e8297058402980591b2a015c6d4834d1b760524035814a829f367408f87930bd21e620a5c05300b2015c6d48fe10aae37246e286a102c503be07681611b2a01640298db50656187a076c06b088e120c7d382c307a6334466a806b02ae05940b5406b82c20db4028805500a6015c29280ed02a21b8c6ca81731b1e098412f806b05ba053c76780ef00a205446ca805500ae014c6c7826104be01ac03080510dc605446ca852506da05cc02a805700a6363c130825f05ba053c63b8d470295053e63580f708823a2a035c52506da05440b986e3087a10fc6358a0101de052c0c6806b0f86333c06887f4829714941b6815102e61b8c59582990e86191c1448749101d03be1b6806502f503b60ae8013035a0db40ae81610026070c0a5854300a2016402980ed192e03bc6dd81d31b9103be0ae8013192e02241b681610386144c28a843f00a203b41b680130386052c2a1805301de36f42fe8c9081df014434380ed06da004c0e1814f0c96014c0d585fd1b9614e40c186670e0a03ba0e1c52500aa014c02b8d951b1e269c0c58d991b2606b4350869f0386074e2fe81ab835620320e1c05500ae1fcc1a48808835b21642f38868835721c41ba87f68307200c41a83750fd505ee292817314f6063418d41418bde05020b7c8130bde212a0b5c5ef10e105962f7880d00aa20fc3ed84ab1065058e43885ef1045058603c815d82ae17bc2f4886282af20740a0c5e5102d0226044884a81eb087437484b1058501ce039836d01ea167a08acda31b9616b46e0410598c231f476840f59e7a2afa039c6ab00b2014c02b8073157e093c6148cd902b61d8c606857680e7033c03080730b3e0d8407a8e7b162214cc22c81050be217d40ab8fc4820b015402b87a70f5a1e943d0866306921efa07ac36102820d8402a805701ea3c6c08287ab0fce30940f18160820b057429586ab0db6298c0b3816b02c615ec2218d9481eb0d8408a86ab020a03d40b284ed0fd503d602a80590f5a1e9456e80f50e3e038c21586ef0f62143c3df416580aa015c07a8c2501c6078c58581618be2055e2eb885282830504039c0730f39050608a80e901ea1e942f887f6825317943f941158f2217c43cd410580aa015c3ff88250f561f9c56e8c250e3a078c21b8827060e32dc3e940f58da62b72067c08500ed031e2f2886881131794424407780ee215c2f6886c80ef21b403b80130bde207a03bc7bb0be221b2039c5f10f91016e2f682a6804b193c3534021895a3a4c044836d0a5e1c3402d84ad03be01dc032800100420bfc00582fb0726239c6af812301620092010c089095a1b241b6852f0e1a016c0ef807700e6041407a80650002193c010825b1f020f9433585d900923e3c08840218002022404b805b095a1b24039810501ea0db40ef864f0042031c44781db01de326c0bd40c780e614bc0638a2b13a23292063c66b0c2612b41b6805b03be03d40008089012e0084364852f0e1a01dc03280b10d7a3c4c4e4851903da064c5eb83851b0e103c72c408986da0004256870d01ea167431d832e80fb01e407986b480ef181c02780b902e501ce3868001095a18d47df40658e1a14bc00084ad0cce3c2a02dc70d00023ba201ac0cb01e500c67db8288804b0e4c03240018e1a01f4012807300b619bc256864f000200c401a83b9043a0c8c2ec8076806b1a2c191863f07fa0012018c00100fa0094039805b0cde12b432780310472031c018807d00e600940008239011201f40188239046e1024327852f0cde016c03e870d006208e401a836d00c2176c0b787f91c36298c24f4035800201f4012807300b619bc256864f006a031e1dc80898b8a006201ac0310a5e1c3403e805b0cde0db4256864f14c608744eb8c2d1d9e05940b78231006a1fe41ea81570d4900d611b8e1b08f21022018c07d004a12b42978cd70c9e19bc02d870d003a3a2400083b90fa21044795401d8d1200c400240199a2608dc09e400180fa07cc086800106da02242cd852d00b61c3442a88670eb215bc03085da800301f438684ad0d1a335c0008019003a00d4002821f00fa1c34256868d19ae000400c801d006a001411c8986806b08ec1108212800312b431e866f0002033c76f810d062e031c01a40cf8c7a19bc049844b000a0c4406740018d1a18f433784ad041a00040498f3f000a087c067c2390b6d000631e866f1dbe3f3c08683170002031e11d85b680fb1c3403e4089804a2a1a03ec52f095a0ad41b68773004a016c33784ad0c9e0434746803d062a00d424b83f30042076c62540358d0e00041e68f5e800300147ab8000804b0094039836d095a07d403e83ed06fa022435c820d006a060a044c0730a5a02b458b407d86da07d43b9805b004a1f442c2810d05f901ce08584ad053e016c33780730d1618f4343835300fa) (ReplayFast.packedGroup 6 0x8fc11285b6804b03dc087813d19fa09b434b86330d3218b4348864b0016239c15f810704fa30bc0a6814f0296055c5fd864d0c96193c03e8025089a01fa0abc62f0c56089c12085b6829f1934325820b15a10536325864f15560ddc5ac414b8c9a193c1ef8d0107de1a643198efd058a043c3488149059a3a542a78fc31dd104f6005864b03dd043e08780f70c5e18ac10c813d0b6e050611f824101dd04f634b864d0c9e032c099809905c6128a099c62f0c5628fc2dc41298c96009208ec6970d2206242a840f781ee192c32685d8812f3bf404b40f781ee04a43258613023904a6325864d0b8904765eb8d54822b1a5c34c81be81ef193432883bf0c26355407b827b054232ac08a810502da0c1468885f30bce03640f18225064608f46628c17053a278c3768cc7089230f413e8e06820b041430285fb179104561df86131aaa193408a810982122ee208ac5e7022903de32783bf0c2635540f8864d19be03dc2ee8982822b17b45e64109863e2eea07bc3bf19be177432680f7020b10745e040f7877e34440b684fb0bda0ca448a40f589a6193c017805081df2fec685840b1a0503b61078cfc806b018401a406f8a6201bc6958172815713dc05540a781da17c405340ed9272179449b40e786ce07947cb40e1892e0d7206fc8db190a1e1416840d785ae1d7a067c5d71f89031e0638b6b1d4a2564009826a818f17b45ba40b795ca2aa2031c17d052206841c08062814f17ac54a406d858e029c0008181101601b40ce806d0302202c2fa85f1179101b60538d8d014e00040c0880b00da060440585f70b5502ae27e8d2e814f0604405810b16750076320801d193d0296317864d040d00b60168394811700b405b4063805a018a044c02d1e9901f624f83ef070a0f6c711407787d2397203ac1c51ab101ce27684ff16b501ae2f28b8a80cf17b44b0405b8be225a202cc5ed0be2258202bcb291722015c47d850309fe13b45d08b890a922d8202bcb291722015c5d0833f0bae17241a18b6109ca2e2202bcb291722211c27b84fd09d62cd45c48b6105be0df40f5846e80ab015413a82771999015664a8271193101460018c4c807b1a4434c83c109a100ee0718066800f18d431e813d13320efc2da8bd7000d00d6338805a805b00b42f388630bda00b6016884f006a00f400987b2806b00b44318035005a213c0c985f103ea1eca016c035005a0e74005803b0ec21de41468859058e058c01a8d8d09ee20ba01dc5e500d600d4016839d001600ec340805500b2214c438828d0eee27ac3a580730d120b9c028883f0a1a143c41585831065014605280348077016402b85e50bc621c2016c03b006a00b4028880b10e101461df8034807700d4016830b006a195403a80350caa19643f0803b006a195c340807d152204a201dc05500ae30940f0803b0bda00d432a8858807700d432b808a805b01f403b8c9300c202243bb874b0e1600ec01a87c90fb63abc0718cb103c2306401684f7105500ee344864d00a2015402c82e70e6232bc1c188630bd61edc13080a703fe1c940a88993109620fc2c28e630076142a053c35b0d1200d4028805500b2064c1cd884b10e2029c362883e8117306434040898fee01843bb89eb15ba022c01a407780fa01dc2f28035006e213c01a80ad0bca17c43d9407780fa17b403085e501b21ddc044864d0e9621a4055835b0be21ecc06388490d5e105c03b40c78e96014402a80590bde1b1440b80a7107502ae4f58add0fe502262f2884e80fb20342f2880880ef015402c883b0a1a143c2858829106214cc0008f2080eb01843e6407380aa015c3fb86e7101901ae2f4881c806b01dc06780730069019615c81b280a703a42b9404181d234ba01ac03500821edc2f287b2808317ac01ec5f110c500ee4388539106500d601d816100d600d40c78d94807700ec0b0899f006a01ac0c7403b806a01ac63180410d82041401d803500d6058402a805900a6365c6cc8d93007a1a8403288110ff6211441783710a1a1f843a7842d1b222b7419087cc808300d40358c60807b1a840c1884d0a6a211201dc19700d600d40b085011d0a192c02c8053186e365406f85110c92155c029805900ae36a404f84870b1637246df86810af2169c6d08dc7045a36d201ac06b02c2022401a80410a62023c04e8fcd079a01f201ac16100d602241b680410a6201540298057006a363c78981751afe035c058805500a633546c88c6702663b3a01ac08902c2014c02b8035069a1ef439f80ef0c32369201ac335029a05840358089008214c401a80911eaa312c7ae807c806b05340b0806b01120db429880350d6a3b7403a803d00660fdc12a833f0c3900d634480410a62192c3fe845508fa3ccc1a382a9006a0fdc3de803b069e0de463380e10ff2335433286750cee0732020c05900a6015c3cf8da91b2a098412f80411d8e36ec6e48e731b8a1a8406388708113058402c8053015603b4044832d1b6902260b0805300b203b402b8da904c236540208dbb029201ac0738557011211fc0ab8dc302d6124c40683770fb5039e076805900a605846e280571b5209846ca834f01561a241b68051022a03d433380e7021203dc0bb811d1b69039e62f80e6822b03b402c805302c2371402b8da904c236540208dbb02be058c0a5815d1b3903d6035814109dd)) (q (ReplayFast.packedGroup 6 0x15402940738be2009202ac03d0d5614ac034807d00ad014e2f88a2c807f17d4012c05700a6015401f8025004200b400480231451019e16b837705e9009602a839d05e600fc1b68d1d007a01ec02a802516b601a41ce8a2702d20b5c3bd8715086e1c2c3978eaf00b3047c1d1402580ae01541ce803f06da014c034819f00b2019c2978025143a2d7416b83770ae60bd407181e10be62ba403c825507ed00960cf8539107a0092033c057005a283c26e8a1c80b301541ce82f3007e0db468e807b007900fe029803e80ab01544b3805500a6019a02ac053000600f4355852b00ae0bcc02c80730ffa179c02a40739f220162029c03d00a61aac03982bb0c7a241a039c03d00a61aac29580690b1e008c02b892905ae01cc4a6807d80a20bda039c92906ee00f4355852b0b12147c4ab405380d2163c011805700e624a44af805305ae0ddc2b98f530a5e038c36d895680e701a42c78057002601f4016802100e501f60118a2d0bde2812034c05700d221e401e88f700fa078c1288e9905f101f647b806910f2008c44e8e9b11f101a604b88cd002623d2016c377005a01f4034872d0f120e8c2af8b0880d30ddc3858cb11d5e01fc071819b00d20e8413c88790e52233404bc5e911ed01fe1bb8069074501f61bb8eb900d31cbc02ec4370db900b61bb88371a5e23cc27182f701d21c2438583871cc21cb46368b0907420e8c14e817f08f602cc016405b80ae17c4029c929129a21e4029895e80b32e2c02b8af706da00f4355852b027600ac53e402380b201ac4b280130045016601e8b8d0bae353c01e405586da2a0409d80d8807b00f44b280ad005f00bc07f403d807a2e742f68b8f0026016a028c3770e121c2c730872d1612291c1d1403f80b2259a01ecafb0bde2e72012c025145900be2f6806a8057000c7e440258bda28a2011c5e50bde2be2004c5e718dd000e01180250056000c09780cc8007009400180230c9a18bc315864b001200f401785c4807b34b42008d38805f08ac2da402b800619343258009197e171469c84071a950096681840d1a22002600180230c56192c11780a48007014401186970d321a4401581350486000c0ee840d18a5000e0158051004600f40128699005e0a2419c83290506093405c8009000617e434b86330d22192c327865100d226ac50c80b705ae01f42ba853315aa094c5ac86a914e100f611b8022805f008c028802b026a0024001864d0c96193c017803d12f6254c1ef80690d2e1a446228c51012e01fc2bd403d8012008c028802b026a1a5c34c817106720ca40018025007a31146248c4300aa09bc1cf8c470e72313a01ec0030c96193c03481f6805f008c028802b026a00245b8402b805e002600180510046009434c864b0c9e19440608137046e181c0278801002200cc1218289001206a4132802a8013009434c82890d2e1934348864b03ba31146248c5113f6164c13b897a800700240288023000604dc326862b0c96193c31884db056100262fc853300120efc0754009804a1a640288023000608dc060818d15aa0a0c09b864f0c9a194434285b30662090c02e4003801213ac001402f80461a5c34c864f0ca200fa004c051004604bc05080230012014401286970d321a44327803d0486060401781dc8143028432780aa81431a5c348857480ff19343278f9e80a3014468584071a0501462408023018a0094672864d0c96128c03f823b0bb23274681822f0b4a00a42a0840100a101fe688840d1a0501f6325864f00fa30c2034c4df0005008e0118ba9004634ca02ec02519ee32ac1378cde80ab1934325865100fe2b42011c0230b760174012824700d21064050845d00a902862128c0280d3008c2dd864d0c9e0fbc1994055804a1a64144864d0c960efc1a883ff0057009402a8c2b184209bc613402380560174326864b01da17642d2802311562fb40128bf70d2e193434c864b0c9e0fbc22e844d05c60a245f0809704ee01a424d849d06061b344498f6f01423eac1578bf08047017401180e681db305c0118caa815306641cc402b80ba039c02e80250c9a193c0118bf717fe301c14880450802300c1f7845508ba11346058be108e200ac0548277028a05f40c28be90602304a011c0250c9a1a64325864f0836103c6928ced07de11742268289186609dc011811b0605039e5f6840f1945025e32780ab0c4101fe0f1899c80bb017411c821f0c9618ac31785b700fe185c3098899157101fe02e821f0c5608e431785b70c9e0efc3098d5509ee07c203ec4d3000501767d28bfa80a3340422e8c2e804b192c012864d1725009616380250c5618cc03e805d1f3a00941d5805101ea2fea028c07d004a0e0c1d783ab021a042c64084d30d2e192c327865100a2048c73b82fb064e039a03ec07d00bb0094112822901ee0b2402e8bfb0c5e340c650840b1d8e342a03ec05d01ee18bc315807f01320274099807d0b6d01fe01286330d3201fc04b822280ff0174012809500fe0ce408a89c901dd01fe08e812880bb055c07b4025821e193431986990c96009402e823f00fe032c10b85df01d901fe0a0805c80fb08fc077405d804a0d8c7b580f70c5e01f402e82d3018627d411280ee80bb18bc315809f00b901f61b18f6b0c5e18ac0658a3f05460b4a012c025021e06541628398804b009407b862f0c56) (ReplayFast.packedGroup 6 0x38d4022809f013600540198d0d00c20c14095807d02320004333877100b60fd43498647180a136c04b803b003901162078d67024204ac0598305081a38e42078d67048238346f0808508e2011404a861500a6385a059c085000a103471c840f1ace100471182411c1a00a41478033024234342488f6f0266385c0958de100fa02cc25d817902fe049c30a83971c6e19a4173810b0b5e04d6055805a82670a3c09a80b3026504d67b784bb02fa04ce0958de0825f10342078d671c7209046db8e0d047637a41178029038e1c0c40386131c7504860898e2d081e10342008d671c72388c4008a5f048236dc117823b0c3638340148de9091238ea089c30d00090256002809500022c1c068c4f909fe34ba04ac0d11bc202546b387f10242373a068c0950246359a04ac00500c204bc6f0811b023e373c0688f75000214bc0898f6d1ef2025403d412f810a26d4002812f060a046c0e083fd100208bc1208de91b6e00a423b8e0c825f001408d8129160e3ada094c08513690476176826106bd00d604e8093013e11fc01a4115976e36242f885ef12ea004c582410f9a0e0012069c0050d56034a040c32b0009003e00780808213175c00241078ece07a2020c041040104162fa8ba6806b3ccc01a40ff9a2a127a007c00f00fd03de01d8f5081eb2e9c2f28ba4810b021400240ef81de100420d8d7081df35bc2078e40801f114c202800e81db001474b8057093d03ae2978f6d1ce20ad2073c4e909c634ba070c4010369037e2ea8004806b019c01a40a187861c42012c02500b5003e7178dd70a0e38aa001c0c70a7a2c8a000c00500020b6419f80030003199c000870d0679000e14b8667001e0006050854b0002363405040018002000a050c00112ed00b6050802c81b715d419280a4807300ec01c8080806b00d404640cf95ae170456740ad9d62071425240ab80ce00d415a40a782460e3a052c5050ab5028628284be812f14142ab40838a0a3b42004c29900110206145800880bf09fc004403d8a2a002201dc151001100e62928008806b14840044025802200e200cc1d50031008e04085d280430f3c041401d8ab218a42ab40198422075a003c67d09be1732001c0031291001606d8003803a02841b6807900061ef41438233046208d40114003803a00ec050836d004a00d40fe8079012e000c1f083e9000a14bc010867100be27f401e868900323e140c583f7062a0c6411f8006807b028404b801d004a000c1f083e9006a0294130803d0106080a052c05f1db100ee01a803a814300d44bb4097804a001433782c680db04140844003804a007430580350006009467a82d080cf12bc0044035803a0ab4012401d950e02b43f6401983c2009400281810042007411c80188043009401a8021015a01b40024021806a00944bb82cb0042019c1c18f670afd01b63eb844e806b025c01a803b807613f40e5403580ce01b43bb870b0076009403086710069025e4b98067800a009201dc025000a00ec012c025015a253a012c0250006236a012c94f015a009408582c680c7019c2af8e7c80a702cc0314035814e0a4c0f3400385ca025c338805302da00d417386bb0d1201b43be842f0b1e14c403c80570d620b1c27b866f0d9e02dc0018379198601a41d24053812e00d434486bb00a602aa04bc6bb02da00ee00082c6806b00d40b6806d0eee27ac38586bb0bce00ec60d408d84e60022043c30501f2170a029c52900a5020e263878280ff389471085071ba901f63558f1706d23de2039cab50bca2aca01dcfa10c1a078401d400380060382035c00303f101a60018fb480cb000c735405b8006151202bc0030ff9015600186b680a7000c3e7403f80063b2a01ec00303b500de0018e66805f000c24b402d80061922005ce1b12ed001601280ad0fda000c01286fb07ce00b4005802f08be1c94043844b04720012017c01309fa25ba016c025032600b40d3825d0dd606ba016c0250156000c00581930e4a06f431e835504ad0096005802d004a00dc338850301be227c071843510f500b601b802d0e1a3d2c1ac402d9e9602aa012c0370106272a011c433081a10946b140098046002401288bb005a13fc55d402d807a00bc2a480230012009445d84ed155d00960118009007a00bc01280cf1575009601e802f0b92008c00484e5155d008e042803c801301840048b3d137d00260048025005a00f401184e5007e17245af403f804600f42f885ef007e004c2e48ae8807f00f401185c912ad00b601f8b870be217bc016403f807a033c011402d95ea004c4af402580d62e32011c057004a09b4029855d007e008c02a802d00b628b202ac0550a5e00fc032806900a6067c02b803d05ae197c1bb857317d63d4c07182050db607ec5ae4055807e0152032c0250bea01a4029819f0aba0094136805700aa0b5c1bb802d0ae61ee47a9852f01c61cac36d8e611d561d345af4055804601ca029c025007e008c02980550a5e009402b803d05ae0ddc03e80650d5601442c48eaf01c61e142f88b5e80cb2e0c0328b8680fb015c012807d170e0ae42848b8480fb023401e4055807e008c02a807380e628b202ac055007a01fc355852b00d200fc02b807d007a1aac54c8b2e80ab01fc01f8023004a015c02a8b3316620194507407f807e008c02b802d144d015601f8023004a))) (q (q (ReplayFast.packedGroup 6 0x316a04fc04500be04ac01b405f8842101c6b14037806e063c62d80450002001402f409b816206fa02fc0d11f36125427888de806f00dc46c81cb1d6d00de297809b000a027c0bc81af021e349c05286390c6a02ac10a815902ce017c01b8ce2813f3adc0c681a700f5026e0648a8d18b6072c0bc8116802b005408c406f93923bdc252847d011901262f68136807b00144bb4031880e0112002c109029a001431b81d3030a113a00fc4e1081a26c200dce451c9200c47024005800a05a40848183029a18dc0a98ea119ba061400d82c10c1e011400b81c9091e01ba00dc109029a18dc0e98cdd000a044c3098269003e006c0c28169039a38746ff8e1500631784270401f800a05a4084814d0c6e3a845228045002e006e0e681830392070c26e81aa802f101c709400b8826101c70f4009801600c400481710486006c0a54011880e377a004c00900160314008819700790046005801f0022005a004c00b00920dbc00480c501ca14ac0d2404d89be0bc2024c08f0122058c01880110016031400f801b020e090c0e78189000e00f601e8e470802390a01ec413080e390200dc00b02f2004405c8061003601347ba81868063004400580c5003e0f7400bc107039d004600880ab01f6000405440118022042466e401180221464049800b018a14bc00f80b915261182008c00b018a14bc05c80c307ba085431c824302961a5423280310501002e024809b032e00f4000801f0022005c00582ed0012023c00d81710102084436180fb0c2100f600d804910a21d6c04f81970102072c01e409f8092026e005801f002e004408e8976810b04640d9811080930424048801f0666004400b800b05da0024047809b19e600042978049093e05e40d087e501b605c404280f68137026c00b801b01a9026e199800b0012214428c852f0092026c06580bf013e1a5401881a9003e004400b82ed0122099c0c8409f8666146442880090a5e026c74f800b8016027c004808f0176075c04340bb813e02a60478f40813f002c19980010ece07ac428400b8016004400f801713fa05c40408211033a0c6204dc49d0349002e04781090016000437b4087825e2a3a005c01b10a21d6c005803d807a127a037c08701f2282a035c1c909e206aa01fc5350a7a0452004c0c90182007c049803f00021d6c008804902120fcc29780bb00d605e42308ecd012614bc00f8a930156019c0ac800880d700fc0c6808f009f14bc00080dc807f0324060810710a21d6a005c10710a20044295806b02de05c40058169000e03bc01f81bd034a06ec027403f802201ac0b8800b02d2041c428816f000e03bc037801b007e0b3a037c52b02f2024c2d88324801714ac035817102de18ec0bc810710a2006c00b801106c201bc0c8809b1ea2052401d80db03761acc0db804f00161d6a04dc179032e071404287c50ae901be035817102de18ec29581790036026c04f82631e6e02cc5ef803f0ae101ae0ed81790302052c1218081025e041c428816901de06ac27c81ac807f076401e8179093a015c0bb816f020e05e40c68851002205a400380ef009e09040db8e1101c202dc26f8072807b0764083800b10a227242528091018a00f40c6805702c603bc01f816f000d00fe083800b10a207644e4803d031a052c0978110807b129405f801f139207045ee85310d2a05ec0b980ff006201bc01e80a9007e0064532403d803e00440358a9300790766083800b10a207940ec84a5018a0cca0ecc01103b21274027833283cb0b3c1994107821207ac083400b88fe0274005849f02f2062c0c68110801711f4428800a83bf038470840d582120352054c4a517ba0cda042c085015102b604280ac819f02140674007810a001a002c54b000901f603e8004810f021404341dd810a132a0edce97000907667e2800483af270c0024075810a01d203dc07b000907260e4800483ab021412441d3920e001200cc085003107363a88004830f02140c341cb88ae00120e3c08506ad071604281c48387021433e4191810a064207cc08501f10706042866c837f02144b541bd9c9e00120d9c771000906be2a38004835b021412541ab810a17320d4cd4f0009069e042876e834b3de400241a3876600120d0cf5b0009067e78d8004833b021428d4197810a3ac20c9c0851d9d063e5838004831b1f1c002418b962200120c4c75d0009028e0518004830b0d0c00241839cf200120c0c2bd000905ee33d800482f31aac00241778cf200120b9c675000905c6334800482df199c002416d8cca00120b5c085159901ce0428072816f021405b4169810a0e4a0b2c0851581058e042839082c3021445f415f810a23120aec0851335055e0428aca82a3021456b414f810a27fa0a6c1a50009052e0d18004828b02144fb4141810a2b1a09ec08515bd04ee7be8b7e826f2dcc29b8b62826702141de40fd802603f2097c33f000904862f685ef0be228445018013124902ce0428393038a0d8416d4095810a13941008ac7158204544fb8ac30b960eec32f860105ae15f426a837280a702142f288c2808b00141868005024238b4207840d0802359c71c8e230482383409785d7045e08ec1d880291bd238d40228053092204cc70b82b3055638ec70186f10b5a0a52029c0051c5a103c6b38121081a38e42eb822f047637a42008e230762) (ReplayFast.packedGroup 6 0x1340038113018e000c0e5818d0d26002c022849f0eb201ec4e48ef701e200242528481006a00fc71e84e50611001e00385ed000e000c0e58001000a00342788b40801b17b407a40078006072c000800500322d3a001c003001a00142f685e502d5000e0018007032e002c02281c5151a02b400a818f02f2052c31d8016800f002c0228003000a044c0308007000205bc0c7818913921a2c349800f0c06009c42881110022136c73a847f1dea025c00e8091018a086c09c824500d200ec0e840118002000c00284b70042073c09c400f800e0624349800b008a063c24f81cd0002000c007809308fa11fc0798c5f07ae004403580ef0482077a008c0e51991003e005804500062f74070801e800f002c0228003001e03840088007019a007a003c00b008a004406281130006003c0da800d000a012c003801b1cea05e401281dd00aa25da012c6131c3a17b4036401f9c2238241cf8ddc800f002c0228003001e038400286930a5e116c70880ed000d006e0058045002203140898003001e06d420680e1001a001403080151392129423e81c70036009400f822f1bc5007e063804508fa120400f8029024a00d404685ad02e6191c02d8e28804b139426b83fb022a080463a81d501ad006e0088003001e038400d401f818e00a402488428037002c02280c5000600540a5863900de129423e89c9000a0374042873d004e01fa00ac1790ae900460058045000600440808087011e02744e48a8d02f206c2008c003002203ac7c488d902f21682008c00b008a000c7c78a8e801f0014543800b008a032c0078241030605340c281a30d261a5431c89d508fa04cc008804b002a117413e82151a3e001c00f801a802b060c3498185001601140d1847d1392001400a8462802303341a5400f801e000c005804513922a3a007c00302f214a40808574801b002c022800f015a000c0068011005600941bb8ddb009a127c0028061005a34bc4d48b43164e157c03185f5031238640f089510d2a01c473a402d801e001400cc4f100322e9a012c02502290046007802b002228da015c00b008a003c4e4804e801f0034089806102f2052c31c800f17aa274c52182d7005614bc15a80511d8100ae089800f031e031c26f8b4a801f05e40a58635031e001400783fb16de17d42f9895b00ca2bc2007c18f001e0bbc0bc814b0c760034002802d164e2dbc5bf83df06ee387c2fa8e1307de256c0158168805b063c26f84ed16ae237c0c583771c26005e0cc80b2801f05e40a58639031e003c51184ed0d06228a007c52f02f2052c31c82b501c6063c0068061001e0fec4db8b7d16fd003e2978179029618e410a800b008a000c6ef800f0236048c0668d62801f05e40a5863900c2003c3418154801f14bc0bc814b0c720ad4071821507b2000c2ba81850b76063c0058eaf0e1e0eb42138047020100360058003000a044c0308151029e0574067800d02f2063c0a580730c720fec26f80b70a5e3e4c10a82b502020f6407180471d5e0284213400d827a044c0a8800b008a27240a0800d000201cc77b83fb0c11003600b814080170014006800b031e003c0178115005a01dc1bb8a30805b05041bb8a36804b13c45ab401789e202da008c4f1142d003e005818f000a122c0018113002e003c4638208801f044c006800b031e062434a81cd0006065c0e2800f099e017c0148241047606540088741080e158c7008e331c16379c61a8294802f009400b8113001a0714267800b031e000c002802d080e04544988ba6804b0094017c003005b158c00840258016063c2f680198bce2eca007c16900320f42005c00d0916000c002811300c2002c03e8011083e101c21085631c62358c120822f1c1600a4021800f036a01d4717817f004a07142678e32804b188c082808a801f0254039400d801606a4007805f045e00a4006804b04760904002818d0d16000c0088407016a010c0e58171060a382c6f3828f09223dbc3818db3076238ac234808902fa05fc7098e2f062616bc0938134801b003c0e5807b001a017a007c005031a1a4c2458001021a042c007885107de017c0198801078d003e0858005031a1a540d4848b0132090411d880108ca040a001c031039604a402f8005000600dc01881cb022606343498129001e214401381930d2a1a2c0b88045060211f401e802500720b9c017858d021600b201cc005000600c40b8818d0d161a4c34a8037039604a404f800f008a0c0423e803d004a11740138193013a020c08587f102e9009604680390c8e0092007c09301320114180847d01e6056c007409f8062072c0948003000a127c1f780450133104c2108d608063026401b8031038a04a40a14099800a000c0188099022a13c47d6409991aa0ddc05b84f1028201de2f68164806300dc0e281b7006200dc0c78003012600145528077008a101c2108e1f14be358a03bc3010902126c1f78ef8806306dc0c78037038a000c2008413154a011418084811c5e38cc3508e128007000c01b80a5031a072c34a8193013e1a0c67a8031013211f424f8d3f00ee11741088eb5096612c41b5844e813f03ec0c940038006108420980370126387c6b1812b14bd000e01b8045006a12041808113000238bc71980a5039600fc001813b0c02027a052c52f000204fa04fc5fb16f500de01b809f036e)) (q (ReplayFast.packedGroup 5 0x2dc00c800b0bda004c50840198212001a009c37700361d32003c00d0026001c1e54013800e007448e806102aa0064009800b114634f40fa82d706ee244479c812d05aa0adc10284151c1d007600383cb0026001c07e4019800e014c0af4013800e233a007c0011212057c46f83770026038c14d8531017a0db439480790262066c007817505f20e8c488803b03721caa009ceaf0e121c4c36e400780c2002c0008013003203a4003801f16ad001e0008019002603a405b8021000e285c36e80010026006407480b7086e1cbc02c40078026047c0008013003203a405b8021003a12641d1872f086e034c00080e9016e1b7400340218002006400980e9016e06ac1bb8a1703b6000401280408033046c01083050026038c00c819f01461a4c34a81be8033004c01380010032039c4d1402780420c1408d81790a56045a010c0d900163152009c01300c2008a00ec00101a1004e009801d033e01cc00084e3016d00760008013016e13d4009801d00160512009c01d004e00a401580130016138c50f4013802600b40158027003a002c2f884e3124d004e0168179004200bc02b8259002617b4545402f8056138c0138146805b00ac013801d0016138c511402b800200a40138021003a34bc0058001142e283432e81db000206ac4ef860d0e12398437f8a148053009c00e84f50002002c2748a0c804f007401380290002002c27a8a168053009c0cf801d001628da013c19f004e00742f2800b1469009e00e80258002002c27a81208043000400e8021033e002c50d84f514710086000801d0042002c50d402189c600740058a24803b000400e84f9016d007675787090e261b7401084e309ea04540cf8b7f0bda17bc2f8801c8043000475787090e261b745ab8eaf0e121c4c36e801f800217945a9401d95e62dcc009895c80030004005800d01d5006e02e878a803313d402040038486000a00bc17b0005005611f8002802308e4001400f81be05b40c0800b001a05e434a86930135003609780028017020400140098006163c04088d4800f284c0748990800b303c59f400380160114001818d03961a4c4e4849f0eb2001c77b807b001e00141fd804d09ca38bc07881150a7a0024033806e800b003400780050006072c0c686930016011424f8759000e01ec4e48ef7164e03c40048211094a00a424080350276210a006c4c109e2001400380030396294a002c0110006072c00284f10019004600181cb000a0634349800b008a127c3ac800700f6272477b800f002203c40048211094a00a42408035108600fc0244011800e000c0e580051a5e17b421d400f8006072c0038113018e) (ReplayFast.packedGroup 3 0x18400c801100060004005800d0006001427c8904800b00240028023000e1234007800d000613e4468400f8046078c0f08007000a0ddc006801302d2005400780af07ed005600184f910f90016006800309f2244a000c0010009003e00780648027003c02b4007802617b4001800701be0542009c00302ae004606f8006801f005c0034003800e008c00184f9001e00442f68019001a2432008c00309f20064005800d0bda0584009889e801f0064005800d0046228c007891c80070004008801500060064005800d0b4a02dc00d8b43142e237c2fa895107ee2d5c1f784750c2607c40538d7c8037000400c8fa90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29247 : (runProg 6 (evenMask 217) (s29247,get4 s29247 0) p29247).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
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
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h75 h78 h84 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u100 := (R u36 Z1818 36)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s29247 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,Z5441,Z910,Z910⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5996,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨Z2830,(R (R Z7645 u28 28) u99 99),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z305 7),(R Z4781 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1114,(R Z5562 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R Z6310 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u78 Z483 78),Z4887,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1339,(R Z5735 u120 120),Z1339,Z1339⟩,⟨(R u44 Z2261 44),(R Z6538 u28 28),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3546⟩,⟨⟨(R u7 Z719 7),(R Z5304 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,Z5817,Z1579,Z1579⟩,⟨(R u57 Z2518 57),(R Z6867 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4548,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z999 84),(R Z5477 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6046,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2885,(R Z7742 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4809 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1158 71),(R Z5605 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u100 100),Z6368,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3231⟩,⟨⟨(R u44 Z561 44),(R Z5205 u120 120),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1424,Z5754,Z1424,Z1424⟩,⟨(R u126 Z2380 126),Z6596,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3596⟩,⟨⟨(R Z779 u14 14),(R Z5370 u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5837 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u118 118),Z6965,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z4195⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5499 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1908,Z6108,Z1908,Z1908⟩,⟨(R u121 Z2960 121),(R Z7769 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4833,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1206,Z5632,Z1206,Z1206⟩,⟨Z2136,Z6432,Z2136,Z2136⟩,Z3326⟩,⟨⟨(R Z620 u14 14),Z5261,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1443,(R Z5775 u117 117),Z1443,Z1443⟩,⟨Z2417,Z6656,Z2417,Z2417⟩,Z3668⟩,⟨⟨Z804,(R Z5396 u127 127),Z804,Z804⟩,⟨Z1656,(R (R Z5857 u117 117) u120 120),Z1656,Z1656⟩,⟨(R u36 Z2669 36),(R Z7019 u99 99),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4260⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4709 u117 117) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5518 u120 120),Z1054,Z1054⟩,⟨(R Z1974 u118 118),Z6244,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z431 65),Z4866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),(R Z5652 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2245 44),Z6488,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3447⟩,⟨⟨(R u78 Z683 78),Z5286,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5795 u127 127),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2463,(R Z6840 u28 28),Z2463,Z2463⟩,Z3805⟩,⟨⟨Z864,Z5422,Z864,Z864⟩,⟨Z1743,Z5954,Z1743,Z1743⟩,⟨Z2735,(R Z7448 u28 28),Z2735,Z2735⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4455 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R Z5461 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1824 36),(R Z6004 u99 99),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2839,(R Z7689 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z316 7),Z4788,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),(R Z5571 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2024 u99 99),Z6328,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u75 Z523 75),(R Z4891 u120 120),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5739 u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6548 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z5308 u117 117),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1584,(R Z5822 u127 127),Z1584,Z1584⟩,⟨(R u121 Z2547 121),(R Z6891 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4575 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1003 84),Z5482,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7747 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4815,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5614 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z6392,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u75 Z575 75),Z5214,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u84 Z1428 84),Z5759,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2388 126),Z6612,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613⟩,⟨⟨(R u78 Z785 78),(R Z5379 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1635,Z5841,Z1635,Z1635⟩,⟨Z2620,Z6976,Z2620,Z2620⟩,Z4212⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4659 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1021 84),(R Z5504 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1922 u117 117),Z6126,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),(R Z7781 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4837 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),(R Z5637 u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2183 u108 108),Z6446,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3372⟩,⟨⟨(R u78 Z628 78),Z5266,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5779 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2428,Z6680,Z2428,Z2428⟩,Z3719⟩,⟨⟨(R u1 Z817 1),(R Z5402 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R (R Z5861 u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2677,Z7026,Z2677,Z2677⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨Z270,(R (R Z4719 u117 117) u127 127),Z270,Z270⟩,⟨(R Z1074 u117 117),(R Z5538 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1981 7),Z6260,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3048 121)⟩,⟨⟨Z456,Z4870,Z456,Z456⟩,⟨(R u121 Z1276 121),Z5717,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2249 44),Z6500,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3489⟩,⟨⟨(R u78 Z691 78),Z5290,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u126 Z1544 126),Z5800,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2489,(R Z6845 u28 28),Z2489,Z2489⟩,Z3830⟩,⟨⟨(R u84 Z892 84),Z5426,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,Z5970,Z1756,Z1756⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7526 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4467 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),Z5467,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1828 36),Z6012,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2850,(R Z7733 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z321 71),(R Z4796 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5578 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2042 36),Z6348,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z4895 u120 120),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u75 Z1375 75),(R Z5744 u120 120),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2334,(R Z6562 u28 28),Z2334,Z2334⟩,Z3569⟩,⟨⟨(R u71 Z745 71),Z5322,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1600,(R Z5827 u127 127),Z1600,Z1600⟩,⟨(R u54 Z2573 54),(R Z6922 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4607 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),Z5488,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1888,Z6068,Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R (R Z7752 u28 28) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4823 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5618,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6408,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z583,Z5224,Z583,Z583⟩,⟨Z1432,Z5763,Z1432,Z1432⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6632 u99 99),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3619⟩,⟨⟨Z791,Z5383,Z791,Z791⟩,⟨Z1641,(R Z5846 u127 127),Z1641,Z1641⟩,⟨Z2646,(R Z6992 u28 28),Z2646,Z2646⟩,Z4223⟩⟩,⟨⟨⟨Z194,(R Z4680 u117 117),Z194,Z194⟩,⟨Z1032,Z5510,Z1032,Z1032⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7801 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4854,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u84 Z1225 84),Z5641,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2188 u108 108),(R Z6456 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3382⟩,⟨⟨(R u78 Z635 78),(R Z5274 u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1495,(R Z5784 u117 117),Z1495,Z1495⟩,⟨Z2434,Z6704,Z2434,Z2434⟩,Z3752⟩,⟨⟨(R u65 Z845 65),(R Z5408 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R (R Z5865 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2694,(R Z7136 u28 28),Z2694,Z2694⟩,Z4328⟩⟩,⟨⟨⟨Z289,(R (R Z4727 u120 120) u127 127),Z289,Z289⟩,⟨Z1079,Z5549,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6276,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3071⟩,⟨⟨Z470,(R Z4875 u127 127),Z470,Z470⟩,⟨Z1282,(R Z5722 u120 120),Z1282,Z1282⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6512,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,Z3505⟩,⟨⟨(R u78 Z701 78),(R Z5295 u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1554,Z5805,Z1554,Z1554⟩,⟨(R Z2501 u108 108),(R Z6849 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3840⟩,⟨⟨(R u84 Z901 84),Z5433,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),Z5978,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7589 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R Z4405 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4540 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z5471,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z6024,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7738 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4800,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5583 u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2054,Z6358,Z2054,Z2054⟩,(R u126 Z3206 126)⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4900 u117 117) u127 127),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1389,(R (R Z5749 u117 117) u127 127),Z1389,Z1389⟩,⟨Z2344,(R Z6576 u99 99),Z2344,Z2344⟩,Z3589⟩,⟨⟨(R u71 Z751 71),(R Z5348 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1604 u127 127),(R (R Z5832 u117 117) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2602,Z6931,Z2602,Z2602⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1011 84),(R Z5493 u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1897,Z6084,Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R Z7761 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4829,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,(R Z5624 u127 127),Z1197,Z1197⟩,⟨(R u121 Z2125 121),Z6420,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3321⟩,⟨⟨(R Z598 u108 108),(R Z5232 u120 120),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1437 84),(R Z5770 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2407,(R Z6646 u99 99),Z2407,Z2407⟩,Z3656⟩,⟨⟨(R u78 Z798 78),(R Z5389 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1652,(R Z5853 u117 117),Z1652,Z1652⟩,⟨(R Z2665 u99 99),(R Z7000 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4691 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5514,Z1046,Z1046⟩,⟨Z1957,Z6164,Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z7826 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4861,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u57 Z1242 57),(R Z5646 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2215 u11 11),Z6472,(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3388⟩,⟨⟨(R u78 Z679 78),Z5280,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1499,(R Z5788 u127 127),Z1499,Z1499⟩,⟨(R Z2452 u127 127),Z6713,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3757⟩,⟨⟨(R u65 Z853 65),(R (R Z5414 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R (R Z5869 u117 117) u120 120),Z1712,Z1712⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7413 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4776,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u54 Z1089 54),(R Z5558 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1996 7),Z6296,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3106⟩,⟨⟨(R u78 Z478 78),(R Z4880 u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5728 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6528,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,Z3522⟩,⟨⟨Z705,(R Z5300 u120 120),Z705,Z705⟩,⟨Z1566,(R Z5812 u117 117),Z1566,Z1566⟩,⟨(R Z2505 u108 108),Z6860,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3860⟩,⟨⟨(R u84 Z905 84),Z5437,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1771 36),Z5988,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2825,(R Z7594 u28 28),Z2825,Z2825⟩,Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4435,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,Z5454,Z915,Z915⟩,⟨(R u36 Z1821 36),Z5998,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2833,(R Z7647 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u7 Z306 7),Z4782,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u118 118),(R Z5563 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2018 71),(R Z6312 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u78 Z484 78),(R Z4888 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1340,Z5736,Z1340,Z1340⟩,⟨(R u44 (R u36 Z2262 36) 44),(R (R Z6542 u28 28) u99 99),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,Z3547⟩,⟨⟨(R u7 Z720 7),Z5305,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,Z5818,Z1580,Z1580⟩,⟨(R u121 Z2535 121),Z6875,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4551 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),(R Z5478 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u36 Z1837 36),Z6048,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2888,(R Z7743 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z334,(R Z4810 u120 120),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z5607 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6374 u99 99),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u44 Z564 44),Z5206,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u84 Z1425 84),Z5755,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2382 126),Z6600,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3608⟩,⟨⟨(R Z780 u14 14),Z5373,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5838,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u118 118),Z6968,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4645 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5500 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1919,Z6110,Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z7771,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4834 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),Z5633,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u44 Z2151 44),Z6440,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3333⟩,⟨⟨(R Z621 u14 14),Z5262,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1461,(R Z5776 u120 120),Z1461,Z1461⟩,⟨Z2423,Z6664,Z2423,Z2423⟩,Z3670⟩,⟨⟨Z809,(R Z5399 u117 117),Z809,Z809⟩,⟨Z1657,(R Z5858 u117 117),Z1657,Z1657⟩,⟨Z2671,Z7022,Z2671,Z2671⟩,Z4272⟩⟩,⟨⟨⟨Z247,(R (R Z4711 u117 117) u120 120),Z247,Z247⟩,⟨Z1060,Z5519,Z1060,Z1060⟩,⟨(R Z1975 u118 118),Z6248,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨Z440,(R Z4867 u127 127),Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5713 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2246 44),Z6492,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3449⟩,⟨⟨(R u78 Z684 78),Z5287,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 Z1539 126),Z5796,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2472 44),(R (R Z6841 u28 28) u99 99),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3821⟩,⟨⟨Z882,Z5423,Z882,Z882⟩,⟨Z1744,Z5956,Z1744,Z1744⟩,⟨(R Z2745 u61 61),(R Z7451 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4369⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4456 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R Z5463 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1825 36),Z6006,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2840,(R (R Z7690 u28 28) u99 99),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z317 7),Z4789,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,(R Z5573 u117 117),Z1129,Z1129⟩,⟨Z2030,Z6332,Z2030,Z2030⟩,(R u126 Z3195 126)⟩,⟨⟨(R u75 Z529 75),Z4892,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u75 Z1370 75),(R Z5740 u120 120),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6550 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3564⟩,⟨⟨(R u71 Z739 71),(R (R Z5309 u117 117) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1585,(R Z5824 u117 117),Z1585,Z1585⟩,⟨(R u121 Z2548 121),(R Z6894 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4579 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1004 84),(R Z5484 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1876,Z6058,Z1876,Z1876⟩,⟨(R u121 Z2949 121),(R (R Z7748 u28 28) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4818,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5615,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6394,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u75 Z577 75),(R Z5218 u117 117),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u84 Z1429 84),(R Z5760 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6620,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3614⟩,⟨⟨(R u78 Z787 78),Z5380,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1637,(R Z5842 u127 127),Z1637,Z1637⟩,⟨Z2623,Z6977,Z2623,Z2623⟩,Z4215⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4663 u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1022 84),(R (R Z5505 u117 117) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1923 u117 117),Z6128,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7785,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4850,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1219 84),Z5638,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2185 u108 108),Z6448,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3373⟩,⟨⟨(R u78 Z629 78),(R Z5267 u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5780 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z6682,Z2429,Z2429⟩,Z3735⟩,⟨⟨(R u1 Z823 1),(R Z5404 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5862 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u36 Z2678 36),Z7035,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4308⟩⟩,⟨⟨⟨(R Z271 u14 14),(R (R Z4720 u117 117) u127 127),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1075 u117 117),(R Z5539 u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1984 7),Z6264,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z462 u14 14),(R Z4872 u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1277 121),Z5719,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6504,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,Z3498⟩,⟨⟨(R u78 Z695 78),(R Z5291 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5802,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2490,(R Z6846 u28 28),Z2490,Z2490⟩,Z3833⟩,⟨⟨(R u84 Z894 84),(R Z5427 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,Z5972,Z1757,Z1757⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7568 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z5468,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z6018,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z7734 u28 28) u99 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4797,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5580 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z6352,Z2044,Z2044⟩,(R u126 Z3202 126)⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R Z4897 u127 127),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u75 Z1379 75),Z5745,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2336,(R Z6564 u28 28),Z2336,Z2336⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R Z5323 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1601 u127 127),(R Z5828 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2576,Z6923,Z2576,Z2576⟩,Z4007⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4611 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z5489,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,(R Z6074 u99 99),Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R (R Z7753 u28 28) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4825 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5621 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z6410 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3318⟩,⟨⟨Z584,Z5227,Z584,Z584⟩,⟨Z1433,(R Z5765 u120 120),Z1433,Z1433⟩,⟨Z2401,(R Z6634 u99 99),Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u78 Z795 78),Z5384,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1642,(R (R Z5847 u117 117) u120 120),Z1642,Z1642⟩,⟨(R Z2660 u99 99),(R (R Z6994 u28 28) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4683 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1034,Z5511,Z1034,Z1034⟩,⟨(R u54 Z1934 54),(R Z6142 u99 99),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3018,Z7809,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),(R Z4855 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1232 u120 120),(R Z5642 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2189,Z6460,Z2189,Z2189⟩,Z3384⟩,⟨⟨Z641,Z5275,Z641,Z641⟩,⟨Z1496,(R (R Z5785 u117 117) u127 127),Z1496,Z1496⟩,⟨(R Z2448 u127 127),Z6708,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3754⟩,⟨⟨(R u65 Z847 65),(R Z5409 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5866 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2696 84),(R Z7322 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4331⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4768,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u54 Z1080 54),(R Z5550 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1992 7),Z6284,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z472 78),Z4876,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1288,(R Z5724 u127 127),Z1288,Z1288⟩,⟨(R u44 Z2254 44),Z6516,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3517⟩,⟨⟨(R u78 Z702 78),Z5296,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1556,(R Z5806 u127 127),Z1556,Z1556⟩,⟨(R Z2502 u108 108),Z6851,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3854⟩,⟨⟨(R u84 Z902 84),Z5434,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u100 100),Z5980,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7590 u28 28) u99 99),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4541 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u67 67),(R Z5472 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z6028,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7739 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4802,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5585 u120 120) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z6360,Z2058,Z2058⟩,(R u126 Z3209 126)⟩,⟨⟨Z546,(R Z4901 u120 120),Z546,Z546⟩,⟨Z1421,(R Z5750 u120 120),Z1421,Z1421⟩,⟨Z2345,Z6580,Z2345,Z2345⟩,Z3591⟩,⟨⟨Z758,(R Z5349 u120 120),Z758,Z758⟩,⟨(R Z1605 u127 127),(R (R Z5834 u117 117) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2607 u118 118),Z6934,(R Z2607 u118 118),(R Z2607 u118 118)⟩,(R Z4039 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4635 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1012 84),(R Z5495 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1898,Z6092,Z1898,Z1898⟩,⟨(R u121 Z2957 121),(R Z7762 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4830,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),Z5625,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),(R Z6422 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322⟩,⟨⟨Z599,(R Z5234 u127 127),Z599,Z599⟩,⟨(R u84 Z1438 84),(R Z5771 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2409,(R Z6648 u99 99),Z2409,Z2409⟩,Z3658⟩,⟨⟨(R u78 Z799 78),Z5390,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1653,(R Z5854 u120 120),Z1653,Z1653⟩,⟨Z2666,Z7003,Z2666,Z2666⟩,Z4247⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,Z5515,Z1047,Z1047⟩,⟨Z1961,Z6168,Z1961,Z1961⟩,(R u57 Z3029 57)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4862,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u57 Z1248 57),(R (R Z5647 u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6476,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3415⟩,⟨⟨(R u78 Z680 78),(R Z5282 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 Z1530 126),Z5789,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2453 u127 127),(R Z6769 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3763⟩,⟨⟨(R u65 Z854 65),(R Z5415 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1723 36),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u54 Z2722 54),(R Z7444 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,(R Z4359 u120 120)⟩⟩,⟨⟨⟨Z296,Z4778,Z296,Z296⟩,⟨Z1103,Z5559,Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6300,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3115⟩,⟨⟨(R u78 Z479 78),(R Z4882 u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1328,Z5730,Z1328,Z1328⟩,⟨(R u44 Z2258 44),Z6532,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3524⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1569,(R (R Z5813 u117 117) u127 127),Z1569,Z1569⟩,⟨(R Z2506 u108 108),Z6861,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3861⟩,⟨⟨(R u84 Z906 84),Z5438,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1773 36),(R Z5990 u28 28),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2826,(R Z7595 u28 28),Z2826,Z2826⟩,(R Z4419 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4437,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5456,Z917,Z917⟩,⟨(R u36 Z1822 36),Z6000,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2836,(R Z7653 u99 99),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),(R Z4783 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1126 u118 118),Z5564,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),Z6316,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u78 Z485 78),Z4889,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1341,(R Z5737 u127 127),Z1341,Z1341⟩,⟨Z2295,(R (R Z6544 u28 28) u99 99),Z2295,Z2295⟩,Z3548⟩,⟨⟨(R u7 Z725 7),(R Z5306 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,(R Z5819 u117 117),Z1581,Z1581⟩,⟨(R u121 Z2541 121),Z6876,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4555,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),(R Z5480 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z6052,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2897,(R Z7745 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u7 Z335 7),(R Z4812 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5608,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6376 u99 99),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u75 Z573 75),Z5212,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨Z1426,(R Z5757 u117 117),Z1426,Z1426⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6602 u99 99),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3609⟩,⟨⟨(R Z782 u14 14),Z5375,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5839 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6972 u28 28),Z2613,Z2613⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4647 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5502 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1920 u117 117),Z6114,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),(R Z7776 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4835 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),(R Z5634 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6442,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R Z623 u14 14),(R Z5264 u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5777,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,Z6668,Z2425,Z2425⟩,Z3689⟩,⟨⟨Z811,(R Z5400 u120 120),Z811,Z811⟩,⟨Z1658,(R (R Z5859 u117 117) u127 127),Z1658,Z1658⟩,⟨(R u36 Z2672 36),Z7024,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z4276⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4712 u117 117) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1072 u117 117),(R Z5520 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u118 118),Z6252,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨Z443,Z4868,Z443,Z443⟩,⟨(R u121 Z1271 121),(R Z5714 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6494 u28 28),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,Z3469⟩,⟨⟨(R u78 Z689 78),(R Z5288 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1541 126),(R Z5798 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2482,(R Z6842 u28 28),Z2482,Z2482⟩,Z3823⟩,⟨⟨(R Z887 u20 20),Z5424,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1746,Z5960,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z7491 u28 28),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,Z4372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4459 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,Z5464,Z943,Z943⟩,⟨(R u44 (R u36 Z1826 36) 44),Z6008,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2842,(R Z7692 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),Z4793,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5576 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2036 36),Z6340,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u75 Z535 75),(R Z4893 u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1372,Z5741,Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6552 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3566⟩,⟨⟨(R u71 Z740 71),(R Z5310 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1590,(R Z5825 u120 120),Z1590,Z1590⟩,⟨(R Z2556 u117 117),Z6899,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4584,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1005 84),(R Z5485 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1879,Z6060,Z1879,Z1879⟩,⟨(R u121 Z2950 121),(R (R Z7749 u28 28) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4820,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R Z5616 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6400,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u75 Z578 75),(R Z5219 u120 120),(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1430,Z5761,Z1430,Z1430⟩,⟨(R u126 Z2391 126),Z6622,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3615⟩,⟨⟨(R u78 Z788 78),(R Z5381 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1638,(R Z5843 u117 117),Z1638,Z1638⟩,⟨Z2632,Z6979,Z2632,Z2632⟩,Z4219⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4671 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1023,(R Z5506 u120 120),Z1023,Z1023⟩,⟨Z1924,(R Z6130 u28 28),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7796,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z387,Z4851,Z387,Z387⟩,⟨(R u84 Z1220 84),(R Z5639 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2186 u108 108),Z6450,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3375⟩,⟨⟨(R u78 Z631 78),Z5269,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1487,(R Z5782 u127 127),Z1487,Z1487⟩,⟨Z2431,Z6684,Z2431,Z2431⟩,Z3739⟩,⟨⟨(R u65 Z840 65),(R Z5405 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R (R Z5863 u117 117) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u36 Z2680 36),(R Z7097 u28 28),(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R Z4723 u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1076,(R Z5541 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z6268 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z467 78),(R Z4873 u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1279 121),Z5720,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6506 u99 99),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,Z3500⟩,⟨⟨(R u78 Z699 78),Z5292,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5803 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2495,(R Z6847 u28 28),Z2495,Z2495⟩,Z3835⟩,⟨⟨Z897,Z5429,Z897,Z897⟩,⟨Z1758,Z5974,Z1758,Z1758⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7578 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4537 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z5469 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u36 Z1830 36),Z6020,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7735 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4798 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z5581 u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2047 36),Z6354,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z4898 u117 117) u120 120),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u75 Z1381 75),(R (R Z5747 u117 117) u120 120),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2339,(R Z6568 u28 28),Z2339,Z2339⟩,Z3574⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5324 u120 120),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R Z1602 u127 127),(R Z5829 u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2589,Z6926,Z2589,Z2589⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4619 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1009 84),(R Z5490 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1894,(R Z6076 u99 99),Z1894,Z1894⟩,⟨(R u121 Z2954 121),(R Z7754 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4827,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1177,(R Z5622 u120 120),Z1177,Z1177⟩,⟨(R u121 Z2121 121),(R Z6412 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3319⟩,⟨⟨Z586,Z5230,Z586,Z586⟩,⟨(R u84 Z1434 84),(R Z5767 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2402,(R Z6636 u99 99),Z2402,Z2402⟩,Z3645⟩,⟨⟨(R u78 Z796 78),(R Z5386 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1646,(R Z5850 u120 120),Z1646,Z1646⟩,⟨Z2661,(R Z6995 u28 28),Z2661,Z2661⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4684 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5512,Z1038,Z1038⟩,⟨Z1951,Z6160,Z1951,Z1951⟩,⟨(R u57 Z3019 57),Z7810,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4856 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R Z5643 u117 117),Z1235,Z1235⟩,⟨(R u44 Z2190 44),Z6464,(R u44 Z2190 44),(R u44 Z2190 44)⟩,Z3385⟩,⟨⟨Z644,(R Z5276 u127 127),Z644,Z644⟩,⟨Z1497,(R Z5786 u120 120),Z1497,Z1497⟩,⟨(R Z2450 u127 127),Z6710,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3755⟩,⟨⟨(R u65 Z849 65),(R (R Z5412 u117 117) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R (R Z5867 u120 120) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2701 84),(R Z7354 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4332⟩⟩,⟨⟨⟨(R u78 Z291 78),Z4770,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1082,Z5551,Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6288,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3102⟩,⟨⟨(R u78 Z473 78),Z4877,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5725,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2255 44),Z6524,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3519⟩,⟨⟨(R u78 Z703 78),(R Z5297 u127 127),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1557,(R Z5808 u120 120),Z1557,Z1557⟩,⟨(R Z2503 u108 108),(R Z6856 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3858⟩,⟨⟨(R u84 Z903 84),Z5435,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u100 100),Z5984,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7591 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4408 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4543 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z5473,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u36 Z1834 36),Z6040,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u54 Z2882 54),(R Z7740 u28 28),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨(R u71 Z331 71),Z4805,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5586 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z6362 u28 28),Z2071,Z2071⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨Z557,(R (R Z4902 u120 120) u127 127),Z557,Z557⟩,⟨(R u84 Z1422 84),(R (R Z5751 u120 120) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2346,Z6584,Z2346,Z2346⟩,Z3593⟩,⟨⟨Z775,Z5350,Z775,Z775⟩,⟨Z1606,(R Z5835 u120 120),Z1606,Z1606⟩,⟨(R Z2608 u118 118),Z6940,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z4191⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4636 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),(R Z5496 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1899,Z6094,Z1899,Z1899⟩,⟨(R u121 Z2958 121),(R Z7767 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4831,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1204 u20 20),(R Z5628 u117 117),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2128 121),(R Z6424 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3324⟩,⟨⟨Z615,(R Z5243 u117 117),Z615,Z615⟩,⟨Z1439,Z5772,Z1439,Z1439⟩,⟨Z2413,(R Z6650 u99 99),Z2413,Z2413⟩,Z3661⟩,⟨⟨(R u78 Z800 78),(R Z5393 u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1654,Z5855,Z1654,Z1654⟩,⟨Z2667,Z7008,Z2667,Z2667⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4699 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,Z5516,Z1049,Z1049⟩,⟨Z1963,Z6236,Z1963,Z1963⟩,(R u57 Z3030 57)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4864 u117 117),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u57 Z1253 57),(R (R Z5649 u117 117) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2243 44),Z6484,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3443⟩,⟨⟨(R u78 Z681 78),(R Z5284 u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 Z1533 126),Z5790,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2454,(R Z6808 u28 28),Z2454,Z2454⟩,Z3787⟩,⟨⟨(R u65 Z856 65),Z5420,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1724 36),(R (R Z5871 u117 117) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u54 Z2723 54),(R Z7445 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4779,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,Z5560,Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6304,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3118 u108 108)⟩,⟨⟨Z480,Z4883,Z480,Z480⟩,⟨Z1336,(R Z5731 u127 127),Z1336,Z1336⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6534 u28 28),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,Z3525⟩,⟨⟨(R u7 Z713 7),(R Z5302 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1574,(R Z5814 u120 120),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6862,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3864⟩,⟨⟨Z908,(R Z5439 u117 117),Z908,Z908⟩,⟨Z1791,(R Z5992 u28 28),Z1791,Z1791⟩,⟨Z2827,(R Z7596 u28 28),Z2827,Z2827⟩,(R Z4420 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4444,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R Z5460 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z6002 u99 99),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2837,Z7658,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),Z4786,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u118 118),(R Z5565 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2023 71),(R Z6324 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z490,(R Z4890 u117 117),Z490,Z490⟩,⟨(R Z1363 u28 28),Z5738,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z6546 u28 28),Z2310,Z2310⟩,Z3550⟩,⟨⟨(R u71 Z733 71),(R (R Z5307 u117 117) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,(R Z5820 u120 120),Z1582,Z1582⟩,⟨(R u121 Z2542 121),Z6877,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4567,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z5481,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u36 Z1841 36),Z6054,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R u57 Z2945 57),(R Z7746 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4813,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5613 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6384,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u75 Z574 75),Z5213,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1427,(R Z5758 u120 120),Z1427,Z1427⟩,⟨(R u126 Z2386 126),(R Z6604 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3610⟩,⟨⟨Z783,(R Z5378 u117 117),Z783,Z783⟩,⟨Z1634,(R Z5840 u120 120),Z1634,Z1634⟩,⟨Z2619,Z6973,Z2619,Z2619⟩,Z4203⟩⟩,⟨⟨⟨Z141,(R Z4648 u127 127),Z141,Z141⟩,⟨(R u84 Z1019 84),(R (R Z5503 u117 117) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1921 u117 117),Z6122,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),(R Z7777 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4836,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R Z5635 u120 120),Z1210,Z1210⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,Z3353⟩,⟨⟨Z625,(R Z5265 u120 120),Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5778 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2427,Z6672,Z2427,Z2427⟩,Z3713⟩,⟨⟨(R u1 Z814 1),Z5401,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5860 u120 120),Z1659,Z1659⟩,⟨(R u36 Z2674 36),Z7025,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4288⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4716 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1073 u117 117),Z5534,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,(R Z6256 u28 28),Z1977,Z1977⟩,(R u121 Z3047 121)⟩,⟨⟨Z454,Z4869,Z454,Z454⟩,⟨(R u121 Z1274 121),Z5715,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2248 44),(R Z6496 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3472⟩,⟨⟨(R u78 Z690 78),(R Z5289 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5799 u120 120),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2488,(R Z6843 u28 28),Z2488,Z2488⟩,Z3824⟩,⟨⟨(R u84 Z891 84),Z5425,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,Z5968,Z1755,Z1755⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z7524 u28 28) u99 99),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z944 84),Z5465,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6010,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2848,(R Z7695 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),(R Z4795 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5577 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2041 36),Z6344,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u75 Z538 75),(R Z4894 u117 117),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u75 Z1373 75),(R Z5743 u117 117),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R Z2321 u61 61),(R Z6560 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3568⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5311 u120 120) u127 127),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1591,Z5826,Z1591,Z1591⟩,⟨Z2560,Z6920,Z2560,Z2560⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4587 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1006 84),(R Z5487 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1885,(R Z6062 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2951 121),(R (R Z7751 u28 28) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4822 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5617,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6404,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u75 Z580 75),Z5222,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨(R u84 Z1431 84),Z5762,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6628,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3616⟩,⟨⟨Z790,Z5382,Z790,Z790⟩,⟨Z1640,(R Z5844 u120 120),Z1640,Z1640⟩,⟨Z2634,Z6981,Z2634,Z2634⟩,Z4221⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4679 u117 117),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1025,(R Z5508 u127 127),Z1025,Z1025⟩,⟨Z1928,Z6134,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7798 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4853,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R Z5640 u120 120),Z1222,Z1222⟩,⟨Z2187,Z6452,Z2187,Z2187⟩,Z3378⟩,⟨⟨(R u78 Z632 78),(R Z5273 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1490,(R (R Z5783 u117 117) u120 120),Z1490,Z1490⟩,⟨Z2432,Z6688,Z2432,Z2432⟩,Z3741⟩,⟨⟨(R u65 Z843 65),Z5406,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5864 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u36 Z2683 36),(R Z7132 u28 28),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4316⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4724 u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1077,Z5544,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z6272,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3060 121)⟩,⟨⟨Z469,Z4874,Z469,Z469⟩,⟨(R u121 Z1280 121),(R Z5721 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2252 44),(R Z6508 u99 99),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3501⟩,⟨⟨(R u78 Z700 78),(R Z5294 u117 117),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1553,(R Z5804 u120 120),Z1553,Z1553⟩,⟨Z2500,Z6848,Z2500,Z2500⟩,Z3839⟩,⟨⟨Z899,Z5432,Z899,Z899⟩,⟨(R Z1759 u100 100),Z5976,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7588 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4539 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),(R Z5470 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u36 Z1831 36),Z6022,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7736 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4799,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5582 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2048 36),Z6356,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4899 u117 117),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u75 Z1384 75),(R Z5748 u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2342,Z6572,Z2342,Z2342⟩,Z3575⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z5336 u117 117),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z1603 u127 127),(R Z5831 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2596,Z6929,Z2596,Z2596⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4621,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R Z5491 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1895,Z6080,Z1895,Z1895⟩,⟨(R u121 Z2955 121),(R Z7760 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4828,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5623,Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6416,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3320⟩,⟨⟨Z589,(R Z5231 u117 117),Z589,Z589⟩,⟨(R u84 Z1435 84),Z5768,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,(R Z6644 u99 99),Z2404,Z2404⟩,Z3649⟩,⟨⟨(R u78 Z797 78),(R Z5387 u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1651,(R (R Z5851 u120 120) u127 127),Z1651,Z1651⟩,⟨(R Z2663 u99 99),(R Z6996 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4687,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z5513,Z1044,Z1044⟩,⟨Z1954,Z6162,Z1954,Z1954⟩,⟨(R u57 Z3020 57),(R Z7825 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4859,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5644 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2194 44),(R Z6468 u99 99),(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3386⟩,⟨⟨Z651,Z5277,Z651,Z651⟩,⟨Z1498,(R (R Z5787 u120 120) u127 127),Z1498,Z1498⟩,⟨(R Z2451 u127 127),Z6712,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3756⟩,⟨⟨(R u65 Z851 65),(R Z5413 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1706 u99 99),(R Z5868 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u84 Z2707 84),(R (R Z7355 u28 28) u99 99),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4344⟩⟩,⟨⟨⟨Z292,Z4774,Z292,Z292⟩,⟨Z1088,Z5553,Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6292,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3104⟩,⟨⟨(R u78 Z477 78),(R Z4879 u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5726,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6526,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,Z3521⟩,⟨⟨(R u78 Z704 78),(R Z5299 u117 117),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1560,(R (R Z5811 u117 117) u120 120),Z1560,Z1560⟩,⟨Z2504,Z6858,Z2504,Z2504⟩,Z3859⟩,⟨⟨(R u84 Z904 84),Z5436,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1764 u100 100),Z5986,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7592 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4411 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4547,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z5474,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z6044,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2884,(R (R Z7741 u28 28) u99 99),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z332 71),Z4807,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5604 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6364 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3229⟩,⟨⟨(R u44 Z559 44),(R Z5204 u117 117),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1423,Z5753,Z1423,Z1423⟩,⟨(R u126 Z2377 126),Z6592,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3595⟩,⟨⟨Z777,(R Z5369 u117 117),Z777,Z777⟩,⟨Z1614,(R (R Z5836 u120 120) u127 127),Z1614,Z1614⟩,⟨Z2610,(R Z6961 u28 28),Z2610,Z2610⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4639 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1014 84),(R Z5498 u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1902,Z6100,Z1902,Z1902⟩,⟨(R u121 Z2959 121),(R Z7768 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4832,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5631 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2131,Z6428,Z2131,Z2131⟩,Z3325⟩,⟨⟨Z618,Z5260,Z618,Z618⟩,⟨(R u84 Z1440 84),Z5774,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2415,(R Z6652 u99 99),Z2415,Z2415⟩,Z3663⟩,⟨⟨Z803,(R Z5394 u120 120),Z803,Z803⟩,⟨Z1655,(R Z5856 u127 127),Z1655,Z1655⟩,⟨Z2668,(R Z7016 u99 99),Z2668,Z2668⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4700 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z5517 u117 117),Z1051,Z1051⟩,⟨(R Z1971 u118 118),Z6240,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z430 65),(R Z4865 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R (R Z5651 u120 120) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z6486,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,Z3446⟩,⟨⟨(R u78 Z682 78),Z5285,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u126 Z1535 126),(R Z5793 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2461 44),(R Z6839 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3789⟩,⟨⟨Z859,Z5421,Z859,Z859⟩,⟨(R u36 Z1726 36),(R (R Z5872 u120 120) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u54 Z2729 54),(R (R Z7446 u28 28) u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4364⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4780 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1108,Z5561,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6308,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3119⟩,⟨⟨Z481,(R Z4886 u120 120),Z481,Z481⟩,⟨Z1337,(R Z5734 u117 117),Z1337,Z1337⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6536 u28 28),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,Z3545⟩,⟨⟨(R u7 Z714 7),(R Z5303 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1577,(R (R Z5815 u120 120) u127 127),Z1577,Z1577⟩,⟨(R u57 Z2512 57),(R Z6864 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩,⟨⟨Z909,(R Z5440 u120 120),Z909,Z909⟩,⟨(R u36 Z1819 36),Z5994,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2828,(R Z7643 u28 28),Z2828,Z2828⟩,Z4431⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29247 ok29247)
