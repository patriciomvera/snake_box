import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s39556 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 8191102048734865047574) (lf 57349)) (node (lf 123156108116112) (lf 112159246762060) (lf 123156108116112) (lf 123156108116112)) (node (lf 175926223028256) (lf 8486367065097252634678) (lf 175926223028256) (lf 175926223028256)) (node (lf 8265136760400524181660) (lf 1103472079396962336) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 221195) (lf 3522881) (lf 891813892027105312) (lf 221195)) (node (lf 12416589991) (lf 9060614250) (lf 12416589991) (lf 12416589991)) (node (lf 125908377182341) (lf 8486529200181396406336) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099005867796758692) (lf 1103512764549021776) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7674638256168252833928) (lf 3391859) (lf 7305793452179133595690) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 8486529180390187106332) (lf 12819226795) (lf 12819226795)) (node (lf 121509793849485) (lf 8412724221582542372950) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574827) (lf 7010429357724455305228) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 85232590831888008332066826) (lf 1116987274648551468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091735) (lf 1116987273641852972) (lf 105015777091735) (lf 105015777091735)) (node (lf 186922681647124) (lf 126452293779558) (lf 186922681647124) (lf 186922681647124)) (node (lf 16577781943) (lf 6125039689778361270292) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597573) (lf 3375389) (lf 7674701301061115166742) (lf 1597573)) (node (lf 15235080355) (lf 116556688949259) (lf 15235080355) (lf 15235080355)) (node (lf 141300197695649) (lf 8265105215404137693238) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610245099727) (lf 1103490771363348516) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 112711552868493) (lf 3178833) (lf 8781541979780278698016) (lf 112711552868493)) (node (lf 828759099600830600) (lf 8043555121041219354652) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023109831) (lf 8412679180088710447180) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288199) (lf 6272568599774962565128) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 999903583229689918) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 8412526040109193527340) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731143) (lf 1117010363386036310) (lf 7449731143) (lf 7449731143)) (node (lf 131407076245678) (lf 828747003226963980) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1279039888305635340) (lf 98963563118599) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115288719541) (lf 864790092018352180) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038151) (lf 134702523547656) (lf 14967038151) (lf 14967038151)) (node (lf 2105565) (lf 7674593213570546450452) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 828750302701420570) (lf 4630585349)) (node (lf 12148121765) (lf 119855827992666) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 8486529194683838267446) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 1103490771766001706) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044590002182) (lf 3359067) (lf 8560181053094384680996) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 810733703289798684) (lf 24741897609229) (lf 24741897609229)) (node (lf 1613961) (lf 112157703094348) (lf 1613961) (lf 1613961)) (node (lf 62129454243941) (lf 7674566185375712411656) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339626117) (lf 954848891969896476) (lf 1044957171689521246) (lf 99516339626117)) (node (lf 12148170899) (lf 7896125292435443646508) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502292496) (lf 119854284488794) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 679987) (lf 8191102043237306908684) (lf 679987) (lf 679987))) (node (node (lf 8117288054694580748428) (lf 1008906381149601846) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 104466222563498) (lf 954862085505450036) (lf 104466222563498) (lf 104466222563498)) (node (lf 1843413) (lf 1103490769752735756) (lf 1843413) (lf 1843413)) (node (lf 3195139) (lf 8191246162823429537812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3473717) (lf 7231862355198526914592) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 125353386131556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 11953940565911115702276) (lf 918839884616663104) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15369789635) (lf 134705074077790) (lf 15369789635) (lf 15369789635))) (node (node (lf 2214731785) (lf 3391845) (lf 7674737338654227218470) (lf 2214731785)) (node (lf 1433647) (lf 954848890023739420) (lf 1433647) (lf 1433647)) (node (lf 927853687049044106) (lf 9150611997831264501844) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2040041) (lf 1071957875511640072) (lf 2040041) (lf 2040041))) (node (node (lf 84023517546408279781031942) (lf 819749693805658123) (lf 8781650087062056714310) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 981879284283686956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107619411) (lf 123153758896224) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 8560181039900245147660) (lf 2007221) (lf 2007221))) (node (node (lf 4362346527) (lf 1008911876090232843) (lf 4362346527) (lf 4362346527)) (node (lf 35738356211759) (lf 8486529193584326639668) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245001371) (lf 1103466581167652886) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 7231844335302459260950) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548869) (lf 3277079) (lf 7674611229068567592982) (lf 548869)) (node (lf 1335331) (lf 963886877818667092) (lf 1335331) (lf 1335331)) (node (lf 106115691421857) (lf 7822338321638029361206) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690001999) (lf 1103486373048336416) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1269899) (lf 3227973) (lf 1071957877122252832) (lf 1269899)) (node (lf 15637880999) (lf 136347495776267) (lf 15637880999) (lf 15637880999)) (node (lf 56630687948871) (lf 1026926276613275712) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 5903624711100845686792) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3422724115) (lf 3375481) (lf 8781541985277836836906) (lf 3422724115)) (node (lf 16040583343) (lf 1026906485403975708) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769868) (lf 9150593984532266614870) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574767) (lf 7674512144379207122956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120407060603027) (lf 918833289358835764) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669463) (lf 7822239241346715402292) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295802005) (lf 136347495825514) (lf 14295802005) (lf 14295802005)) (node (lf 206716307161192) (lf 7231844334202947633172) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1597575) (lf 3490077) (lf 7674728322658879438870) (lf 1597575)) (node (lf 1351717) (lf 1008923970718318603) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 963870383332311094) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123160269340878) (lf 1103475378334548006) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 6346382602072256233604) (lf 3293521) (lf 828753601907441700) (lf 6346382602072256233604)) (node (lf 1044936280432230536) (lf 6715425576528734748700) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15637995717) (lf 981896876067078220) (lf 15637995717) (lf 15637995717)) (node (lf 127008828350631) (lf 7305586267904576503816) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5704425491) (lf 85770966892555) (lf 1044942878038360132) (lf 5704425491)) (node (lf 106114751766673) (lf 7527091331768779194412) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 8486511200076538052698) (lf 14966989007) (lf 14966989007)) (node (lf 7584211049) (lf 7674539165976971395084) (lf 7584211049) (lf 7584211049))) (node (node (lf 88521223397517) (lf 1116991672695062580) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 8043699249423435006004) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430036119) (lf 1103492968507588616) (lf 14430036119) (lf 14430036119)) (node (lf 1810621) (lf 7674638249566820237332) (lf 1810621) (lf 1810621)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 7305658335394219212826) (lf 2483200005)) (node (lf 15369412773) (lf 119856096477274) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 1026920779055136822) (lf 15235375299) (lf 15235375299)) (node (lf 17248821457) (lf 1103486374122078256) (lf 17248821457) (lf 17248821457))) (node (node (lf 1695889) (lf 3490139) (lf 828759099599880230) (lf 1695889)) (node (lf 3020201997) (lf 8412535038512355262492) (lf 3020201997) (lf 3020201997)) (node (lf 1908873) (lf 8043744303011894837332) (lf 1908873) (lf 1908873)) (node (lf 1621357445551800420) (lf 828753600028393480) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 810733704834072708) (lf 1008892084880637963) (lf 7674737351848366751806) (lf 810733704834072708)) (node (lf 1466531) (lf 918828889500385324) (lf 1466531) (lf 1466531)) (node (lf 14027448525) (lf 119855224062042) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 8560054939110678544396) (lf 2007251) (lf 2007251))) (node (node (lf 8117414157133615890572) (lf 100062672109575) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 104465551409306) (lf 8486466143189543338036) (lf 104465551409306) (lf 104465551409306)) (node (lf 136354475983060) (lf 1103469879568367636) (lf 136354475983060) (lf 136354475983060)) (node (lf 3285391) (lf 8191291198819703324692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 319495) (lf 3408183) (lf 6494001599448057430048) (lf 319495)) (node (lf 12282290339) (lf 125353386180708) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289283) (lf 954868681635692608) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 1103509464806129726) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 5436088337) (lf 3228009) (lf 8191264187117543702566) (lf 5436088337)) (node (lf 7449485359) (lf 8043744272225569259548) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 9150621005030519259220) (lf 1679437) (lf 1679437)) (node (lf 925803) (lf 7674737322161552801800) (lf 925803) (lf 925803))) (node (node (lf 963870385950048390) (lf 963864887317676076) (lf 8781695136252470034526) (lf 963870385950048390)) (node (lf 34638307680295) (lf 1008900882047959084) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430150867) (lf 1035953265735155812) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 8781559983183671934988) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830173) (lf 105562445267008) (lf 6509830173) (lf 6509830173)) (node (lf 69823350956063) (lf 1026919679543509044) (lf 69823350956063) (lf 69823350956063)) (node (lf 990912328639266970) (lf 1103478675795738646) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 8560009908611962896406) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3490073) (lf 855785094336987158) (lf 548875)) (node (lf 3422871587) (lf 1026937272333533268) (lf 3422871587) (lf 3422871587)) (node (lf 106115691323553) (lf 918834387998048310) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451415) (lf 1103496268653133856) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 42334217805837) (lf 3227975) (lf 8560145022098342395936) (lf 42334217805837)) (node (lf 15637815461) (lf 136347495825419) (lf 15637815461) (lf 15637815461)) (node (lf 12027736550504854511622) (lf 105561572851776) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61029808136231) (lf 7010429355525432049672) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 3473785) (lf 936849889374634032) (lf 10403094675)) (node (lf 62126769446957) (lf 85769424027676) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465227) (lf 1026938370301657174) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324271) (lf 5682272791614206427148) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1286173) (lf 963869282075574283) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 8486322028001467220020) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641470487) (lf 1103458883646619656) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018103) (lf 8191075026037589147668) (lf 17249018103) (lf 17249018103)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8191246163922941165590) (lf 1335443)) (node (lf 10773348923200854310916) (lf 117656804786262) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 1103489671985922086) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 7527046286980775231620) (lf 3424597) (lf 8560081973902582349860) (lf 7527046286980775231620)) (node (lf 10994736874783047434250) (lf 7896017197248293535772) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027382921) (lf 8486529206778466173004) (lf 14027382921) (lf 14027382921)) (node (lf 135805189808295) (lf 8781325793804024987656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3556941829) (lf 117656804573195) (lf 999907981276201030) (lf 3556941829)) (node (lf 3691421747) (lf 819749697295401004) (lf 3691421747) (lf 3691421747)) (node (lf 16040714443) (lf 8486529214475047567450) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 828750301761896460) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103914386186381) (lf 864791193073483830) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622837) (lf 918833288486420532) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 1103512759717183496) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720444884563640382) (lf 936849887495585812) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 999900282681540634) (lf 10000343173)) (node (lf 125905692565637) (lf 123154362876000) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042021443) (lf 1035927978309894198) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005126304) (lf 1103503966308384816) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1695879) (lf 3277151) (lf 882806693175001126) (lf 1695879)) (node (lf 103915460059277) (lf 7896071240443822080028) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033081278531) (lf 8412697198885266473044) (lf 50033081278531) (lf 50033081278531)) (node (lf 136904835916005) (lf 8560036922513145774088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7822230220957683957892) (lf 85770967580700) (lf 8781541999571487998020) (lf 7822230220957683957892)) (node (lf 169328347856916) (lf 954857686116761644) (lf 169328347856916) (lf 169328347856916)) (node (lf 14027432081) (lf 1026943867859796064) (lf 14027432081) (lf 14027432081)) (node (lf 2023603) (lf 909828289194442764) (lf 2023603) (lf 2023603))) (node (node (lf 6375612447) (lf 100064618741814) (lf 6375612447) (lf 6375612447)) (node (lf 1548445) (lf 8412697181293080428596) (lf 1548445) (lf 1548445)) (node (lf 1558297154224275482) (lf 134702523645972) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 828747003898052630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 3244351) (lf 7674593220167616217120) (lf 1368199)) (node (lf 15503646887) (lf 125353386295396) (lf 15503646887) (lf 15503646887)) (node (lf 15369609413) (lf 8265123235300205346880) (lf 15369609413) (lf 15369609413)) (node (lf 7047258149) (lf 1103492972668338246) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456909) (lf 3457387) (lf 8781650069469870669862) (lf 11879456909)) (node (lf 4228243495) (lf 963856089681149980) (lf 4228243495) (lf 4228243495)) (node (lf 42336231399437) (lf 1117009263874408532) (lf 42336231399437) (lf 42336231399437)) (node (lf 925797) (lf 5534689831825006821388) (lf 925797) (lf 925797))) (node (node (lf 2214780937) (lf 1008900880973791243) (lf 2214780937) (lf 2214780937)) (node (lf 11437260579116744491030) (lf 9150611975841031946284) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698602707) (lf 125351842627684) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 6493929535256949604372) (lf 8523800631) (lf 8523800631))) (node (node (lf 6509830161) (lf 105562176995392) (lf 6509830161) (lf 6509830161)) (node (lf 11732696719070564040734) (lf 1035926878798266420) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14832853197) (lf 1103492969447112726) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 7305649325995941199894) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 999900282413105174) (lf 1106053)) (node (lf 12013838499) (lf 116557293158484) (lf 12013838499) (lf 12013838499)) (node (lf 106115557171361) (lf 954863183674900534) (lf 106115557171361) (lf 106115557171361)) (node (lf 105785658228184424664121374) (lf 1103478676735262756) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 81000834017453136398098442) (lf 3162443) (lf 7453376406470775062560) (lf 81000834017453136398098442)) (node (lf 12416589961) (lf 6641602571436743295004) (lf 12416589961) (lf 12416589961)) (node (lf 14430101703) (lf 8043735291414593568844) (lf 14430101703) (lf 14430101703)) (node (lf 128108608643271) (lf 8559955857719852957704) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 12013723795) (lf 3219847) (lf 7453376415266868084784) (lf 12013723795)) (node (lf 91882494649641645491191824) (lf 7527082324569524437036) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5302214727) (lf 1035945569556414550) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 7453160222693544607756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 18143888187405) (lf 1008905281906409524) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925142) (lf 7896071253637961613364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 1103469878763061256) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018041) (lf 7674584206371291693076) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1089541) (lf 3162407) (lf 8191291199919214952470) (lf 1089541)) (node (lf 15369281699) (lf 117656200593419) (lf 15369281699) (lf 15369281699)) (node (lf 13356277955) (lf 8486511180285328752694) (lf 13356277955) (lf 13356277955)) (node (lf 193520556703776) (lf 1103503965637296166) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 385035) (lf 3408215) (lf 1071957877390688292) (lf 385035)) (node (lf 783720904639398026) (lf 8486313007608072929308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1712325) (lf 1026932873683042380) (lf 1712325) (lf 1712325)) (node (lf 9076843046387410583718) (lf 828750301493461000) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980840616371454885892) (lf 810733703893778460) (lf 999910180299456586) (lf 83418980840616371454885892)) (node (lf 3691405331) (lf 8265006130714777223212) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 1026940570264436826) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 8560009903114404757516) (lf 7583965233) (lf 7583965233))) (node (node (lf 103914654638221) (lf 963870384875814966) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819259563) (lf 8486457135990288580660) (lf 12819259563) (lf 12819259563)) (node (lf 16711868629) (lf 1103473177566429196) (lf 16711868629) (lf 16711868629)) (node (lf 17248821441) (lf 7674701299961603538964) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074117765) (lf 3326257) (lf 8781541976481743814682) (lf 11074117765)) (node (lf 56628540137507) (lf 1117015860944044043) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953940565911115702338) (lf 100064014762038) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 6913024067) (lf 134703329247300) (lf 6913024067) (lf 6913024067))) (node (node (lf 1140957193) (lf 3440993) (lf 999900283486847014) (lf 1140957193)) (node (lf 792728653582860428) (lf 918820093407363100) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 113813212455107) (lf 1008922872280514644) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908967) (lf 891813890416492552) (lf 1908967) (lf 1908967))) (node (node (lf 5838659603) (lf 85770362912779) (lf 8781560015069509140550) (lf 5838659603)) (node (lf 99517816152213) (lf 963864885774172204) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 1035951067114553440) (lf 1728595) (lf 1728595)) (node (lf 1108019663920054450) (lf 7453340366678639755276) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 4228112407) (lf 918839882200645639) (lf 4228112407) (lf 4228112407)) (node (lf 12685058221) (lf 8486511179185817124916) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350219) (lf 1103496267847827476) (lf 122610379350219) (lf 122610379350219)) (node (lf 3547567) (lf 6051252714582900473878) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122437) (lf 3375425) (lf 7305703374689027883040) (lf 1122437)) (node (lf 11879637157) (lf 126451354222603) (lf 11879637157) (lf 11879637157)) (node (lf 15369543813) (lf 8412724209487914467392) (lf 15369543813) (lf 15369543813)) (node (lf 1099005867797004484) (lf 1103512763877933126) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 14026940553) (lf 3285391) (lf 936849888971980842) (lf 14026940553)) (node (lf 11879702695) (lf 981870488190664732) (lf 11879702695) (lf 11879702695)) (node (lf 5167947789) (lf 8486484176279750525014) (lf 5167947789) (lf 5167947789)) (node (lf 827437) (lf 6124985642184786214924) (lf 827437) (lf 827437))) (node (node (lf 153933775552520) (lf 94567328989228) (lf 153933775552520) (lf 153933775552520)) (node (lf 11437512784544503480342) (lf 9150620983040286703660) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698569875) (lf 125352782200932) (lf 14698569875) (lf 14698569875)) (node (lf 16712130791) (lf 8191029990041315360788) (lf 16712130791) (lf 16712130791))) (node (node (lf 106113677893777) (lf 1026932874287022156) (lf 106113677893777) (lf 106113677893777)) (node (lf 105565935550638) (lf 1116991671688364084) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101304989) (lf 1103469879971020826) (lf 15101304989) (lf 15101304989)) (node (lf 3244303) (lf 7010510428015306260502) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3162391) (lf 8560036930209727168534) (lf 90117)) (node (lf 123158188531868) (lf 112158642372619) (lf 123158188531868) (lf 123158188531868)) (node (lf 1441187619047604256) (lf 864791191127326774) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1826911) (lf 1103473178908606496) (lf 1826911) (lf 1826911))) (node (node (lf 352267) (lf 3547567) (lf 936849888300892192) (lf 352267)) (node (lf 11879637129) (lf 7517061131) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172895966150788) (lf 1026926275271098432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1103509466953613406) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3424627) (lf 7453376411968333201450) (lf 1204243)) (node (lf 16040452267) (lf 1026906484061798428) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 8486511197877514797142) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574823) (lf 7231790286609372577804) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404368998033204142090) (lf 819754097288069172) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 135802505339063) (lf 94566456623148) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531270608053633044) (lf 1117019159479058534) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577650871) (lf 6493974571253223391252) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1138823) (lf 3391773) (lf 8191210135125922136086) (lf 1138823)) (node (lf 12013887651) (lf 981902375571374166) (lf 12013887651) (lf 12013887651)) (node (lf 141300197630113) (lf 8412679167994082541622) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926708973774) (lf 1103496268921569316) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 112710479093893) (lf 3211601) (lf 7674755349754201849888) (lf 112710479093893)) (node (lf 1044936280432230564) (lf 8412490002516081475612) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8486466157489704943750) (lf 963882477557563468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 6493929528659879837704) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1220629) (lf 3441023) (lf 1044939579503476798) (lf 1220629)) (node (lf 12953460911) (lf 810742498040643628) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 117656200806486) (lf 7449862223) (lf 7449862223)) (node (lf 16040706222) (lf 7010456379322219577356) (lf 16040706222) (lf 16040706222))) (node (node (lf 1279038238836817932) (lf 98965107114036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416639157) (lf 864790092957876276) (lf 12416639157) (lf 12416639157)) (node (lf 16577716439) (lf 1103486371437723656) (lf 16577716439) (lf 16577716439)) (node (lf 2105533) (lf 8191102047635353419796) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 7305631313796454940698) (lf 1409392645)) (node (lf 11611185285) (lf 119853881704459) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 1026920777712959542) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 1103496269324222506) (lf 15101305041) (lf 15101305041))) (node (node (lf 1187979) (lf 3391835) (lf 8781541981979301953572) (lf 1187979)) (node (lf 26941055082509) (lf 7084369465202851627036) (lf 26941055082509) (lf 26941055082509)) (node (lf 1908945) (lf 1117004865827848268) (lf 1908945) (lf 1908945)) (node (lf 66527500755045) (lf 8191075019440519381000) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670533) (lf 954848888546885643) (lf 1071978769453793374) (lf 117108525670533)) (node (lf 1499315) (lf 8265060173910305767468) (lf 1499315) (lf 1499315)) (node (lf 12396716465226540220432) (lf 1117012562409242714) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1666396739890462770) (lf 828755799320117260) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8117414157133615939732) (lf 1008906378532012043) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 104466222563482) (lf 8043744285419708792884) (lf 104466222563482) (lf 104466222563482)) (node (lf 16711950549) (lf 1103496267310956556) (lf 16711950549) (lf 16711950549)) (node (lf 3219847) (lf 8560181044298291658772) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1105927) (lf 3506485) (lf 7305649331493499338784) (lf 1105927)) (node (lf 10847144912193109417990) (lf 125351439925259) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758931139) (lf 7896161332227578953792) (lf 13758931139) (lf 13758931139)) (node (lf 15369789603) (lf 134705745166440) (lf 15369789603) (lf 15369789603))) (node (node (lf 3288473609) (lf 3457383) (lf 8191246172719034187814) (lf 3288473609)) (node (lf 3288719403) (lf 954848890426392604) (lf 3288719403) (lf 3288719403)) (node (lf 981897982156300426) (lf 1026937271729553492) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7449960491) (lf 7674701293364533772296) (lf 7449960491) (lf 7449960491))) (node (node (lf 118209782145171) (lf 864785690750451723) (lf 8191291228506517274698) (lf 118209782145171)) (node (lf 9002857884217955877012) (lf 9150566939844758159404) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151171) (lf 1117015860944175200) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 8781541968785162420236) (lf 2023543) (lf 2023543))) (node (node (lf 6509830175) (lf 1035933476472012864) (lf 6509830175) (lf 6509830175)) (node (lf 35738356211743) (lf 1026919678201331764) (lf 35738356211743) (lf 35738356211743)) (node (lf 999920078253867210) (lf 1103469879702585366) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 7305631311597431685142) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3293463) (lf 7305703369191469744150) (lf 548871)) (node (lf 2617548835) (lf 981901276059746388) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 8043699250522946633782) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825498701911) (lf 1103489671583268896) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1400971) (lf 3342661) (lf 7305766425083811184672) (lf 1400971)) (node (lf 15637733513) (lf 8456585227) (lf 15637733513) (lf 15637733513)) (node (lf 12027664488512300269574) (lf 1035933474525855808) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808365639) (lf 6124985639985762959368) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1812127763) (lf 3408249) (lf 8191291210914331230250) (lf 1812127763)) (node (lf 1450033) (lf 1035913683316555804) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 1008923972731666518) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438324327) (lf 8191020978444014092300) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14698127515) (lf 954862086109429812) (lf 14698127515) (lf 14698127515)) (node (lf 105015642841239) (lf 7896026217641687826484) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 8456634474) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 206716307161192) (lf 7305631310497920057364) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1204363) (lf 3522845) (lf 8191237156723686408214) (lf 1204363)) (node (lf 55528894341157) (lf 1026938371845161046) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595480224) (lf 9150548930943806783542) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 122610177982670) (lf 1103478676869480486) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 7526974222789667537028) (lf 3342673) (lf 7305676355290286866468) (lf 7526974222789667537028)) (node (lf 1044936280432214152) (lf 7084360458003596869660) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13356277897) (lf 981896876469731404) (lf 13356277897) (lf 13356277897)) (node (lf 135805726941383) (lf 7674521149379438624776) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 29139004465171) (lf 98965106622475) (lf 1071964475802632260) (lf 29139004465171)) (node (lf 12953460881) (lf 7822239236948668891180) (lf 12953460881) (lf 12953460881)) (node (lf 16040730831) (lf 1008926170412744794) (lf 16040730831) (lf 16040730831)) (node (lf 7584211025) (lf 8191048000041778364428) (lf 7584211025) (lf 7584211025))) (node (node (lf 86322065875085) (lf 98965107228724) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622839) (lf 8486421107193269551156) (lf 16711622839) (lf 16711622839)) (node (lf 16577650839) (lf 1103496267042521096) (lf 16577650839) (lf 16577650839)) (node (lf 140753864720572) (lf 8191147083631627206676) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 4630814725) (lf 3260715) (lf 8191102050933888303130) (lf 4630814725)) (node (lf 15369281669) (lf 1117012563415990362) (lf 15369281669) (lf 15369281669)) (node (lf 8338874188302428700867) (lf 1035927976967716918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101206689) (lf 1103489672657010736) (lf 15101206689) (lf 15101206689))) (node (node (lf 1433739) (lf 3539291) (lf 7305703377987562766374) (lf 1433739)) (node (lf 97318390292645) (lf 819740901202378780) (lf 97318390292645) (lf 97318390292645)) (node (lf 1044949476048404616) (lf 8412679184486756958292) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1621361843598311524) (lf 7305658325498614562824) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 954848892909928580) (lf 1026906486007955484) (lf 8781541996272953114686) (lf 954848892909928580)) (node (lf 1466515) (lf 9150503889449974857772) (lf 1466515) (lf 1466515)) (node (lf 123709085573325) (lf 1117012562812010586) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007219) (lf 7305703363693911605260) (lf 2007219) (lf 2007219))) (node (node (lf 2214846491) (lf 100064618692662) (lf 2214846491) (lf 2214846491)) (node (lf 1581245) (lf 963869283820683316) (lf 1581245) (lf 1581245)) (node (lf 1794139) (lf 1103472078591655956) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 8560226080294565445652) (lf 3293443) (lf 3293443)))) (node (node (node (lf 581639) (lf 3424567) (lf 828753601639006240) (lf 581639)) (node (lf 15503515811) (lf 125351842578443) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311491) (lf 8412679173491640680512) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1103490773510832196) (lf 1876069) (lf 1876069))) (node (node (lf 5436219409) (lf 3309929) (lf 8191291208715307974694) (lf 5436219409)) (node (lf 3154468903) (lf 8412679153700431380508) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 1035944470984310868) (lf 44535388921925) (lf 44535388921925)) (node (lf 876645) (lf 8191246156226359771144) (lf 876645) (lf 876645))) (node (node (lf 117659959222406) (lf 963864884028997643) (lf 117659959222406) (lf 117659959222406)) (node (lf 34638307680279) (lf 8486529189186280128556) (lf 34638307680279) (lf 34638307680279)) (node (lf 14698586323) (lf 1035953266137808996) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 5903633724897170210836) (lf 8121147447) (lf 8121147447))) (node (node (lf 53328528777233) (lf 105562176880704) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672815) (lf 1035926877456089140) (lf 69823216672815) (lf 69823216672815)) (node (lf 999919527894007962) (lf 134702523662358) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 8781370837496880168982) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3522841) (lf 882806692101259286) (lf 286739)) (node (lf 6644097059) (lf 1035944471588290644) (lf 6644097059) (lf 6644097059)) (node (lf 141300197744817) (lf 7896161326730020814902) (lf 141300197744817) (lf 141300197744817)) (node (lf 69825364451407) (lf 1103509462792863776) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 7674728328156437577760) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 9060728944) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768159698950) (lf 1116998268758130752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 7305577260705321746440) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013707411) (lf 3506553) (lf 999900284157935664) (lf 12013707411)) (node (lf 62126769446929) (lf 85770363551772) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436465223) (lf 9150611998930776129622) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291535) (lf 6051207673089068548108) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 18143888236565) (lf 981883683873701940) (lf 18143888236565) (lf 18143888236565)) (node (lf 135801968320663) (lf 819754095744565300) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 1103463281693196296) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130745) (lf 8560009907512451268628) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1597587) (lf 3195173) (lf 8781541974282720559126) (lf 1597587)) (node (lf 10773348927598900822020) (lf 117655261069323) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4765294659) (lf 981884781439172662) (lf 4765294659) (lf 4765294659)) (node (lf 193520556818464) (lf 1103490771497566246) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 253969) (lf 3490133) (lf 855785095276511268) (lf 253969)) (node (lf 11745468587) (lf 8043591149838238384156) (lf 11745468587) (lf 11745468587)) (node (lf 1908935) (lf 1026932872340865100) (lf 1908935) (lf 1908935)) (node (lf 9076870068535266394310) (lf 828747002958528520) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5704425477) (lf 136348502523915) (lf 1044943977549987910) (lf 5704425477)) (node (lf 3557187619) (lf 819749697698054188) (lf 3557187619) (lf 3557187619)) (node (lf 14966972615) (lf 1026940568922259546) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 7305631306099873546252) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88521223348365) (lf 918834388602028086) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 7896161325630509187124) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 1103463281961631756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1720444884563509310) (lf 999900282278887444) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 1044936278955327514) (lf 11074084997)) (node (lf 125906229436549) (lf 123152416636939) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 100063075188790) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1103509463866605616) (lf 1859683) (lf 1859683))) (node (node (lf 1695919) (lf 3318163) (lf 891813892429758502) (lf 1695919)) (node (lf 97318390243469) (lf 8412580074508629049372) (lf 97318390243469) (lf 97318390243469)) (node (lf 99739700883462732043010058) (lf 981901274113589332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257893) (lf 828755799051681800) (lf 15638257893) (lf 15638257893))) (node (node (lf 954862087519248516) (lf 85769423388683) (lf 7674755369545411149892) (lf 954862087519248516)) (node (lf 1387137825643986964) (lf 954857686519414828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085556881) (lf 9150612004428334268512) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859795) (lf 936849886958714892) (lf 1859795) (lf 1859795))) (node (node (lf 2080595991) (lf 100063074762763) (lf 2080595991) (lf 2080595991)) (node (lf 12953559221) (lf 981883682330198068) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224209946) (lf 1103486372243030036) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3449251) (lf 7305604289999667413014) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 3277119) (lf 8191102054232423186464) (lf 1630343)) (node (lf 127005875298467) (lf 126450951569419) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758931077) (lf 8412697187890150195264) (lf 13758931077) (lf 13758931077)) (node (lf 57731139018789) (lf 1103496271203270726) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940557) (lf 3506539) (lf 7305703380186586021930) (lf 14026940557)) (node (lf 7449468967) (lf 8412697168098940895260) (lf 7449468967) (lf 7449468967)) (node (lf 5436448837) (lf 116556689178708) (lf 5436448837) (lf 5436448837)) (node (lf 925773) (lf 5682263784414951669772) (lf 925773) (lf 925773))) (node (node (lf 2214764553) (lf 1035922481355735084) (lf 2214764553) (lf 2214764553)) (node (lf 11437512784544503578662) (lf 1026915281496997932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134467) (lf 1117018059967381604) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 828744804740546580) (lf 7986798679) (lf 7986798679))) (node (node (lf 6510092321) (lf 105561572507659) (lf 6510092321) (lf 6510092321)) (node (lf 12953575607) (lf 98963563561012) (lf 12953575607) (lf 12953575607)) (node (lf 14832853149) (lf 1103496267982045206) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 7674584207470803320854) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 1044936278686892054) (lf 1138821)) (node (lf 15235063971) (lf 116555749425163) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 954863184077553718) (lf 106115557105825) (lf 106115557105825)) (node (lf 105785658228184424395685918) (lf 134702523777060) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 112709673787525) (lf 3195211) (lf 7674737335355692335136) (lf 112709673787525)) (node (lf 15637881009) (lf 7084324429206577840156) (lf 15637881009) (lf 15637881009)) (node (lf 15503843527) (lf 8412670172889455689804) (lf 15503843527) (lf 15503843527)) (node (lf 135805726957799) (lf 8781316786604770230280) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14161207443) (lf 3416479) (lf 7674737344151785357360) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 7822230229749414133804) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989323) (lf 1035945570495938646) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 7674521151578461880332) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10477894764999764770828) (lf 1026919680147488820) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076626847213796245654) (lf 8043645206227906461748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 1103472077786349576) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712016057) (lf 8191093040436098662420) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 872488965) (lf 3211559) (lf 8560226081394077073430) (lf 872488965)) (node (lf 99517413499043) (lf 1008926169741606923) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 1008906379203444790) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 1103509463195516966) (lf 15101321425) (lf 15101321425))) (node (node (lf 385031) (lf 3424599) (lf 7305766427282834440228) (lf 385031)) (node (lf 1417261) (lf 810733701947621404) (lf 1417261) (lf 1417261)) (node (lf 15638077637) (lf 1035940071595622476) (lf 15638077637) (lf 15638077637)) (node (lf 9076870068535266164902) (lf 7010483398720960593928) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 810733698323546123) (lf 999913478834339920) (lf 99516339626131)) (node (lf 12282405043) (lf 8412580083304722071596) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 1035947768177016922) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454063665) (lf 8560027917512914272268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506840682637) (lf 963870381587218443) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819259547) (lf 954862084163272756) (lf 12819259547) (lf 12819259547)) (node (lf 1843415) (lf 1103478675124649996) (lf 1843415) (lf 1843415)) (node (lf 141303889002688) (lf 7305793440084505690132) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 13221601413) (lf 3375413) (lf 8191291202118238208026) (lf 13221601413)) (node (lf 56628540203047) (lf 123154363039840) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953868503918561476612) (lf 1116992771602710582) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6913024035) (lf 134703463465030) (lf 6913024035) (lf 6913024035))) (node (node (lf 2214731789) (lf 3490145) (lf 1044936279760633894) (lf 2214731789)) (node (lf 846773498580123788) (lf 8043735265026314502172) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410416455883) (lf 8486529211176512684116) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 936849886690279432) (lf 16712016101) (lf 16712016101))) (node (node (lf 3691241495) (lf 810742499986800684) (lf 8191291226307494019142) (lf 3691241495)) (node (lf 101716973625493) (lf 8412697176895033917484) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1035951068054077536) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 7305793435686459179020) (lf 2040053) (lf 2040053))) (node (node (lf 6375596055) (lf 954868683179196480) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 1008905279691817012) (lf 12685058205) (lf 12685058205)) (node (lf 122610379350171) (lf 1103503964429336596) (lf 122610379350171) (lf 122610379350171)) (node (lf 3383707) (lf 6125039690877872898070) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1187977) (lf 3408193) (lf 7674638256163890004000) (lf 1187977)) (node (lf 12416508069) (lf 1117019160485757030) (lf 12416508069) (lf 12416508069)) (node (lf 125908377247941) (lf 8486511185782886891584) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867797004452) (lf 1103496271471706186) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 11879587985) (lf 3342703) (lf 999900283755282474) (lf 11879587985)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 114912724082885) (lf 981902373625217110) (lf 114912724082885) (lf 114912724082885)) (node (lf 630829) (lf 6272559594774731063308) (lf 630829) (lf 630829))) (node (node (lf 153933775536136) (lf 94567060602924) (lf 153933775536136) (lf 153933775536136)) (node (lf 101717107957927) (lf 94565517049900) (lf 101717107957927) (lf 101717107957927)) (node (lf 8043744303020015894674) (lf 1117018060370149476) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 8559964871516177481748) (lf 16712130775) (lf 16712130775))) (node (node (lf 123705863938193) (lf 112157300195339) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581121) (lf 98964503134260) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1103478676064174106) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 7231871356900223533078) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 828755799991205910) (lf 155653)) (node (lf 1008911880453062800) (lf 963886877550231636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 175926222913568) (lf 864791191529979958) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690034775) (lf 1103478676466827296) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 614411) (lf 3178821) (lf 999900283084193824) (lf 614411)) (node (lf 15637815463) (lf 9329049706) (lf 15637815463) (lf 15637815463)) (node (lf 1630279) (lf 1026926275673751616) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 1103512766159634536) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1543675923) (lf 3506547) (lf 7674737340853250474026) (lf 1543675923)) (node (lf 12819226791) (lf 1026906484464451612) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 1008923971389489238) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856897071) (lf 7305577262904345001996) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10404368998033136959498) (lf 864790088797028363) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107859607) (lf 7084369478396991160372) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922681532436) (lf 126452293828710) (lf 186922681532436) (lf 186922681532436)) (node (lf 1117028512710705334) (lf 828750302298767380) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1204359) (lf 3440925) (lf 8560145016600784257046) (lf 1204359)) (node (lf 15235113123) (lf 981902372551442443) (lf 15235113123) (lf 15235113123)) (node (lf 7121298999747529801888) (lf 8486466144289054965814) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123160269373654) (lf 1103509463061299236) (lf 123160269373654) (lf 123160269373654))) (node (node (lf 112711552835717) (lf 3244369) (lf 8191291205416773091360) (lf 112711552835717)) (node (lf 1044931881714614408) (lf 774704904928591900) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14027382981) (lf 963882477960216652) (lf 14027382981) (lf 14027382981)) (node (lf 131407143526599) (lf 828744803935240200) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1946329107) (lf 3506559) (lf 936856486981271620) (lf 1946329107)) (node (lf 12953460909) (lf 810742498443296812) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 1117010363788755030) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 7305604284502109274124) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1279039888305586188) (lf 98963563118603) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 136901614297269) (lf 7822338320538517733428) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038103) (lf 1103489669972656136) (lf 14967038103) (lf 14967038103)) (node (lf 2007261) (lf 7305676346494193844244) (lf 2007261) (lf 2007261)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 7674566195271317061658) (lf 2483134469)) (node (lf 15369347237) (lf 119855828041818) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 1026920778115612726) (lf 15235342531) (lf 15235342531)) (node (lf 15101304993) (lf 1103509463463952426) (lf 15101304993) (lf 15101304993))) (node (node (lf 1187975) (lf 3440987) (lf 828755801064947750) (lf 1187975)) (node (lf 3288703013) (lf 7822239228152575868956) (lf 3288703013) (lf 3288703013)) (node (lf 1712265) (lf 1117004865827897420) (lf 1712265) (lf 1712265)) (node (lf 66528037642343) (lf 8560009900915381501960) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117110136348821) (lf 963856091224653852) (lf 1071984267011932264) (lf 117110136348821)) (node (lf 12282388643) (lf 8412634126500250615852) (lf 12282388643) (lf 12282388643)) (node (lf 12396716473473078771728) (lf 119855224012890) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023669) (lf 7305676342096147333132) (lf 2023669) (lf 2023669))) (node (node (lf 8117414157133615939724) (lf 1026920779659116598) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 104466222497946) (lf 8265105214304626065460) (lf 104466222497946) (lf 104466222497946)) (node (lf 2040021) (lf 1103509461450686476) (lf 2040021) (lf 2040021)) (node (lf 3227907) (lf 8781541973183208931348) (lf 3227907) (lf 3227907)))) (node (node (node (lf 73735) (lf 3522869) (lf 7674584212968361459744) (lf 73735)) (node (lf 88859811120685952352403462) (lf 125353654567012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295802051) (lf 8412670166292385923136) (lf 14295802051) (lf 14295802051)) (node (lf 15504007363) (lf 134706147819630) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957257) (lf 3178857) (lf 8781541983078813581350) (lf 5435957257)) (node (lf 3288719399) (lf 9150539909450900865052) (lf 3288719399) (lf 3288719399)) (node (lf 981896882577490058) (lf 1035944469642133588) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076604459) (lf 8191210127429340741640) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 100065692762246) (lf 954857688062918700) (lf 8781587038866296668234) (lf 100065692762246)) (node (lf 9002857885867424645268) (lf 8412724198492798189612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151123) (lf 123153758945376) (lf 5839151123) (lf 5839151123)) (node (lf 8523817079) (lf 7674755338759085572108) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214830097) (lf 105562176831552) (lf 2214830097) (lf 2214830097)) (node (lf 69823350956087) (lf 1026919678603984948) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867162) (lf 1103472078725873686) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 7674566193072293806102) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 7674638250666331865110) (lf 155659)) (node (lf 2885984291) (lf 981901273039798283) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 918834386655871030) (lf 106115691389089) (lf 106115691389089)) (node (lf 69825498701903) (lf 1103490771094913056) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1663115) (lf 3162439) (lf 7674701306558673305632) (lf 1663115)) (node (lf 12416589989) (lf 136347495825415) (lf 12416589989) (lf 12416589989)) (node (lf 12027736546106338197510) (lf 1035933474928508992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029808365607) (lf 6493920521460625080328) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 5570224147) (lf 3424633) (lf 882806693846089776) (lf 5570224147)) (node (lf 35737416622125) (lf 1035913683719208988) (lf 35737416622125) (lf 35737416622125)) (node (lf 990906280989720716) (lf 8486529212276024311894) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 61030076833839) (lf 8559955859918876213260) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14698111123) (lf 954862082686615563) (lf 14698111123) (lf 14698111123)) (node (lf 105015642742935) (lf 8043600170231632674868) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 136347898544234) (lf 1761367) (lf 1761367)) (node (lf 25233924214) (lf 7453205263087864905748) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1335435) (lf 3178785) (lf 7453376400973216923670) (lf 1335435)) (node (lf 55528894275589) (lf 1035945571099918422) (lf 55528894275589) (lf 55528894275589)) (node (lf 9445602264933327044768) (lf 963870384271835190) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1843297) (lf 134702523793446) (lf 1843297) (lf 1843297))) (node (node (lf 7527046280383705464964) (lf 3375445) (lf 8560054952304818077732) (lf 7527046280383705464964)) (node (lf 10994466657705893576714) (lf 7527082315773431414812) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712327) (lf 1008918473831350348) (lf 1712327) (lf 1712327)) (node (lf 135805726941351) (lf 8191029983444245594120) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3557007381) (lf 100064618266635) (lf 909835988728627270) (lf 3557007381)) (node (lf 864788446912544912) (lf 8043600165833586163756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13893198023) (lf 1008926170815397978) (lf 13893198023) (lf 13893198023)) (node (lf 7584210993) (lf 8781343810401557757964) (lf 7584210993) (lf 7584210993))) (node (node (lf 103914386186389) (lf 98964502642699) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526453) (lf 918833287144243252) (lf 12953526453) (lf 12953526453)) (node (lf 122609976631495) (lf 1103503963624030216) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826438225983) (lf 855785094202769428) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 78582687194285503361908741) (lf 3309867) (lf 7305703371390492999706) (lf 78582687194285503361908741)) (node (lf 99517413499013) (lf 119855828156506) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1035927977370370102) (lf 1613893) (lf 1613893)) (node (lf 17248821409) (lf 1103490772168654896) (lf 17248821409) (lf 17248821409))) (node (node (lf 1695883) (lf 3162463) (lf 7674638259462424887334) (lf 1695883)) (node (lf 97318390292621) (lf 819740901605031964) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 963886876006727764) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098150) (lf 7674593206973476683784) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 954862087519248530) (lf 1035913685262712860) (lf 7453376426261984362564) (lf 954862087519248530)) (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 15101206735) (lf 8486529217773582450784) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 8560081960708442816524) (lf 2023651) (lf 2023651))) (node (node (lf 2214846487) (lf 100062672109579) (lf 2214846487) (lf 2214846487)) (node (lf 1548469) (lf 963869284760207412) (lf 1548469) (lf 1548469)) (node (lf 52232909840411) (lf 1103473178103300116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 8781587009179482718228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122439) (lf 3473719) (lf 7231871362397781671968) (lf 1122439)) (node (lf 12282355879) (lf 125353654616164) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182403) (lf 963875880487796800) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047258211) (lf 1103496271069052996) (lf 7047258211) (lf 7047258211))) (node (node (lf 9731940489) (lf 3342697) (lf 8560226090190170095654) (lf 9731940489)) (node (lf 4228243499) (lf 8486466129995403804700) (lf 4228243499) (lf 4228243499)) (node (lf 5436448843) (lf 116555749605460) (lf 5436448843) (lf 5436448843)) (node (lf 876621) (lf 8191291192222633558024) (lf 876621) (lf 876621))) (node (node (lf 2214780949) (lf 981879285827190828) (lf 2214780949) (lf 2214780949)) (node (lf 34638307581975) (lf 1026915280154820652) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 9150621013826612281444) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 6051207677487115059220) (lf 8523800679) (lf 8523800679))) (node (node (lf 53330676293661) (lf 105560632983563) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216672799) (lf 1035926877858742324) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305051) (lf 1103489670912180246) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 6125057705276382412822) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 891813891356016662) (lf 548899)) (node (lf 11208532131) (lf 116555346771979) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744801) (lf 8043735279319965663286) (lf 141300197744801) (lf 141300197744801)) (node (lf 69825364418639) (lf 1103512761327796256) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 8191237162221244547104) (lf 81000833945388945089052676)) (node (lf 15637880997) (lf 8456634379) (lf 15637880997) (lf 15637880997)) (node (lf 14430036163) (lf 105561572900928) (lf 14430036163) (lf 14430036163)) (node (lf 108203214755541699262988326) (lf 7674512142180183867400) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161191059) (lf 3539321) (lf 1044936280431722544) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1116978477548830748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 1026938371241181270) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 828744804203675660) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 18143888236557) (lf 981883680853491723) (lf 18143888236557) (lf 18143888236557)) (node (lf 7010591510958326464662) (lf 819754096684089396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 1103464381204840456) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018089) (lf 8781370836397368541204) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1597603) (lf 3227941) (lf 7674755344256643710998) (lf 1597603)) (node (lf 11611185315) (lf 1117010364392734806) (lf 11611185315) (lf 11611185315)) (node (lf 5033730115) (lf 981884781841825846) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 1103492970520854566) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 385041) (lf 3539285) (lf 891813892295540772) (lf 385041)) (node (lf 11611234467) (lf 8264952078723155656732) (lf 11611234467) (lf 11611234467)) (node (lf 1630345) (lf 1026932872743518284) (lf 1630345) (lf 1630345)) (node (lf 9076870068535266394278) (lf 6125039683181291503624) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5704687637) (lf 774704906874748956) (lf 1071965575314260038) (lf 5704687637)) (node (lf 3557187603) (lf 819749698637578284) (lf 3557187603) (lf 3557187603)) (node (lf 16040714439) (lf 1026940569324912730) (lf 16040714439) (lf 16040714439)) (node (lf 7584161873) (lf 7453205258689818394636) (lf 7584161873) (lf 7584161873))) (node (node (lf 103914654638229) (lf 954863185621057590) (lf 103914654638229) (lf 103914654638229)) (node (lf 1116998273120780468) (lf 8043735278220454035508) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101255893) (lf 1103464381473275916) (lf 15101255893) (lf 15101255893)) (node (lf 17249018081) (lf 1044936278552674324) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 7453376403172240179226) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 123154362925152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412128261) (lf 1116992771199942710) (lf 46734412128261) (lf 46734412128261)) (node (lf 6913040483) (lf 1103512762401538096) (lf 6913040483) (lf 6913040483))) (node (node (lf 927837190414745734) (lf 3375457) (lf 909828290939273254) (lf 927837190414745734)) (node (lf 103915460010125) (lf 864776897476165660) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 981901274516242516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257893) (lf 855785093397463048) (lf 15638257893) (lf 15638257893))) (node (node (lf 1237015) (lf 1116978478555529244) (lf 7674755370644922777670) (lf 1237015)) (node (lf 169328347742228) (lf 8043744281021662281772) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101206673) (lf 1026943868799320160) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 1044936278015803404) (lf 1859763) (lf 1859763))) (node (node (lf 4228112411) (lf 1116992772206690358) (lf 4228112411) (lf 4228112411)) (node (lf 12953559213) (lf 981883683269722164) (lf 12953559213) (lf 12953559213)) (node (lf 1558295504352788506) (lf 1103489670777962516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457285) (lf 7674539171474529533974) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1122313) (lf 3309887) (lf 8560036935707285307424) (lf 1122313)) (node (lf 127005875364007) (lf 126451354222599) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674949) (lf 981890278997311552) (lf 15369674949) (lf 15369674949)) (node (lf 13134550210374361710628) (lf 1103503967784779846) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10805715081) (lf 3162479) (lf 8560081977201117233194) (lf 10805715081)) (node (lf 7449600047) (lf 8486484144393913319452) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 8265123247394833252438) (lf 44535388872717) (lf 44535388872717)) (node (lf 925741) (lf 5903624713299868942348) (lf 925741) (lf 925741))) (node (node (lf 153933775552532) (lf 94567060553772) (lf 153933775552532) (lf 153933775552532)) (node (lf 11437512784544503578646) (lf 1035922479409578028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430134419) (lf 125352782151780) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 7305586274501646270484) (lf 7986798647) (lf 7986798647))) (node (node (lf 53330676293649) (lf 963882479503720524) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575599) (lf 1116991671688314932) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 1103509462121775126) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 8560027923010472411158) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1071957876451164182) (lf 1204357)) (node (lf 11476983971) (lf 1117009264881107028) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 954863185017077814) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025195735) (lf 1103486373316771876) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 95118293082253) (lf 3260747) (lf 8191246169420499304480) (lf 95118293082253)) (node (lf 15637815433) (lf 7527046286976412385308) (lf 15637815433) (lf 15637815433)) (node (lf 15503909063) (lf 954875278302806092) (lf 15503909063) (lf 15503909063)) (node (lf 131407277777095) (lf 5903633718300100444168) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013756563) (lf 3359103) (lf 8781541988576371720240) (lf 12013756563)) (node (lf 11216124835161333661712) (lf 7896017206044386557996) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449731147) (lf 117655261233238) (lf 7449731147) (lf 7449731147)) (node (lf 16040902862) (lf 8559964867118130970636) (lf 16040902862) (lf 16040902862))) (node (node (lf 10477894764999764770828) (lf 1026919677798285323) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651826838) (lf 8412580087702768582708) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134471) (lf 1103473177297993736) (lf 14430134471) (lf 14430134471)) (node (lf 9445854497302812360888) (lf 828753600833699860) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409359877) (lf 3227943) (lf 8781587010278994346006) (lf 1409359877)) (node (lf 125905692565667) (lf 1026940570868416602) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 1008906379606097974) (lf 14161584323) (lf 14161584323)) (node (lf 17248821471) (lf 1103512761730449446) (lf 17248821471) (lf 17248821471))) (node (node (lf 647199) (lf 3490135) (lf 7453376408669798318116) (lf 647199)) (node (lf 26941055131685) (lf 810733702350274588) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027366537) (lf 1035940071998275660) (lf 14027366537) (lf 14027366537)) (node (lf 9076870067985174806694) (lf 7231844327605877866504) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670547) (lf 819740903148535836) (lf 1044949475108126800) (lf 117108525670547)) (node (lf 1482931) (lf 864785693569187884) (lf 1482931) (lf 1482931)) (node (lf 62128917192781) (lf 1035947768579670106) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931))) (node (node (lf 103914386137229) (lf 981884783385329718) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819194011) (lf 954862084565925940) (lf 12819194011) (lf 12819194011)) (node (lf 16711950551) (lf 134702523580428) (lf 16711950551) (lf 16711950551)) (node (lf 3162371) (lf 7674728321559367811092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 6125057710773940551712) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 123153758814219) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953940561512599404548) (lf 8412634137495366893632) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181459523) (lf 134703731900490) (lf 7181459523) (lf 7181459523))) (node (node (lf 3288473613) (lf 3514795) (lf 1071957877524906022) (lf 3288473613)) (node (lf 846771849111306380) (lf 8412670146501176623132) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410282221763) (lf 1026937270387376212) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016101) (lf 999900281473581064) (lf 16712016101) (lf 16712016101))) (node (node (lf 5838725143) (lf 810742494416699403) (lf 8781587036667273412678) (lf 5838725143)) (node (lf 9002857885867424759972) (lf 8486484153190006341676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603027) (lf 123152819372128) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 7453376395475658784780) (lf 2007269) (lf 2007269))) (node (node (lf 6375858207) (lf 963875882433953856) (lf 6375858207) (lf 6375858207)) (node (lf 12684992669) (lf 1008905280094470196) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 1103509461987557396) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1138699) (lf 3440961) (lf 855785095008075808) (lf 1138699)) (node (lf 11208532105) (lf 126452897923174) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289221) (lf 1008911876761583680) (lf 117111747289221) (lf 117111747289221)) (node (lf 9003056068993060733092) (lf 1103509465611436106) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14027071633) (lf 3482023) (lf 1044936280029069354) (lf 14027071633)) (node (lf 16040468655) (lf 1008892085552283676) (lf 16040468655) (lf 16040468655)) (node (lf 114912724082829) (lf 981902374027870294) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 94565516541963) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 1116987273641803820) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 126451354255462) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 8781325800401094754324) (lf 16712130743) (lf 16712130743))) (node (node (lf 123708011454621) (lf 112157702848523) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 8265006136212335362102) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 134702523695130) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3227927) (lf 7305676347593705472022) (lf 286725)) (node (lf 123158188531856) (lf 963886874261880843) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691421873) (lf 864791192469504054) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825498701915) (lf 134702523744288) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1155211) (lf 3195205) (lf 1044936279357980704) (lf 1155211)) (node (lf 12416508041) (lf 136348502524010) (lf 12416508041) (lf 12416508041)) (node (lf 56630687883331) (lf 9150611986836148224064) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616103) (lf 5460866824533992112136) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812111379) (lf 3252619) (lf 8560181056392919564330) (lf 1812111379)) (node (lf 16040452263) (lf 9150611967044938924060) (lf 16040452263) (lf 16040452263)) (node (lf 936861435992506508) (lf 1008923971792142422) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574799) (lf 7453151215494289850380) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10537361555) (lf 918833285130780679) (lf 10537361555) (lf 10537361555)) (node (lf 135802102669479) (lf 7527091336166825705524) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1117019159881777254) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 7010483405318030360596) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335431) (lf 3473693) (lf 8781505945485701529622) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1008923973335646294) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595545776) (lf 963870382929657910) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123160269373646) (lf 1103512761596231716) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 112711552966797) (lf 3260753) (lf 8781650066171335786528) (lf 112711552966797)) (node (lf 1044936279761125512) (lf 774704905331245084) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630405) (lf 963882478899740748) (lf 1630405) (lf 1630405)) (node (lf 131407143526567) (lf 7010438362724686807048) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3556941843) (lf 3539327) (lf 999906881764573252) (lf 3556941843)) (node (lf 11879686289) (lf 7084369473998944649260) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 8412724223781565628506) (lf 14027448519) (lf 14027448519)) (node (lf 131407076245678) (lf 7453178237092054122508) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 88521223397525) (lf 98965375549492) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 7896125296833490157620) (lf 12953526455) (lf 12953526455)) (node (lf 16577650887) (lf 1103490769484300296) (lf 16577650887) (lf 16577650887)) (node (lf 2007229) (lf 7305703368091958116372) (lf 2007229) (lf 2007229)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 828753601236353050) (lf 4630618117)) (node (lf 12148056197) (lf 119854284357643) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 9150611981338590085174) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 134702523875376) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433745) (lf 3473755) (lf 7305676356389798494246) (lf 1433745)) (node (lf 3288702989) (lf 8264961085922410414108) (lf 3288702989) (lf 3288702989)) (node (lf 15638077577) (lf 112158642667596) (lf 15638077577) (lf 15638077577)) (node (lf 66528037642341) (lf 828752500516749320) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 117110136283269) (lf 963856087935844363) (lf 7453376422963449479230) (lf 117110136283269)) (node (lf 12282388627) (lf 918828889097732140) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755344) (lf 1117012562409291866) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007267) (lf 7453250294686092181516) (lf 2007267) (lf 2007267))) (node (node (lf 8117414155484147122316) (lf 1035927978913873974) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103366039781530) (lf 8412679166894570913844) (lf 103366039781530) (lf 103366039781530)) (node (lf 2040033) (lf 1103464382010146836) (lf 2040033) (lf 2040033)) (node (lf 3252619) (lf 7674755343157132083220) (lf 3252619) (lf 3252619)))) (node (node (node (lf 188423) (lf 3359031) (lf 8560027928508030550048) (lf 188423)) (node (lf 11745419427) (lf 125351842578439) (lf 11745419427) (lf 11745419427)) (node (lf 15369543875) (lf 954868681233039424) (lf 15369543875) (lf 15369543875)) (node (lf 15504007331) (lf 1103496270666399806) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288604689) (lf 3211625) (lf 7674755353052736733222) (lf 3288604689)) (node (lf 4228259887) (lf 954848891365916700) (lf 4228259887) (lf 4228259887)) (node (lf 981897982089117834) (lf 1035944470044786772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164155175485482) (lf 8781505937789120135176) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117657878806662) (lf 954857684640038923) (lf 8781650092559614853200) (lf 117657878806662)) (node (lf 1499191) (lf 1008900881645305900) (lf 1499191) (lf 1499191)) (node (lf 6107586627) (lf 1117015861346893920) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 8191264172823892541452) (lf 8121147495) (lf 8121147495))) (node (node (lf 4362346525) (lf 105560230330379) (lf 4362346525) (lf 4362346525)) (node (lf 69823350956079) (lf 9150611980239078457396) (lf 69823350956079) (lf 69823350956079)) (node (lf 999920078253801626) (lf 1103473178237517846) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 8191075027137100775446) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3408153) (lf 8191147084731138834454) (lf 286731)) (node (lf 2886000675) (lf 1008922873824018516) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744825) (lf 918834387058524214) (lf 141300197744825) (lf 141300197744825)) (node (lf 69825498701855) (lf 1103492970118201376) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155085) (lf 3211591) (lf 8191210140623480274976) (lf 1155085)) (node (lf 11879620745) (lf 136348502524016) (lf 11879620745) (lf 11879620745)) (node (lf 12027736550504384708614) (lf 105560633327680) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 56631493189671) (lf 828743704423596040) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10134659219) (lf 3449251) (lf 891813893100847152) (lf 10134659219)) (node (lf 35737416605713) (lf 9150620974244193681436) (lf 35737416605713) (lf 35737416605713)) (node (lf 1695823) (lf 1026938369899003990) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 8781316788803793485836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 981870491076804746) (lf 963869285364187188) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 135802505322663) (lf 8412535051706494795828) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470535) (lf 136347898544240) (lf 52232641470535) (lf 52232641470535)) (node (lf 25233924200) (lf 7674566191972782178324) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1597579) (lf 3277089) (lf 7674737329858134196246) (lf 1597579)) (node (lf 10773132750418740527108) (lf 117654858416139) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9445602263833815416992) (lf 8265123229802647207990) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332689952801) (lf 1103486373450989606) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7527046286980976582794) (lf 3391829) (lf 828759099465662500) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 7822230220953321111580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638077639) (lf 1008918474234003532) (lf 15638077639) (lf 15638077639)) (node (lf 131407143297191) (lf 8559964864919107715080) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5704491029) (lf 116557292929035) (lf 936857586492899398) (lf 5704491029)) (node (lf 1466419) (lf 8412535047308448284716) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 6125039685380314759180) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572230805) (lf 98965375664180) (lf 121506572230805) (lf 121506572230805)) (node (lf 136902151184565) (lf 918833287546896436) (lf 136902151184565) (lf 136902151184565)) (node (lf 118211661586583) (lf 1103509461182251016) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 891813891221798932) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 936849887898239002) (lf 9463472261)) (node (lf 125906229502117) (lf 119855223881739) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412128323) (lf 9150620988537844842550) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345375905) (lf 1103496269726875696) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1433735) (lf 3244383) (lf 855785095410728998) (lf 1433735)) (node (lf 95119232770189) (lf 7822284264148849655836) (lf 95119232770189) (lf 95119232770189)) (node (lf 58829979623499) (lf 963886876946251860) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361844068098148) (lf 8191102041038283653128) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 954862087049461892) (lf 85769020735499) (lf 7674737355146901635140) (lf 954862087049461892)) (node (lf 169328347856932) (lf 8412670155297269645356) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101206733) (lf 1026943867457142880) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 891813890684928012) (lf 2023635) (lf 2023635))) (node (node (lf 4228128799) (lf 100064887128118) (lf 4228128799) (lf 4228128799)) (node (lf 1548461) (lf 8265123228703135580212) (lf 1548461) (lf 1548461)) (node (lf 1558297154224275530) (lf 1103478675661520916) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326211) (lf 8560289130689348747284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1237127) (lf 3522871) (lf 7305658338692754096160) (lf 1237127)) (node (lf 15503581351) (lf 1117018060974129252) (lf 15503581351) (lf 15503581351)) (node (lf 14295867589) (lf 963875880890449984) (lf 14295867589) (lf 14295867589)) (node (lf 7047258181) (lf 1103509465208782916) (lf 7047258181) (lf 7047258181))) (node (node (lf 10805715085) (lf 3441003) (lf 8560289140584953397286) (lf 10805715085)) (node (lf 7449468971) (lf 963856089278496796) (lf 7449468971) (lf 7449468971)) (node (lf 44535388921869) (lf 116556689129556) (lf 44535388921869) (lf 44535388921869)) (node (lf 876589) (lf 8781650052977196253192) (lf 876589) (lf 876589))) (node (node (lf 1543675913) (lf 981879286095626284) (lf 1543675913) (lf 1543675913)) (node (lf 65424633159703) (lf 1026915280557473836) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 1035953267077333092) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 6124994653782087483412) (lf 8523800663) (lf 8523800663))) (node (node (lf 4362346513) (lf 1116998269764829248) (lf 4362346513) (lf 4362346513)) (node (lf 11732417495893667069982) (lf 9150620987438333214772) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853205) (lf 1103490770423824406) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 828752501456273430) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 936849887629803542) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 116555749425159) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171377) (lf 8412670160794827784246) (lf 106115557171377) (lf 106115557171377)) (node (lf 105784551419033653416149022) (lf 1103473179177041956) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 8560172043696106668064) (lf 81000834017446539126980612)) (node (lf 15637717129) (lf 136348502573176) (lf 15637717129) (lf 15637717129)) (node (lf 15503777987) (lf 7896161338824648720460) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777123) (lf 8191020976244990836744) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10403111059) (lf 3187075) (lf 1071957878195994672) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 7084360466799689891884) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449747535) (lf 1035945569153761366) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567834670) (lf 7305586270103599759372) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 15944730714125) (lf 1008905281637974068) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925158) (lf 7527136372163099492404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856248672326) (lf 1103466580228128776) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956185273) (lf 7305649324896429572116) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 3326245) (lf 8191264178321450680342) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 117656804900950) (lf 12148056227) (lf 12148056227)) (node (lf 5033746499) (lf 8412724203990356328502) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457250336) (lf 1103496269055787046) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647185) (lf 3359063) (lf 936849888569327652) (lf 647185)) (node (lf 11745452195) (lf 8412526031313100505116) (lf 11745452195) (lf 11745452195)) (node (lf 15637995657) (lf 9150611993433217990732) (lf 15637995657) (lf 15637995657)) (node (lf 8781695141208057757862) (lf 6493974564656153624584) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 46732801187861) (lf 774704900767711243) (lf 936859785516154954) (lf 46732801187861)) (node (lf 3691405347) (lf 7896071249239915102252) (lf 3691405347) (lf 3691405347)) (node (lf 16040845519) (lf 9150612001129799385178) (lf 16040845519) (lf 16040845519)) (node (lf 7584161841) (lf 7674566187574735667212) (lf 7584161841) (lf 7584161841))) (node (node (lf 121506840682645) (lf 954863182198259723) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819341483) (lf 8412670159695316156468) (lf 12819341483) (lf 12819341483)) (node (lf 1761493) (lf 1103469879031496716) (lf 1761493) (lf 1761493)) (node (lf 17249018049) (lf 1071957876316946452) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 7674737332057157451802) (lf 10000375941)) (node (lf 1368103) (lf 123152819290123) (lf 1368103) (lf 1368103)) (node (lf 55531042021381) (lf 1116992771199991862) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 134702926594110) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 3408225) (lf 936849888703545382) (lf 1187857)) (node (lf 846773498580123812) (lf 864776897878818844) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99740291233317385788735498) (lf 1008922871877861460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712016103) (lf 882806691161735176) (lf 16712016103) (lf 16712016103))) (node (node (lf 3691175955) (lf 85770967695388) (lf 8191264204709729747014) (lf 3691175955)) (node (lf 101716973740181) (lf 8412679162496524402732) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322190992) (lf 1035951066711900256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 7305766414088694906892) (lf 1728691) (lf 1728691))) (node (node (lf 6375596059) (lf 100064618856502) (lf 6375596059) (lf 6375596059)) (node (lf 12953559197) (lf 8412724202890844700724) (lf 12953559197) (lf 12953559197)) (node (lf 12765570287405265141786) (lf 1103490770289606676) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3514795) (lf 8559982887014198624278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188959098322862084) (lf 3350935) (lf 7305676353091263610912) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 126452897808486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295801989) (lf 981890279399964736) (lf 14295801989) (lf 14295801989)) (node (lf 128108474179749) (lf 1103509465343000646) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456905) (lf 3244399) (lf 891813892698193962) (lf 11879456905)) (node (lf 11879702699) (lf 981870487788011548) (lf 11879702699) (lf 11879702699)) (node (lf 5436448781) (lf 8412697199984778100822) (lf 5436448781) (lf 5436448781)) (node (lf 827469) (lf 6051198665889813790732) (lf 827469) (lf 827469))) (node (node (lf 153933104447496) (lf 94565113888779) (lf 153933104447496) (lf 153933104447496)) (node (lf 11437512780695877238806) (lf 1035922479812231212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 1117018059967430756) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 7674521155976508391444) (lf 7986667575) (lf 7986667575))) (node (node (lf 87046201075363972919820304) (lf 1008918473160097803) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819292335) (lf 98964503085108) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 1103512760656707606) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 828753600967917590) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3326235) (lf 7305766419586253045782) (lf 1335429)) (node (lf 12013854883) (lf 116557293273172) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695665) (lf 8043744286519220420662) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025195727) (lf 1103489671851704356) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 112710479126669) (lf 3342667) (lf 8560181050895361425440) (lf 112710479126669)) (node (lf 15637880969) (lf 7822194192156302082076) (lf 15637880969) (lf 15637880969)) (node (lf 127008023044291) (lf 954875278705459276) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 6124994647185017716744) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161240211) (lf 3383707) (lf 8191291214212866113584) (lf 14161240211)) (node (lf 11879702701) (lf 8043591158634331406380) (lf 11879702701) (lf 11879702701)) (node (lf 6375989319) (lf 117656200757334) (lf 6375989319) (lf 6375989319)) (node (lf 16040902830) (lf 6272586616372495335436) (lf 16040902830) (lf 16040902830))) (node (node (lf 1279039888305635348) (lf 1035926879402246196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076653868811560468630) (lf 8486367063997741006900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 1103478674856214536) (lf 14430134423) (lf 14430134423)) (node (lf 2105589) (lf 7305658332095684329492) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 8560289131788860375062) (lf 2483101701)) (node (lf 125906229436579) (lf 1035947770123173978) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235326147) (lf 9150593966940080570422) (lf 15235326147) (lf 15235326147)) (node (lf 15101321377) (lf 134702523826218) (lf 15101321377) (lf 15101321377))) (node (node (lf 647215) (lf 3539287) (lf 7674737337554715590692) (lf 647215)) (node (lf 26941055131661) (lf 9150395794262824747036) (lf 26941055131661) (lf 26941055131661)) (node (lf 1908933) (lf 9150621000632472748108) (lf 1908933) (lf 1908933)) (node (lf 1908841) (lf 7305631303900850290696) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 819740897712504843) (lf 1071971072872398928) (lf 117110136283283)) (node (lf 12148170915) (lf 864785693971841068) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192721) (lf 1035947769519194202) (lf 62128917192721) (lf 62128917192721)) (node (lf 974899) (lf 7305658327697637818380) (lf 974899) (lf 974899))) (node (node (lf 6936696433977169445004) (lf 981884780365135883) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12013887643) (lf 9150539922645040398388) (lf 12013887643) (lf 12013887643)) (node (lf 2040023) (lf 1103486371706159116) (lf 2040023) (lf 2040023)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 828752502127362080) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1035953267681312868) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940565910645915652) (lf 918839884214009920) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504023779) (lf 134704134553680) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957261) (lf 3539297) (lf 7453376409769309945894) (lf 5435957261)) (node (lf 846773498580074636) (lf 8486457122796149047324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043708269824413548682) (lf 1026937270790029396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908965) (lf 1044936277747367944) (lf 1908965) (lf 1908965))) (node (node (lf 5838921751) (lf 819749699241558060) (lf 8560289158177139441734) (lf 5838921751)) (node (lf 9002857885867424759956) (lf 981879283881033772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704933443) (lf 1117015860944126048) (lf 5704933443) (lf 5704933443)) (node (lf 2007253) (lf 7674737324360576057356) (lf 2007253) (lf 2007253))) (node (node (lf 1318945) (lf 981890277923356683) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 1008905281033994292) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 1103512760522489876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 828750302432985110) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106507) (lf 3506497) (lf 882806692772347936) (lf 106507)) (node (lf 15637733541) (lf 7517061127) (lf 15637733541) (lf 15637733541)) (node (lf 125907840311429) (lf 1008911877164236864) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 1103509466014089296) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14027202705) (lf 3359091) (lf 7305766430581369323562) (lf 14027202705)) (node (lf 11745452199) (lf 1008892085954936860) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 9150566962934502342742) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 828743704692031500) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10404098780955983101962) (lf 94567329038380) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091751) (lf 94566456573996) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922681647172) (lf 1117019159479009382) (lf 186922681647172) (lf 186922681647172)) (node (lf 16577781975) (lf 7674539170375017906196) (lf 16577781975) (lf 16577781975))) (node (node (lf 105563922071696) (lf 1117004866834595916) (lf 105563922071696) (lf 105563922071696)) (node (lf 175926223028272) (lf 8412580088802280210486) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832738461) (lf 1103496268250480666) (lf 14832738461) (lf 14832738461)) (node (lf 3326223) (lf 7674593214670058078230) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p39556 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22343ee52e780ca02143e6925aa5cb205c44752cf80ca4b3a971c6d90d714b0e21b92c2a497492c06052e185d648e296fc88f1137246444d52dd81160bdc06a44e3811a138a95bc5a902cd1fd603280c10fea245c3ee8077000e4ae2448c0fb04011fe606087f50ff2245c48387dd11224adc24544e7811a139a96dc07105f2035296cc1d50102042c96bc36d24994b562a880d4a5a700ec04b48498fc22122968c0e30a321f1a967c31b235e48e292dc51100ca496a966c06509194b2e4508542a5930c2439152c786061c8a3ffc7ff01814b163d683f0a5871b9426b52c18c5e465a95fc7e111491f1e03287c6a57b1fd40605233a4660c6a95dc0c10fea245c3ee8076a57348ec12f52b7801201da480c91b12021d0a8d2c05d23494ad63f08852a5671a0c39352b18d5e1c9a957c3fd06354ab63178544a497492c131487391f221ca3e1c01701821f0c3e0484d91a62132955c06f0b4a059a951c1d501024a8a444c90711114aa610b82daa54f043c93c489790ee225a952c2fd0e454a8e1f7817f10ea234c40e4839907203023fbc7f701811f2606087c902fd465e0608545232e1fd2950cbbb08094a7e3f087eca53b158430285d0a53718146aa42ad81060ab294cc58909954a5e47c884aa52b22ac43b87f2a527213446987f09777243443e4abb95c22eec0978aba95c304b409a8ae08f97234c3e552918aba48ba3ebc7d711654a3e8e28632a51b1d943c5528b9242230e48d88c2921b243c48647fd8ffa0302944c8bd11ba2492457c91b115d4a1e911834ea50b1dbc30587b2a5070d3c940c865110624543c6523181de48c293fc52b0e45247648f891d244949f629b8722a4f714ac06a47d181da1f4293cc06f07020592422c917108949de1fd831aa4eb083c3488264a4e7241c41e47e1920e1f82926c067018249340b052718dd635aa937c34f24db488c3c5526b908e214418b47eb92321faa91ad235062d49a648c8846a497492c41e526783fa10ba92ec06924b949260e581950182025441cc7f5122e1fa23e8c087009e02a23e6c89701821f443ff47bf907221043df87cd0fba225492452658ff203023e3c0c10fea1fe43df87c70fba2244924d24900ed498e060848d0ff249864838890a4bf21044698894a4bb083c12f525b886e123292cc1b303fd495e21b8595092549563818d40a4a703f43258206a4a3024c18a87eb10a32464428524f811a149406a4807920e201a926c8072497241c3fc48578f9a215a924c009091948c604381b32461200e48b8802a48f23e440d523fa47e20e2922c9171071205e48c8816911b245c4465243830203043e4c8170f8724643fb400b8302205c40d87c30f921fdc44e80c10016134a920c10f02c9202640488f9107d48fe48b87dc90032464400523d8f9a210291dc84101821f343fe5239841e097291bc315246b0304919c84f122e1fd2918c057015146068be8788997f1ba45c0486f849232fa3ecc765230108863ec886e843f087c1108758a45f1604916c8b30f1a1f5e3eb8912a4571d9491287db8fb62472914c1e90c65489e04f850ca44b1d943d952239216217648d885ca443242c3c6521b8ec2486a3e9c90d0fa621f41ff47db8fb624243c6521f8ab6160290ec3db0f55486e19d835ea433034c314521782460d4290ac91d0fb6216c1a85213a3ea18ca908c74106a1483e3b2878ca41b086401b520b83da18ca904c1f30c65481e319855b11b248164588580a407236c3eb920190fe10028ffc7710f6547f643c91fb83e610028fcc87910cf247c43351f78c6247d6457891b11ad47ce0f6840090bf217c20087d310f947c648e891f10b547be1988350a3db057c1ba490392061d0a8f5c8251163243c45848c19182247c41051e9823e04743ac48118fae20428f3c8ad23cb247c46051e38fa621ac1ba51e1915a22de48f88b6a3bf0f0c1e28349057147768eb8758a3b720948ecc90f10bd475e01880330cd147562ff809f03f607128e9c22506060ae28e8c777239f057c2cc51898e8e46228e6c3d70f550c4e18981ef0809472e17f82b8a39317ec23d8504a38f18c48e2c90d121e236233cc75d0cf1470e3b883e506e547062ad857ea37f0f0c1e391bd8116085c18082b8a37716c42d68120a37317d410051b78bee08021acc35902260522327c4410c9d46d6046852d0882139a65fc761075a0f4c1ae4cb1996246d436086c7197d46d666286c3197932c665b8cb50d8a32c28d9c00700020b9412f91b1862e46be41c8917109d46b61e783c6a3570f543d551a9819208028d3c8930d4323e440446998d321a843ac421b879a0cf41ae40cd819a034401b42198432086c3ac51a586b605228d1c53701a946862948622a33f181c31a519d81ea0802466c9171199466e2fb850c840b031410251998a8222348cbc9171141465617e87248c9f023429684de8c8f193c32387aaa3271d841248680a31f023421d918ea32319042948626a31f13ec29284dea31b094c11f8036a31717fc1ee87aaa3130f5c8c3c5ff0f55238648d88e0a30b17dc3d55183899e17522aac6af22dd15362a6855501a946063c5917f8f6245f6484917b923e24728bcc7690f1945de08f818ea2eb1dac3c651738ada15bc01b5171a2e21bbc1248bf2a2e309141248b24a2df087417f8276a2db18148b5c5610b9d) (ReplayFast.packedGroup 6 0x4f2631c91c50f194f1e3318036a78b181c2e953c3810202149ce93c18aba481690288c4a77f235c46c88af121a160439e878ca77b07cc31c53b7a76e0d429ddc1430b154ee63318661006d4ede39f878ca76b0f3c3d553b38f1a4ec65dd8400a75f05141b153ad826e068a53cc24906b929ce53c86e914e54eae1ef8400a753085c15c53a7864a109a9d2c08100fe07b40d053a3a53a4e86462939f921a1e329cec55d0ba94e6e034889524c248f4932800f04bd4e6604380ef01a94e5e2f885e8a72b016c05553938fd6223a9c8c437271f12349bed2e900ed16b629985ad26fa177c0fd8622a71b03f4978538b80ce165447f91a702c14e26020938781c601da9c2c2e707fa1ff443a83eea70717e40e45381809e02aa9bfc11702c9188631085710bc54df62ef9176a6f703240638722a6f31cbc3428718a6ef037c02384f5012d49ae15e820d24d549663ee8076883703ec20d9258836b06dc0da9310a6eb1044103537383721eaa9b6c03f00ed458e9b68916a2ab458c28a851f22a9458e8b1851322ad4dc635286ab0eb14dbe2a2936d8de6150220dc41b083a03ec91881b300ae0b4c05593390bf61d7c9b1536b85f60cb2222c37d0712110e22284430eb14da644b848a8f93020c17687c8a6cf052c1ed835ca6cb48fc12f53638846106c3d55361829e17f40e2535f91da23142e7535d81261bec04a535b8b5205a29acd23f04b94d5e3a6879ca4bf497c130535586760d729a9c53309454d4628a88dca69f0bec205832c882f105c3d5534da53e02529a5c2fd06594cf61fc83d126794d2619287d0a68f01bc06a53458b9606129a1c5fb0f554d060ea817ea67f0fe499ec343078d4cee17d92f2a673052c0a9811306b94cde219848aa60f01bc983533584be005424653338a6e4c92998c39107161d62997c2e50d0e1cc438c51a38612468a92fd25f09214cb627a8094a6570d3c42e887b07fd0b5616a87aaa653002424551b185ca1a1c39891b104bd4c9e2ca8160a5972374965532586121c92991c03104a94c8609d8237006d4c7e2d2816aa63b163434184a2903705fc40d82b0a637086412a531980ee4c5e91f92e0a62b1f8403b46778cee0aa2989c7610eb60ed2988c64d0f554c3e44b848ca61b1a24928925ca6170fec10352f788661232973c30925b314d406a526b85c649ac15752d391421502968c03102320d7c12a518988e2462433c48bd917a1d0a967c0f30a0602b2966c1910fa14b0e07e82009093212403b52bd9102100221fc43f087a1d6295cc1d711b94abe18483f8a55b236c318527581ba0114161924a873b059c3c18396872b0e543a8839ca4af098c928d25f0919002e042800aa49701fc928483980fe20e2924c069257146e6034924aa36f036c924491f810a4b4248dc51925cd246617292ce8f7f01ac3df483d80d220f248bc5152559243e17392ae920f0214961490585e24b62481c06b24e923fe28d925691fb17fc8db48fb8bfa46e247cc07325ed23d628992cc91e301fc969407780ca01da0bfc08102fd0976034825c812f01fc04b42af81060aba0c0c081030106160408184891f01ac247448d80d61232049c07f0125135604284d4891701ac245449380d6124a248c06b0921060e040818284c301a4130426580d20992131c06904c50586033816089a70214269409580fe025204cc07f01310ac604182b089af021426b48ed921e240a45dc90f117521ae487886a9047246c41147c5920e1f12474c90711d120d6483883491bb245c95e47bd922e1ef244cc91711e9220e48b88989103220c440486591062192415c8831055204e441881291b7237446d48c991ba232245ec8dd117922ce46e88b290532374414404d91fa0132475c8fd11e1238e47e88e28f9f247c3e7487790ee23ea469c87711d922ae43b88aa911721dc44548d191a623aa443c8f911a120be47c882e8f8324643e048339232221a3eac91910651d0e48287428f9f23fc3a1404d8faa013200bc7cf002d1f163e280168f831f0400b47bd8f7a005a984c1d505da0fba970c06925c14c160e59304a3a7022c8e951cb8116472a1acc05d06b1137e04684de8163021c05840ad810e02b233dc75d0cf50d863b0836086c71d841b1455580e21552270c08d09c1139604684e484ef01c413b42b981160ae20b5c06f02d502ae04380aa8153021c05440af810e02ba0b4c06f02d1059e03781668d031d74340467d8eba19f233fc75d0cfd162e3af858a86bf1d841af43658ec20d921aec76106b91e763ad879ca2ef02248bb418f8112063a10dc761043545be038916ea60f0c2493d524180de4902982c081020e064c0bf41c18f761eaa0b2c06f02c906fe0e087a9037d214617380e707fa0c52423c851108d468632091a0a60718fc10052978c7e080a251c073094548e6403887090374a5c40d487591a621d2216c2f100d207541f7842d247148ee3d087a9084d20f617881d524720fc4216c83d120e21c2212c42d0f46109244fc877113d205648b8814908348ec13247cb802e1f2c42053018066120a97fc3030e4d48ce39d8544818303043999232a5fb14cc35e52fb8ce635aa12fc06904bd4be632582008ff71fec06052f781fe4bd629380d4a5e703fc978c52901a920e641c8096a5df16ec10352ed8e66150a95bc073256d4bae041924ca5d3)) (q (ReplayFast.packedGroup 6 0x4abc35d5539865e54de1ef839eaa6b03443bd8628aa67031403681f3040e3b0aa97d52b2a5e3a3c037806d2a6305b4752552f80de54ac0368eb8aa5b009400c814b07b6053aa95d52b02e205cc7b9552b9f0a05bc7ef552984ca20240b055279d5605b474a518782e242128b4c0c5040e0f5c1004e9780de01b47568ec302da3a5a8afcedd203205bc7d950ef81a216fc314952b00de43bc8af95212a4e271ca4a8a2ca2bf03442df86290b8a01b43ad80c500de009400c879922be3ab481c85570766081c7f381731ef2052c8c3814ea2bf1e4c06885bf0c5254ac87785c500da009400c916922be0ea41d79529029e057c74b8a05026a263a8afc0d10c52031403680250032081c761816d22be3a5a8b4c0c5004a00640b781710766081c7c8915f8762053a878c0c500e201bc036802500323b3c800816f02e243647d19073029e0ebc10350ef81a2033c03980710d061c948af90ef21c61a14878515fa2d2457c3439160a2d31a243489168aa571e6c261913aaa5301cc03889c11372275c4e3876f0d7618c437e9415a82a2352a93c0d1019e01cc03887790e461aeaa92c0732261548e3d992ada55a2492a90c07100de1df4a8fc343073554761f291ff2a370ffca8cc881124d50661ee9418aa2f17cc0c581c2aa2b27040f989b0aa2721741a85511a9fe4742a87c9cb0dd22742848c36d212154360b881731eed542e51381f313b9461e1ed9186941f17cc3d549db941e07cc4ed51e18b3247842bf550982be271aa83c07300de01b480a8ed902e24202a82c07100de0cec1cd550380e601c4a80c65f0d7153fe45b88d4a9fb156ca7d91e123a153ee09a921ea9f30b9492454f78f7e097aa7ac7530eae089aa79c2b929e30d0ca77c3cf078553b6179825ea9d71504a74d3151149539e0648206a9cb03240638726a9c713fc949c43b09bd207615f881d02fe00140099292903b2074923884d0fde0ab40038092a9c302a405694df87a2461aa6ec5cd03094b160ee82f525894a4e1719292a9b7074c0858160a9b303bc0d480a8a9af15cc2248758a9ab178432754d385d60992a68c05f0b12120a2d7c11b0b5e05a2a67c1d902c118862f884db0c4153369d8878ea997314ca64c6ed181d531e66086fb16f532f63768cbca98b1bb45a454c38dda327aa60c6ed15b152fe298844909c1506e1e5941aa97b52f4096813515b952f655b812f176d52eea5d8939026a2502a5dc12f025a262aa5cc06f02ce00ac06a48c191820682a5bc3cb0f5552d63b38788a9671e0c3ac51ab8f7246aaa41c73d0e7e520aa58c5f90ca152be1d994a4a933197ca4c54ad868204fc1b154ab8c0e173a284c3dd014e0b6a23cc09f0a11119e2338479006d4c0600e9300a9530f9420054a78ef252963db879ca947021c045824f05b952861208364a6cb4d9403b549f915a527645b8598a93704bc90f54998da619e2a4bc1230b0152560af9018a9271edc370879ca92317fc284548f826a4a069408350a91b091416c548b866204b41a854898aba16029c8c08d011217bc9c851ed8eee47b2a43c863290b22cc90f54838b0252061a8947d90ca22d29b0c0870056006c0449361037d4e462b585e88d2f1a5c3ac4a8587b251f24bfc519272125e64bf8a850dea25e24bfc6e90dde25faa3fc32505b5299653286f10dd62a12532ca650dd229b2a3ec24105b951ee3b5947aa3c7478c491547b86ea1e341108914a7b31d849ec54798b0222cca3bc91322e951d630385d09e5306640c98f28a8170f54a0554738f5210baa38c05b015951be42e82c906a9088e11182250eb151b63d1879f06921d6411283c6a8d7230c46b8632a5bf020c17187fc89af146421b849325be135aa34c63f0c51519e07f8556a8cb01a410587bca8c7147421b86910925518627084e70be2054aa2fc0850a362372a2ec2f103ba4992a2dc20b045d516602b945781e20b3405654558eda1ec2a29c0fb01a9514648e8908a79715c49e5544f89de13ac781544da76245d2a25c3d10f55512694585d0a88f03f40778f0886f3144c9be849086e30dc439f8378a88b1b9493554438b9a134a949c2bf2525510602e814ea527024c94982aca87f1abc13b543d8f6a1eaaa1cc40d067a50e2a1dd2470fde0252a1cc3670b7e0ed295fd2bf0a8550de94f8092a86b022c18080d4a86704140858ef2a8631f043ef542f80c200daa16c66528571e043ac484785c60c5442382ac855f0b8c10682bd055d50a629086850919509e399831aa84b16a4a11c11702d1508619d83db06bd507e07880aca83b476443e41b7885206dc3d5541b87e60d0c1e054198bfe029c0e45417915a50568bd87aea81b156ca0654138c164a14a08c633281f236c492540da50a16044588922a8170c94217540984820d72a03c7b70f5550163b2929082a715c42f2414d82a600740a6540388e219e2a00c7530cf14ffe18083f8a7fb14dc39253fb81e6155a9fcc6dd0cf14fde05382dea7eb1b7434053f381e602b29f8c7550cfd4fbe3038632a7db0cf41e345d78c22175a9f5c56b0b154fa61278362a7cf062c0e353e588f6162a9f1c7830b654f863c18398a7bf182c31953dd87a609241b253db86620f941ba53d987a61eaa1b0c33b06c14f5e1e9835ea7ab180c91253d388f619fa9e8c1fd08514f3e1ef83c2a79b17cc9e5c18b0bc9) (q (ReplayFast.packedGroup 6 0x3ac965563b8ab658eab25c6eb18c959263758c78ac8f04bc948522f8ab648bab22d22d0b09501e3ad9406ac8747143c756418dfe33aa373c6570e161b9ab1fc2170cfd58f619282deac7704dc91756398daa19eab13c6eb2c4d48be3b4922eac6f1bac3748d10ac6b1544b19c4730a1958c668786f11a395566aac91749f6f11fc128867e9f5b3eb47db87ad1f6558be3819454ac5b1a248c0562b8dd231bab14c2450d01589e3748d76ac4b091433d5623864a1092b10c24505bd266e4cd86f11345587e3788cecac3b07b40cf561b8db21adab03d6071621586636f8680ac27584c647561189865842b0bc6e92c2b1bc464156138dd63212b08c4ad0d6d583e0888150ac1b07b4649560b8dd652f2b04c6eb0dd23212b03c6e90dd62c12b02c6e90dd63542b01c6e90dd6337a908d2110b0158067c787391f0557fe4868824abfb36243788d7294c3298437486eb14d1298653086f115012f8eafd8be30dd22f92afdc6f10dd62fcaa75c0e529d52076173881ca643091c99047c983aa1f22968c10f25a1492e06e924aabf314c4a3046938eda1a4aa13c0eb284d5176034945c86f303941bc538b83b64e2a9bcc52126f1246e072891a9233038c48c55b98ed256e2ad9c0872b654dd607d9374aaf70114abd558b80d2562aa6ec1d729b957de01f945aa65b037c996491785f6514a2ebc5610bad243e0748916920f039c48749038a32241a177c2ef120523fe03588feabcf17ccaf355d78bde575aad5c5112b5510863268420ab13010cac455338bfe54caafac117256d50fe183943eabe70f948ff53cb8be64f2a9eec3ad27b923c606c88f0aba70cf4ae954a387b2528aaf8d5e32bda02b2af7c05904a957b600f80212bd70ae406984e0abd31a44a7b55e78316179aaf2c18b0bca1d5c1e355e3818e032415c803509c1578629b830301a9577e8ed8350abbb1da491694faabb71b84a5755d983fa52c2aebc18b2b5d57561a18396aba70f341e055d191ba004424555cf8eaa1ae2ae6c0e329ed572e3ab839aa5df103497755c9867a0f341e155c78866123aae2c2bd10a1570e29892fea9ef4e3ca7b54d3841e534aae0c31f04a956fe36386c51ad13306ade8cc10de61bc46594cc1ab7a35c437b8cc0ab7b1ba437686eb196956ee5a886f519d956e62ad859aab6f1dcc3b4876f1b0d56d61e382cb237d56ce03680ed234556c610582f104b94e060769380ab5f15ac2f255ad8cce00da8c0c76523021ebaad5c43509d6134aad4c3f907960f1a8e5c21d2395569e025867308b9569629785e10c4d568e08b92788e3f085413b471d8e3a034c38f519785ce03ac39d9196ab4308048d581fea9db1a44a76559f8bfe072241ac7ed106a08c2acec5fb0b15566e3a487450b6556662ae857eab27564c48947db8fb61eba210c4212a99565e31d85cb0c4555fe14d957ea5bf17840c7484d855a213496f55958eba46aaac9c8db0c71564620286392b1f236c43f52758586082c17292752b1e0fec3f6883524e6516c12e834d06ce0ed2ac7c2c3012556361888404aaff0a3433d46438c8655faac4c1992b11562e041820f0f81562606d8094ab0f19e4ac2c7530b15560e34482e501ce4e6c2498011002a53e2ac0c7251dc155fe32487aaaafb01b401280190ec21d7c0a78d92aaf70b0c04b55798cbe19e2abbc3672371107e4578582882f107c20b557584160972349c7030d2555ce039806f0ea61d342d955718e060f94a2a556f916a21941aa556d8eae1d442d9556b83da18e2ab4c0cf0f720fe2ab3d1ef137155961079248a4bb0bac92e5563951e0c444f75451a8a24a32ab0c76b24da47baaafc02500321d843af814eaabb062c1a183c2aab729543748a50aab3242c42e91eeaaaf084c10887ceaaab1e243e78908aaa7197c33d555192aa07b44f751b7810246daaa7c89b10751aee42e83548d6f1aec3a686b6aa9b0314103554ba02605c483f55498022124aaa3d0f7057e443aa9dc16f1f154f962b485fb27c954d63b287aeaa67029c286551586da1002a85c56b0c45527e2068206a427082ca7c51e194d21be44bd50f1886e134a877c981135208ac5374ebb8df2252a513c16d0c65276e06289c1840e54ba1b7c6e10b7e17144ed8a2702be0dbc0b7817121e2031410390ef0a7201cc03680250032132c22689c11d76551c4da4ebb8ab6484c2c149c1804a0064aa389c0944f0dbc4ed816f02e243bc29c807300da289c2e284cb140a113431991f50b09276e1b790f1018a081c877853900e601b48f08ebb02e6171426589db089a542c3bb855b293e160a75dc0d100de3aea9c7c015000e4e3a8f0d0f1018a081c068806f2a2a3aee3148fe686df0344037806d06de18a4756436fa1e2031410390ef0a7201cc038806d2a920d9c0af89dd144e542c2e284cb2a663b1475a8ebf089a54d4344836d06de4784a9d8ebaaa9343c4062820701a201b4aa486291d8555268789515818a081c01280192a2a1714aa3d53d029e0eaca97551787a2545aaa2c45d10661f7aa97c06f00da54baaa1c15b02ae1f0aaa0c7dd111a122a9c9d393012943c637087b721de14e4039806d2a7e16fc2e284cb089a0ecc3ce87630ef254d4a9290f123c21a248a051e1938e284c516855b02be4782a9fc77d07525292a9ec77d074a5412995c33126554ad695a8316aa77) (ReplayFast.packedGroup 6 0x162c09195d70bca488c9fa817d250e362458895930b7220ac68e88df2d5b182c9145593aea62c429fac5ef0ad6357c656847b2d5a5cb49fa522389b211f4aeb85ef2db22d1c5b385ef0ad611ec2c595930dea2dfc9118aa4ab2717bc2b5847b0b16362c58892238eca0524b9680570d02143435f853903d2564c3c5447d88fa488aa63c8c5117647425a3d4c70de61bd45a357359b121bd45be5223a4464a1e37a85c516f9488e2e28d8897ef22ec462447d88fa13625b6c6f516bd136626c86f10dea2db226ccd710df22dea23ec4d908fa13940198447089210ec1e5867f0cf208a435f86d528da17f40c791bf065e4a1c946878b0ece360223ec5fb08f60f2c23e858b0246488c5fac5fb08f6162cb4987550cc61124ba184e702221494ba2818e88fb11ec1e59693236a023426685590e9e1d4c3ab856d0ad219fc33c84e7237e1afc06985250a6205f48bb963f08fa0f048b983df042a1af43c78bf512162fdc99fc8c30ba9136626c84e309ca034c01a8033088e112421d82b928da1ea42fe933ea44719fc911867889b317ec23d84d909ce111c224946d8b1619fc33c8123244708a435f922306a9136623d85fb0a4a143426c80c92d261d7c04697570b16048c02b973529c202a409e81ab28da00dababc47b0bf614942869693011a1d4c33f8059047245ca5b3cb670dea3572baac05701515b3e198847b27a619e411486bf2d9d5d4e0f4819e995b32b437d8b66aea31be459e55ffabfe067a67bc60719ed5d3e0b3839eacef04b40f39676ae9b1e043338758ae97015c07880a8ae9318443038d08ae8f07ccb9c447d8bf6028c23e850cae8b17ec04693bb006e10ec28681ab0b155d0e1e383c32e830c0415c573f86624a02b9ec1232d7d5cee3088d00ae734a3c3c655df866204b4aef81a2ae6f198c11c867aae6b1d343b193d30f1a08a4b2b57338efe1d62b98c78104e20e7a650c6ed19415cbe0f694a8ae5b17bc2b580612e5701742c553cfa44a05f49e757298eb60d0c3be8758ac7f58fc15c5727a38e4a32995c3e526555bde18596f6a44f17fc9135725826a1602b1fc6632c7d5c8e26693a0ae432494b8fc70b0eda1ebab8ec33112024882b73c2712dcd5c6e09a9482ae33034c01a82b8ae2f2d7c9e08b66ae2b03bc05457138e8a1d1c359533f831e4cfa853c607214d4cfe99f83c4a90352042c2571191a22252b87c34328360fcc3be83a923960e5ab86c60b0f5d5bae37596eaae170cc43ba87cea78f1a0433d847f278d2d3e5a7970b0df23372b85c6ef169f2d3c3758b50ae135bbc16283fe813f0f442f896d909b6062caf285e50ea61d5c8df83c30cfe0c0423f82b9013e009ca1a57078eaa46fab82c781073551f62ad947d23dd5c0e3c0967eae031bacb8056cdad9a45d2b80c6f915494a0e1989282add71bbc59d409f813e5baab7fc08f03495bf6a4094faadf705f40cf56f9916a204c0bd56f783be1012b7ac15f116a204c0ba56f387561e72b78c22b2ddf0cc41a755e58be60f44af256ed8dda1bbc5a555f18796501aaf6c6ef0dda2c62af5d5eb2bda57c41e8818b2dd7053c0e34cb38a6203525a2cb4519655ba61e5834307e60f0ab73c7812ba932ce65986f90dee2d1a659cb6d0df632cab72cb7d0df6330a5a2c6ed0dd61bbc5a255eb806200ccaf556e396461bec5d656e1826e520a64dc6ed0dd6326ab3fc2710d71520ea41967eacef0f94b3b4c5d8dda1bac62e56df889219a2b6ec74d0cf15b6e9df8638adb315e40c685e4adaf149427052078c16481ab6ac77f0d655b4e1a1942cada3110429684e0ad9f4a1c94652bda57a249a99fc18f267d5b361989286ad971ba44a956c995065b1e3788a62ad8b111c08f80cd09cd5b0e3748a1aad832a0c3758a6aac7b0f54b1e56bfacae1e32b41c13d006d596eb2d87d8ac9f208c0d24bf79a8a5a0c69d4bf59b163504b278d1c97d72fcc5fa8bf72d062faa911d2230f1d5af63748bcaad77139c292850cad7307a456951c58c6647143c44cf78c1633dab5bc1e72d555ad63788c8ea77717ec23e93baad671d949cf56b1874e0e52b57c3d5280d5ab62c5962782220522afed6272bf95aae1f2944cad5317ec23796a894ab2a4c52a860b14615aa60a4858aad4f563c20256a5806600840a754b5a96a2fc2b51c6eb1a695a863748d46ad3f1bac6bc435386620d4ab4ec4712a655a4e0149692a87b1d6ca1e569b8de23502b4cd2a10f195a5e09a9290ad2b1dc41f287b0ad27034427356918892139ab47c0fd0389555632b87672aa95a363748bd2ad17089410b867aa7431d949d094aaad131b14a5a568788e25262b42c1eb25955a0e38186c50fb15a0608b818eacff1e34485921190ba22bc908547da8fa1602b3ec6e9172559ee3748bf8acf34a1c3c7567790be47bab3ac90d0f1d59ce368865f2cd14f069e094aaaaf31b44abc5621864a5882b38c60729564a2cb37c76d0e061ebab36c6eb17c95996b328cecacd704dc0f68f90acd31de43595667991e1c0c64556658e063392b31cb11026e33b2b30c6e919e5597e380870b1ab15976380870b19cd535e22380330eb61dec2d994d706860592b2dc7010e162fb2b2cc6e917f5595e35d890aa9571574a555655806e0d2cb29c5750eb1479e2ae939d23ce15fa681c6111a0559462ba816327c5593e3089450ac9b)))) (q (q (ReplayFast.packedGroup 6 0xfe4ae9577d8282094c1b14b6d89820a9a04fc34d17d6027c3db8b6caef3182cb375775992e5c84604576d80b6071ab90c5610c0a47425b3c6030b65027e5f581c107a25de45b385f30316027c301836f2e424ffc3ab85e9011a5db2b90c18b07a25df25b3d59916ce0ada945c4670cf12d9e945977916ce0704bba817d2e41460e13d86b8994f4a746539183199d4a2ebbc8b6717d64a2caccd687056d4a2eacc82b703825dd40be8b5316921e54303947525165dfaaccc2b707a20d0caf5817d2eba5a4c0e08b5316921e54303947506de2314add88b10cf21134acc53ff878e4ffc1e1572196a62d243ca86e90dde51d43038b7711925c82bbfd77f0ee257ccb3387aeaeff314cb378c4aa95f1b74a5756fd826a5bf2bbec3432bd55dee37f8d5aaef31b745f557778dba5dd61e8847128015dce09a8354aee314bc270409f831617cc04f85e6aedf04d4a44576dabd650041a4834b08cd5d963bf9764aed709ac35c5769842e57c29fac3d127e95d9e3c09765893a1ae2bb1c1f3080948b63b5922caeb35d6437d86ed16615d6660686ef165148b69169598a38f471c3c653f5aeb24fd2b71d5ed2dc55d860e181c701de02b28c1c55d230557aebac91bf0cf550ae3ae865f28552fae5f582b6a8eb1574a3a4cadabd632b2b91c24b0d0156ee33186612e452d4eadd86e90dde2d4a5f5c3d117d65d64baf4beb97d6062cbae967b2ebf1b7ca01575d8bfe0084051847f2d755d6e198876b06e559ee0c3818b0112198c33080cd2cf65c8abacc7550cc65d0aacfc12303be567ababc52f0c515d3e3748c1aae8b34b4695c6e91a55008e04480232e695a2eb4594b4ad8b5c5c1e054fd8c1653f2a5ad4b52e45335e66c86e919ad5a4e044802d2e852fae0e085c8968f1d943b5876718a126660b38394932f26644cb972283832d1c0e04b6d97ea0ada48ec56123a107060e085fd07a22fac2b593912bae062c2c586030bd204f40a181450a5e18a42dc85a316da0adcba184dd2e2e26ac48e89a897d717145f54bd5ad262f543028bccad27182c3038bc2acf7189cab9533f80da01cc06280d1267d52d606782b897d72fac15b533f8aae132a5f5c5fd07a22fac36f86790d021d5433091bf03565aea5f5c1c10bfa0f442c596ed0ab21d4c3ab856d0ade5a1c9e98679237e5aec35f84c302fa028c28284cd2d265b148c6821707820f7c5f5967b296a596c485933f17a952d694694b4ae6b0f0c1e2808b2e2d4d86061820726c15c8e1e89717006e061cba157198192188ab8bc349069600dab76c089010e071aab1d56313015b960e181c701de081ab5dd6bb0a1557c617b82b8a3bf092c33e41c1969207042b585fd031617a4aeb852f2be2162c1e886290b462db409185b9197e5d0c197946c923b5d0c3aa84dd0cf200dc35f80cf251a477c48483df123957c623d94ab88761382a36c76525012e0e380953496db1d741a486630eb107060e08b49a9561bbc5c141c183822d1e23d82b7968e1bb437786e9169107065b381c1197e0adc3cac7951a821bbc5b047958dd22db215bc5fd0eba0f443d58795028625e430382b6997f5cd43778cbea7f35bb4b7242b786de57c49fc41c196ce07042fe83d10eba1e1c3d587bb28da0adcb83cb4714831bb43748caa856f17f42858a410dd20adab67c6ef0dd22ccab38c6f5166159ae30592ad2a69564e3c082710cbe1b5435a42b78146021c52282b72be25b3c61a4a418146021c52082b72be25b3c619546d8bfa0f4430387650f1a242c484885d118645ec3d983df242e17440be83c30eae1d54a3652178ab21d0490b4b67ab262d9aa8dd51b0f6158fe1f983432e9d57c62fe87530cc61984b41858aa80319e4b838680856f021c2fe96e9283606acb1f858b056e45ca3cac58b0f2a5002af5c6ef0dda2d0a0e0c1c1298b14bc31341c1869a07025fac75d29bd11f6b4a83e52a35070623e95d72cd607045fa86e929890706b35847d03822e0e3748b82838359ac23e95d70bfa0f443ae86e917020704af58b330dd257c4a62566b8dde11f25fac5fd07a21d7423d8bf50f561e5433c51818c164602b31c4752931485e90b858aabd7506caf584e32e321392af8d6cf17eb1d4c5fa55eb88f65a4cb74941b030e58fc06982b709ce111c2249745098619e2ac9c6ef0dd22da29d0c6d7294d11f626c8b4708e211f259ec78716792d7e43d8404967b2c44b708d8888fb2d1c5b393a116be11f42f895bb2956564caf586f516fa55e438e8b750e0657c45528137167a07b40a682031f2957ae6c495790e3a57c45889663191e07b49038d1d02a605f40a682032c3a59ac7ca88290f5a4802ac9d5bb2b261bd4b708aa4ab27598ca4153c18fa2132a9d0cb5f08fa13345b394ab2b764e8437a8aa5026e5c5a9d0d663278235025afc47d16be027e2f995e5013e57aa5afc47d27422d1c5b383d10eba17fc3d595bb16be1edcb9a4b5fa9562d7c3dd54ab9b161bd45bf4b5faaf21334a5586f516be59c45ba54abaaf246d41e884cd1a82323c6be860729561db446489250f6657cc1ef8c5306861df41e183c1030e472cb1f839f01a6059ca6b84e6a74311f45b393a12b761bd45af972316fd4e862668ced1a824e846c553f5a37e19fa943cc8f24471bd459e447d89b211f423d8b4688fb488c23e85c51b1911f623e856b0bde) (q (ReplayFast.packedGroup 6 0x5f2abdac5f32f695e0e36c9782aefb0f6cbbe55d98f725762abdc0dd2af55f162f997c4b0030f34c005543821e059a93ac0d924e951be0339542836f0f5c0db5385839e4e12928c69124a253b25afc2c728de2d7a194c32906420352a04c3d9281160be33c973708cd60b61ec87aaa4431da4910582b81fa49eac14c12d2501609e60686f318a5540e17e9452a3bf0d1c1a287812a06197cbc1846723be5f7a661d8271b121bcc66158278dd21bb46625825810e0234285416382c60e6ac11d7df2fd160861c18758b03f1d3c3a88120a67b11ec33c402387a2022404580cb267a008ac0ec0ed0159606e330846d0cf1207606e881cb03305cc0b68ea2b02f1d543a68398b02b1ab43ac581387ae07f49c158118f021ae2beec4812fb9603e331823d0cf5603608a81c6b017031c10357498392071408894409a5f017c0a74cffae9233fc69757c3806e061cb9a45738ae6112aaf5c7832bd556deadb97c2aa632eec201552b87121d62747d52b1d7254c4747580988f61432c03c46d0ada162ab29c77f2ca56016044808b078d5ffe04697feb00714a431457c583125f12a59c57129654cb6023932cb0030cf41af57ff887600dabfec51b22a95fee22384deaff3059c1cd485f90be0d3a627c7b323fe313a951c2ed25455fdebab85e8a7b71dc49ed57f5867652cabf9c4dd0a090e761ce8394af9317cc2bc81892f925dc42f457c98be65f242f284e103120332bf8c7812fbe1d62bf7c2f90d695fb61cd97eb82361d62bf4c7832ca55f9e33d87550cc2198c1b197e5827600dabeec3db08da5f72befc3452fbd4b3e02d92ceafc70df43ac57e18b56167c3ac57df868e00da53cc76514f11f6e3b287daafbb0514bed4cff8c1633fabedd4ad06c60cfc01b4a5b94b629343028a36afb31e0c2ba83470eb152460539490afaf1d5c1cb4c4f8eda313abeac86b12455f4e3be97ccafa3044c08a8758af9f05f45fa4c2b8eca30aa903c135240d5f361a38396af9717fc28557c98be6178abe3c3e5170d5f162bc85e4af871d9c68d57c18d1e1f3abdfc3f501a95e9601597a4af7b300c0af8c6caf771d943b48d22af731d943b58c58af6f1b0c3638becaf6b062c2f457b3818e0fe2bd8c22905415ebe27594eaaa6f1dbca9b51cf8c22473abd6cb470f1133f62ae855b19f94f663dc93d8af570bec1fc57a9846e0d72bd3c3e507fd473e2b091ceaf4b006c0a796ec8c3b18749e557a3970208ac5fc54978ede4a243d74bf78ab61ddc0af8bf70b3205f445c81c3115e525a615c76f0ee230aabd0c6032bb15e7e1f292bd2d295e7644d88a2a3ab0fdc8ea56938ac22fdaaf3c0c90c5547561e89693013e062cba191d5004e035426d861f2bcd5e6e04f979987a2154e2fc943c8a97154c2a580d4af2f1564a4b544987ca5122bcac1df251d4a8e08392a2af2712fc15257918efe1d64ad6c6652b595dae333976aaa6f22dc8bd85610c2216643d981552a6d5e3e0c583c2a79f18449e7578d88d2162abc5c76f02be57cc944d2890b315e262ae93cf92162424461917b279e1742bc3c6f119a95ace94296b312455276a4e8908af0b0f440c593fe846f08dc1238036af071e041388665092e1ae2bc0c49b0d715dfe18483050d6d5dee3778c82aeef2dc43778d72aeeb048c90f575da52a15025bdc6f90de21bac5bd571d91061fa25bec6f90dd62df2426c2e310995c3e075873305d248d2b83c76b2e3959ee45b890897ef1ddc0af8bf68e871ddc1988742acbf15845fbcbf70ba157b63fd88870c2d51263b785610c2251243d955bb915e487aa88d65f2ef63592a63c33128d704d41a85411a8221eca991c05d264550761d993a0a2db51ac8b654158e7a174204fc09f09b3136437486ef0dd62dbaa00c76f0e024fd6a0a8632a757181c3058cfca7471dbc3b88b8aa5b347eca0e8350a5ab2174407529d803e00c40a74bf797ee16628dfc54925a9463603992d8a2ff07cc9d54cad82461612653c6050c652fd62b08605298e4a725f5c44309452f6e0e181c5075f015c0a741c1819218a204fc1c103162facbbb83af013d1e5e29e8ba6875f0adc0e0818b07a20cf48df821b2e86009c1d78bf5231a1e5c65f4a79a2fe1e32528c7692745027e04f96e2932f046c0b448c5aa2218c224acbf722d907060e083af8f0e2faa1d2c573092a112a0e0c09f03820e945ed8d5f14a21b6c8c682b6874b027c1d782b68383027c1e881c1074a2f3c53c8d2e874b027c1d283af88e22fd4bae8beb0f6e56ea1d2d7070383027c0e083af2eba2fac5fa847107a21b6c3db94010cf202243318661074a265a1d7ccad038359ec0e08bf50f6e2faa0e0cbeb2cf6027c0e086db0b7e57b4b8787b707a20cf41d7879d06ba0d7c3b191bf0246069c0be842907be4fd465388c511625224b3053f58c0e1ecc490892311864fd445d93c5099e5dd2b3dc09f2f0211c45fa975d0f7656ee1e886db280219e43408089030e1984b3d95bb2efe2f541b75781a7f2027caf683d114f30cf41d88a78ad17092433e55eb8ae61d628c6c3d1067a57ac0c3977d2d2656ec33c867b08d64632a5ac6070eca4e7c462892328ea48940be83df2b914fd62ae88af118615fca3a844d02fa4fd21d2d68b07a20cf41e381872efe086c9e383a5004e52d2bbfc23f231a54f4a5ac3d1067a5a4c01b94b5019e) (ReplayFast.packedGroup 6 0x7cc839438381a2168c2c6862913820dbc1028a970c1a2804aad80cf00de01b41c18a1d124a27541fc83e51dca408c0b89412924b156c3b1878114f61a443d787cba92e248449288af11b6289c90f43838c1a08144e085a301a21634314836f152e28044d489332ab60314037806d00c6081c0f98ec31fce42140b7984d02be05641da8f9112421e041c1858910ba29ec847909506aa121c02087ca8b4708144e0836f1416168c51a49c1840a180cbd88a0b0c1a031401280190b8a1e4c0a789c094171d8c51a87830efe29ec2db8a0aaf630814aad858d291e18341028a010efa556c30589d7018a01bc10381f302be1e4c7ef4a01aab627bc1b7877b13e2182c4ee42058c1a009400c8787040a28044ee87830b6e0ed40a789da940318341028a012ab6182c4f8420594020814c3287632ab661443c6891511021e1c306807100da07cc202830b076a276c09197b12d7d61963c18a5a840b1e1c3068025003261942f785f302a20814a9783b50f061722c32d55b03e66194500587384520a92c32c7632ab61e3448a8881080a244c46d86390e721d8caad878d122a2204202891311b618e4075806308020b9c0ee85150e9e180c485882330ca178c0688029259613a42705865a74a6192c28ca012ab61e1c30698511356260caad80cf018a0f941fc8207076a07cc83e58518f0661444c741f5922a220448988db03ea18dc0758404b0e31b7cc36c9c50de22742500d55b0c1a1d8c06880c500e601c40368207140261b4c38878313ba18a4c355871b0da2804306922b018a081c3c3802500320ed4a97814f0b6e61be4ee83e5137161b630680c5040e1e1c068806f00da1634314986d076a461e80c91871db961b650087810c1a031410387632ab61f6c068858d0c5201cc038806d30d6278c38589e4b0d748ac3ed82f503e641cc84e8ec32d321484b1695ccb0bb062cbb7c3d107855d1e290820b24a12806306955b0ec65d1c4f8460daab61834bb78a0130ba61ac51b8a4d0ac245e4528890902fa22dc8e896e913ad6176068860d0c522804aad976f0e9e61ac51b91791226236c914985cb0d75dbcc358a010fb61bf4038976f0f0e18343c280732c3561ae500976f00e201bcb58986987be48aa777ca190de228424e5c9cb0dde257a775c07300da3bac3488eeeb0cf04dc8f75865a79a24a2b54c10d020a1602a4ed829128927d62c5846f08ea27d437b8a2a9403556c3068a0114b6180ca4e976f0ec61d3c9e689452d5251bcc31c33130515aa6038806f307d5a26489968894035dbcaad9179121622bc306860b14b6180ca4e874f004a00649e68957025a487c50f96a914021bcc52a585fa2f2244c408890b115e53ec50f85ef30be048cc30c58b08de11d450086f714e1617e0ba81e930bb4f344ab530fa61e005ac2dc6c5146126ce4e8853d136561662ad8596b0af1b7c4cd55258a7e4962a4ed55b0c1a263c068807300de18a44d5860b293a40c40af9525074e260aa4ed55b0c1a263c4d5860b01a218a4bb7807100de52748009857251a244c46d955b131e26ac305807100de0344314900100da3b3c0b88632b0af263c4d5860b02be260c3ed87810d0a267aa4ec76300e601c4b16899f0f02260ca4e859330ae1afc35b86fd0fb5615e03786d9207d58b6348962ca93b48ac1b6949d22f16156037836d2031614e1b798518c1626aa80fd01f151d613e480886906ed61363b187b30f5e0db434889d50f0229eabb7d76f309a18342e4584d8c1a0314012801906de1e4c52d814f22d354bc8b482010be6501a52dd55b14b6182c3038a22aedf1714bb757c1890e12243e15789aab603140378025003225540a4820103d204b47b5576f8c1a5dbc1d39788a03f14f44ff4ff980e601c403790271ff21a4480f5789946a27540af955b0ec61d3c068807300e218a454b948f0f0a1b6435b86fd0f5e525c492856111b6292c91485ef0bca062c4aa576f8c1a28d4aad80d1019e01bc5478629152e523c80c815f13aa1e0453d87250e06450aa47ca970c1628d2a37c9b90c16275a306c5b70c1929164d986f71389268eb3789a28c1b1dfc3c1877b0ec6168c3068a7b141726a44ea83312ab62a5c50e80c500e601c403780250032053c09a8a0b14964f2c4aa820123de07a442d8f6b1f163e048bd869106da5152505c1350c0e5dbc2ae8fa31f825f04456460d8b461dfc3c187630ea2556c5058983131626ac4cf878d1216244c457881111b618341eb93cb1326181cbc4460d804a00640a7955b131624ac0628071040252ec49c85810b0a48a40f4855f0c1a18e40ba817b1f020104072825b04b251ba505c78314165c6c4da4a0b8ec61e34485885d0efe523c505984d309e291448588af2ede2862c27c5a32795523e3c6890b10ba531c5094a0b86621d8caad878d121245ec485885d0b46523c50f966f0c0e282c9e5984da97647baa47c763291d612e42e946ab0931e0c1d19504b08f05b4200584582de05b4762584380e201bcc20c7550e9a0e6ac1fc3f32d6160f636f82491fe9496601f946524b160ee25f858ab07303940748178b06f147c30c58358bde1eaaa18d43100ed60ce039806d0b2a05c4749583180e601c4037878130221d541cf54f38f025412111c303044653ca3e5c20b0f9656c2b10c3d52c41509e1749426affb180cbfe57cb814e))) (q (ReplayFast.packedGroup 6 0x61fe31781f6a0f70394070907ab0fb0f441e383570696053a016c035005a009c00f83d12d8961ee3638b00b06b1d7cc1a52898ede4a243d958798ab61dbc942860b25116076027981c86b301741ac8149031a0f0ac3bc537259161d608881150bc961ce2fe858aa6ab0e8c9aa586b81160c0cc1558658f4e1e940e1586185e2098a225c4dd08955f5e3a797d6b0bf0b94c2ac6892929614e34482f124ad57a629095e8aa8b010421a84f12a8a614606c8076a82b181c8bd91e5282a1ebaa8cd519295120d602282c3106a55ea42ac1f7105e2152c26c03102916066be88148af63042c0c0579587ae0712bc4c52f0bc24a4a7e7cfcf0b2a3f0a746c4fb1d195be615f82e3062958fe34494f6ac7310dc28c848c9d1b1494a5549b19362606474640c185d20302423c20d057a211aaebc16d1dfd5736171831aab5f222c3f955678cbe1b4433d554d822e059aa8fc051029d527e07a8206a92f14b422084a2a92b4e6c24694938022523e00a9248a7f71bd43778718a6e747f42f485e50cfa10ecbb853578a46145c31853278cbe58e2978c06700d20dda976c10f02d14aee07192b500ed4a3e2888542a507018412a525183e6504a1aec3b1049249441ae87a326ae19ea928c7550cf548de1e68362a43704bc2c2449f8cca127c35c5215828a50828fec7530bca17a42249770a3c75be42c2517f8a5e137a8b4c5fb0a1940fe1e9903ea2cb2bfc3748afca13b0f4c124903ea12b0ecca0e953f22de0a8a847c3a1243540fe1d09354a04703ac28a9236a01f0184bff4fe789fa4fea7bcc51b0a2a148c8b24eeb8d221a1c8994ee585ca5732756c2b3013d3a5e10081ff0bee4d8a513c1bb26e5280607592ec93eb019495d49f181d60c5c2a188ab10b127be07c806d25e1278e28c84370915277608b92de8813105420487aa9383076c99349b182e605c47b849a38bde56ba48ec76b30e64a0a306c0c5293d0e0e8c4933e84274a3c8bc41f5840a556c039807100de084c3069179121245ec0fa89ab0c164a143ed83df0dfa0e0c4c1839f0eaa1af44d1899e870707d4aad82130c1a26ac3059179121222dc48e874123a107d6109860d040a07d41c189c12ab645e4484917b0f0e034431485c91362182cb3789dd13a126c68bc891511021da4038806f13ae0e9c4f891fb07be0e7c3ab832f305226c494049c1aab645e448a888101a218a44f783a72a9a270453e89f103e61b6420083df306127063b4807300e201b430587db0dfa2704c3589e293df51bc4eb89c70fb61bf44e049dda2f224248bd890b10ba1da4039807100de182c94287db07be1bf41cf832f13ba1a44775903102de0d421c1c331123a0e0a4eec07300e201bc87190010d16164c3e7491d8426556c30680d10c5201cc037806d1239270603980712c3524768bc890922f64a141f5860b0fb6244c46d881110ce1da40af83771d5a40c4b16852129ee60e40f886368707084c1c1860c9083222422e4383aab645e448488b70ed21e1c068862902be17241c1985f14b6247452643838ab215ac52d859883eb556c8bc890922f61e1c068862900de07d41c185c902be406452d856b30bd07d60fa955b01a218a40388025108258fc4eb49b18246255c2fe9860908345e4484917b00e601c4037860b250a1f6c89890d907be1bf4b1683952c36271a0fad55b22f224243b480d10c5201cc038806f00c627044ee946f125a275c4d887db2456406489890d903ea0bd429083e90b2658b4aab884093bb1da419892810246276a1c1c0710c160e0c94249c180e201bca8f460d842608144c7860d0246270451b8071004a483c485885d2c7e559a4e0ca372ab601c403789dd28da483c4e0832f122a0e7c440917e8c1b084c51b80d10c521834aad8a0b2f2a483a306c78714b617242b585ef13e9084e1098a350c1a009400c85c5029d18361098a35131e183409a85c5140918361098a35131e28dc102955b0c1a2704a49955b042628dc4c78205146a18341d989c193720cc44ee986f25b118361d58071004a58fc4ed4213aab6084cc2989a884272704102955b00e601c4037860d0eee0cc40af821306de182c2e28a1f0ab604d4a7d8f731eea3dbc456879b0f9e194c34786b914f9084e306815f13820344314955b00e601c4037806d00522a5ca4785c92f1227bc50590191d5a40048188f7904261074098846f097e403caeb84df207e038c81b868912fd18364e080d10c520814aad806f1402523c4ea89ef0c1a289c1d39018944f01b40b783a71db91836505807100de18342068343073d282e0378e9714163e440b88f78941705bc0b98fe693df556c062806f040e27bc74b81f31f2205bc7f34a01aab60dbc52d946f14020eac4ed4a01818a0ea48b449c1aab6009400c814f13821714a4749c1804a00640a785890292034431482052ab60dbc54b821313aa01c403780252bae58fc1a18a4b13de0e7ca9b83df23f9084e3b789a900e601c4037833102be4004818902b0866575c5258561239e525c45c852124a2084c48049258ede478c942460d80de1834a4a89d48c1b26a454b807100de0e541cd83df065e485494245a38eae0f0a1c1d85521b108161c1860d040a27042d180d10b1a18a4500955b00e624940f9909c924b1834aa643838c1a08144e085a301a216343148a012ab603140388383040e) (q (ReplayFast.packedGroup 6 0x63ec77b592180da03dc06a591f839e0b9c46e591d81060bb4932591ba47e098ac8cd44713bb144c28885151e0a3c1c78589dd292d50be21f942eb22f3bfc1c28ef0a61b01b407a84c11e0612d42628f051e1210cc28984c91e1a51fcc85853701aa0b8418183071df64c3477c59158b4a5532c73c20b05ca03ac29b85311e163c1c042851300d6639c44a9261247a499412e81db03ae0d9cc75d8eb1de1639e21b84c9312f12343448f0ca7f701ac77e80eb007e01dc3ee888d248a4fec77c82e504164cbc12e8f0f06ce14dc2988f0b1e0e517c4f181db03ae163477894231de54fee77e80eb007e01dc3ee888d0a1e4fec34193791e1e14dc2988f0b1e0e02144f1858d0b2a3bc4c4b954d071a3bcc78081d531cd4fee92d8f070a624fec787591381ea511c7439911807e6432c87c1691de127be28f89ef1e1564360728076b2036404246590b89823c0c2198f0f11ee1cbc77e828f3191642677e82991dfd48ce0759232b20f1a2412f58f391ee3c34c7498f31d0d641615e8316b2070e1477f53fba7f623d2c64c685319250a4c80d7110d9163f61bf8efeaacb020cab258f9a65e63f2b68c01529d94cbe075927785e657a24f7c5190a263c1c784808d13dd1c5e059868724ba210c43b87170dca3c1cb6891b48e2f0f7c398868728fe0b9499787170a2e148c7848f0b31f2001c1078efb060227bc743990100ee098c3f2836710ae49dc1fc58f98e621a1c17291b104be210c46998f8b203210c469922b0d9963fe3988687249263de04180812e833bec1de8ef2a4930b940349249246a082410782bb2e823beac6ec68726ca6372b68d1fd0a725b44a238ef503960744c7b56d18a5a01cc34394351df6083c92e91b1248a0af43ee8ef72da213ec781938931fb3a1cc7dc2931dfd47f678488f71e0a46d4c7d91fd1e0163ee0ee81d531ef3c2c2f08ef2a3fb3c2447b8f05088201cc34380bd28fe0b946d998f71de6074c0eb8ef11e1616c42ee85d9292e059c0b5801d06ce5fc4131884323fa22ac2748a00b1ef178478581db1de2568c77f45af9e121a0c172936528fe01d41858db30fea144c28b85151e0a3c3c785807313ba3bd408091a31e0205c42d78ef0a6cb000c0079364ab4b021428887f48b5f125c24e947f0d4a1a0c03985af06ce618492287dd00ee00e40b3811b2fe1277624e853328d116be0b485af02324dc20fdd3331e0207540ec8ef31de227740fd95a4a7f710cc78188f7097e3c3247bc73305d203acc7b83170d0a144cc7d88f727f563ee39982e901d663dc18b868511d263e637c86c8b1ef1a14174873301d6144c429884f10b2498444c88ab2852124438d8a010a8a10c421b860b09d23c1cbb88f0aa6f33bf417480eb2bd23be49bc98f584f63bfa9bccefd31e63c34174851301d63bdc01f80770fba1f9c44c88ab26f21bb450058f385d203acaf48ef931e30a2477f58ef82ca045c0b58ef303ae63b62d28f0ab1d74dfc77958e9853e3bfa5a5c69108661484249485590a20ff40e788548d2f1a6c34b4b1b8b4e16743ac471f8e3e0aaa54fc6f716952a6658d8a9f026a2a6258dc12d025e2c6aaa5d54b1dad639e17389f4a9d30394a74928eb1cb10cca1458e39d0a39dc3488e3ab1c3018424158df80ae0542c4fc05b0eba1d7c21d989ea51f13ac94758dd85e61fd2719ce330d0e1a2473c4e339c7a1a147195295a52a150a56fcadf026a2ae2c6dc135025e2b02848cfe9212241d2902c55d240a173a20cc63b01fa106410356a783e65a9c31957338ad25ccab76c1452dd9636613882a8addb0f6c2fe96ecb1af092499358d5811a022c04483c507921ea43ab85e8950b021c0458a84b1a717ec23d9824b1a308a49935519aa3257ca83ec7510eaa1aca808d07d02e24042c67c343300963360458089068646b2a46c0cb01860cb2a3fc0c301966334a46947f06596336532808b01121afcb1287552359551eaa38f4ea91b2994a468978b1970a1c35c548d810e022ca4655cf8ea2573a7b6c15f1ed9632677b86731e05631e31485ed0bd151fe043808b12f20f54a3f53a787aa4e9ac62c2710d721d541cb58c3811602241e783c4a7db022c04483cd27d923fe47f92e5a5ca5372b62c6e12de556162fd847b2b0a4f4a324c3cf31820ad4b62446988d21924bf958c1806e0634b9a43358cc608f49e9412b866a04ac1a858bf859a1f42c5ec75b0ebe1d845fc813519e162ee3d3808b010e0b6c4bc58b9825e2ac2b3fc7470e8a1274b3f58b7af6e2f843628be4b16b178431158b381ca038c72758b1a5b61ad2108c20b04220d3ac57c20b04c162b615983c0a4db1dac93696eeb15703ac18a58a999961bc466658a784166296172825eb1470a546d058a1911a2212c4fc4ff090562762819394a727037c4f184ef2725626e3798544b133085c8074ce989de53aa572c75d0eb61d7c6704abf95ca04d455f4ce199c233c43608ce8b12f05940188276b12b1d743af98950d8a1b1c66d58958eba1d7cc49ccdf0d86339a587cb0f0d822c52060c0eb018162463c0839eb11f436c80d836d2245623624e86d92da9622e15a91ac8163015c01b813d0161608ec118036aa0714dca8156f38efa5bcac44c3b50545621e2b897fab10b1d74513588381c6620a199c33306a1620e07380eb1d8162060e981cb1d395736071873b2b99) (ReplayFast.packedGroup 6 0x7ac780884b1dfe0e04c77484b8a1e4b9477c8069022e3bcc04080b90ff61ff49329247247a49844258f0f110e14b478286912da2143c2464887822e3bcc04080b90a1e4b9477c80690ff6491c4258f0f24ca49840818f0729ba3c2c2998f050d2210dc246484b820655da0f5c1171de6040c0f58887248e212cabbc5370a621c9a425c887248e07ac15881171de60f7c9728ef9023604640188db32aee1a0c9b88f051096075405c810300665594cb9c1850a32172c2738f06aaef1c840f5489d89ce13842f885e4910f04640f581171de6075404080b925ca3be403482b10ff6143c41f83df00621c84341925d10950ac6012802b01ae654c06a852b1e1107ae08b8ef303aa0f7c08c8103004a00ac0188f0f0562035cca980d51e12149c29485251e0a3c2c78387ad0b9a07ac44e8903109765cc77d41ebb2a63c242948f0b0a4a3c1c2e680b7248e221c0c08619032218b40f591a91de90ac678781171de607549728ef900d2020405c884b32ea499493082b10b1a16a47828691291f523c24942b1822e3bcc04080b903aa4b9477c806932ea1ffc44f95771e160ac434886871e0a3c34a4b84af1e0e12a478485cd2b563c0aabbd97500664d4c782816b25ca3be434881171de6020405c81d52aed65d608c81170a46148428e8f0b1e0a3c1c8dd949690971a0c78782b1822e3bcc0ea83df25ca3be40348119017200c4cb98efb041e212c15886e51e0e5594934c033004a00ac287851709c246fc784484b810202e4081884b24d2491c3fb81850a4214742e58f05236a3c1acb9d4ef05714b96c8192e4b2e31484c858e8726f20a143e386851e194b9608d8119006236cc13b92e51e0a65a635486b10eb14b966d9811b023200c413b86a71e1e1a0c08b8ef3017265c4cb485210206654c78485250a523c1c785843725ca1232cb4d86b32d23a1acb8cdb30236046401882770d4e3c3c012802b01aa65c4743990b01f23c22cb8c02b004a035406b811b023200c413b81171de602e4cb4596f9e1a09fc77b59699b661a9c78785210d060204c7787c6b29327040b08f0b0b1a18a431f9897b2923bd297acf09288e03e48d3cef50f8b05c47434223804a00ac07c92f4817302e41118f0f05d26512393cf0b29ba3c1a1c9c39302c1088e05c82e1020600c439385350a6e14c47828f0b1e0e1f1413b836704463bc42ca89c10727469c4f14223806202e417087c504ee36cc08b811b07260e34780822332d160561a38117071a02ea3e2c7270a6a3c142988f07086e14dc78580b9017e040c019801d004a00ac6d98683091a223c40b971729ba1a9c08f8ef28e4f00ac1708025017200cc00e8db32e2e1c9c39086a78d4e6052393c03301720b84081811b0af2047c2ba8ef109ce3bcc78387270d061abc78288ff0c563c2a05dd4ef23960f2205cc2e11df20bcc78787231df20bcc78785311e0e14d478284370a6e3c2c01282eb1df60b9477e82f11e0202fc05d80b9020600cc00e802b2e2e0ef41db8ef329ba206493095b51dee082c3e2803f1d0e0a74c4b596d8c06568c1c092791de605ac081858d0b523c14cb68f0725ca278acb6d27900660e040b595a332da3bf4afc8f0f05e60a0477c596d85d257e478752c183ba63bc1c08f0090ef0744960460f8d0e0bcc12f8843115621dc307480985e616543488808b2d7145c290851d1e123c14783808d11f165a61768efab2cf1a0c35788f51e0954ae1a3811b2a556596344829f1e19658e17e927ab2c348f4a69595381ca03a4ca9595f896a3a1acaec29f2bad656e1b695b0b2b363a4743595789863c32c29c36d0d121654c29801524bd637617998dca68b4d142735315a62a214acaac0e701c6654e77a930d1d0d53e617494f8b2a314544fa594f895a3c12ca6c5210a2e649c782594b8b2a1242ca4c171328f61ac7435945b2823bf2ca1d8f11e1965061408efea9f31cc418d52e78082129c781471780e651fc06a9435060a0bec77d8ef91dfa020c10792e701c61c5ca7c460f85e6143c29985270a5a1c6c7858f091e0e0394ad2860f0a8964fe07289f4b27b1abcc9dc535094564e607d9346b26f14d439044b7896e3c32c64cf0308666322c85c28305163bf447b8f0ca61b4c34c35c2871dfd4c3698684b51e0950ce075873b251d4c3677c98e91e1a1a242608f0308664c34785851f091a225491e925d1df661ac77f829305323bdca198efcb0d763a478684c5096a3c24c858f04ae230a6c77f5529ae221b32a19c303011603d4036986b1e12639c06a52e7a8fe1a243438f0525ce3c3a38cc2ff1df6020c17c8efd060e3c3c03382e101a603ac28b87330ffe1fdc43b88170e321c6c37287ad1e0e3c2c31585cb0bc23bcca19818484cb1684785401383b2019c1b6952924ca4934939801304c954a6006800f2a5146be39980eb05c20c141808ef91df663e477b925d235e6412c9ac083041e53e2a6dc2e105f20bec77c8f01041e0db4404c2651012536ab26c7332c9964ce778838d1e015fae08c97eaa47f48fc03b59319e1e102c957592f82e264b60b28ef0b21f16342ca990eb1d7076c0eb98eaafd30c146d98031023a64b43ac97e90efe09dac96c031060a1a9cc7e8276b2572234c7e855522de3c143418490b25316c478552c18a2a4b02c93c4ad1e11631ec63862ab24b3bfc13d8ef6b247))))) (q (q (q (ReplayFast.packedGroup 6 0x40c019801d004a00ac01897172caa65a42bc8185094a46d4315872684df09941118ef904de009401580d732a603542938f088963047408f9968844712c40df8ef102b600ac0df8ef109620db478080b904ca1a0c93482231d0e47a498e8efd11f23c24ca9956525ca3bea98ec2231d0e49a41328683017265543fad3650fe94b961de8ef301021fd28f4c2fb06023bf477d99552ac9088e25881bf1de24b94958826524d206fc778930d1dea073498e82231e12654c3418db31dfe0a64149829f1dfa3bdc786921331fe02047878ef30d561a948f4531d8d060bec13783011dfa3be477d995532694b96780836d256361ac77c5269b2be143c13284b106ce06fc7788033003a009401580311b6605c4ca68ef51e1e50fc35586a51df20db4780830901aa5954c8c45ad837e3bc4012802b0b59099613299268b5b4cec07f8f0125b60db477c4265806616b4251826532a606fc77881db0a2a657c01985ad094615d42588367037e3bc405c8171094e3bfc77a8f0300821f8c77c836d1e0227d4a1c8083024249261de8efa8fc702e48b78efb010627d22d6c4b106ce06fc778803101a6143c29985270a6a09dc7858f091e1e3be40ed9953096a3a1cc6e84b31e1912c60df8ef100ce02e4258850f0a6614b429385351e163c1c7848f0f03b60214ca987ff1156129c2598f031e1a1cbc94744b18b5a1a843f184b51d0e492477c84b11dfa129c34cd3891e0512c625882f932d61a62924c4b51d0e16b435087e3101648f405c91fd24923bf405b84b0a49302e438bc71700ed47f69c38717800e09722d6c1bf1de200cc6d992491e0247f405980bd03b607340e98f0b1dea3bcc986811d023e3a1c2d68ef90b42128c93493711e12511c78784af0e2e3c32934c4b11dfa02e40198db309461a0c9b882631e1e210c39988ab0a8a18b431445ad860a16b28fed2491e0206fc77880b9020600cc012802b02c2163425a84a31d0e1a0c0b884a7095a12cc77a8eff1e063c2478689170082654c4ee8efd23fa1cec77c89f506fe274a924c1bf1de202e4081803303b2533c2c684a30d0612d47438171094e12b42598ef51e063c2478689dd0082654c25891fd1dfa3be439d89f504e2274a8fed365237112c60df8ef100ce02e4081803323fa0be417d82f71df23c0477d81d9010612c49329953324d47f60df8ef1004a00ac57ac0d5324203ec8d345ad8056009406a81bf1de200cc6d981db039a074c7858ef51de616b408e99690b42128a443d9411df11a669588f0e898f03ec25bc1711de912c6403927302c24c74a6944a58a6614b478585cd1e0d07ae40c9273041e07961b6825c837f06fc0f28f0f06060c2408b81ea83cb06fc0f28efd022e0bec17b81eb82320f220f2c1eb1e0a079477c81bf01a600cc13785a9094507ae0f28ef9094a3a1c03281171de606fc1828f0105fe3beccaa81eb018e020405c81030a421ff43e48857032212c41fd83fd03fe3bd2258d955108e53e4cb744a5837e079477c830505fe3bec780930d1dea0ff4caa884704fa3bda0f2d95503d6045c779808103ca3c2c29184a51d0e131c78284b10d0e12da258d9550961131ecaa86910963484cc9144a583d601a408b8ef3010202e493292610ffa48f42528f050d2253b48dc801506ce124c2c6816a894b07ac08b8ef3010202e44fa98dd00823c342548f0283cb02e40f285170a4265d47848f050d0616c425284b11e063a1c9c487dd248a098c1b3816a83cb01a4caa81eb037e045c77980810236046405c80330ffa215c91e81e51e021a64743930d1dea241c39887331e1a131c784469983d6045c7798081017206fc06980330d323c1434888868d3316c425186830fe90796caa80d3018e0c04c7f8efb1e1a083cc7494ed1d0e079478241eb837e034c06381171de6046c08c80b90066009401580b3017a075c0e581d51e163bd478091a3261a0c147878e871df20794af48f0483cb36cc38b85b11e1a1a6425141bf822e3bcc08d8119006600940158db325ca3be40df80d52aee3c3c0f28f0715ea3c149348ef501fa64e477e81eb03ae3c2c2d884a323fa1a6478641eb805600940df80d524d23bd4a2395771e1e64e477e87330a2e035c0f58f0125ca3be408b8ef301025374924526983ca3c1cabb8f0f24d2045c77981cb03ca3c1c0158025037e035406b92e51df201a404080b9020600cc3fd92472689537657a8f0503ca3c1c34191bb8b52525a57ac1e51e0e55dc787802b004a06fc06a80d725ca3be408b8ef3023602e401986910a4246ec77a81cb15ea22728ddc0d710974c34af48e8683cb55dc787851d005600940df80d501ae4b9477c8069022e3bcc04081190172040ca6e8f05109646ec0f28f0a909755dc787851d099a00ac01281bf01aa035c9728ef9022e3bcc08d80b90206212cc638f0aa9bb55dc78792e51df21a44a6e5577837e1c8aa6ec02b004a06fc06a80d725ca3be408b8ef30172040c28c884b1e162bd40e58ef5261a53dc7434af58102221e8dc8367263d212e034808103cb075c3fd924729b906fe42581eb1e024b9408b811b32a60ac478485290a4a17ac0df8e8701c6038477e8ef50822494a0dfcef332a63c242928f070a523c2c2e685271e1e4c3477a81bf01ce3bf40f2829d0d6d07969868ef51df2654c78485271e0a1a440f28af49097) (ReplayFast.packedGroup 6 0x51a2353c1bf1de2057c35346b1b2b23c32353c2651e161a9c3588f0f05de14dc95980b9023a46e477c4297852e3a1a358c11d1df2088c78280b90d2246e41328f0b030a3bcc01980851e0e14bc35846a784ca3c2c0c28ef30066034c35380850d673c1c358c5e109cd1a9e08e8ef9037e3bc403380b924ca49cc3538f0f06064b8477d46a784463c1405c869104c504760df8ef1023a625a252c1851de6088c78285cb0bc2240c783411da61a3a1c08e82f9060e3c3c06382651e16061477982231e0a4c0c9bc818923223c2208ec2651e160614779811f023a06fc77880b90206009401580311b660ac435984a51e1e1a9c177853704ee03541b3924d03b23c04bf4818d2bcd129625286b11d0e088c782994126f11ace25282651e160ac40c28ef304463c140df8ef1017216340ae86b31e1e1ac474381711dea18fc2ba8f07010a65c2359c1bf1de205740af82651e160ac41118f0500ce02e408182ef0a6e1fec35099488d63088cc858f048d5314dca3445758a5e62d2252c2651e1606fc778802500563c249c685291dea129406a42b1804a00ac06b995301aa14a4784426584ca3be4158995532890ac60c28ef30d520ac41b3803104ca3be41828277077a3bec0418683037e3bc40ed82231e0a019c05c87ff112e652a158c2651df21aa418281bf1de2076c1118f050b2a061477980b902060ac4926808324910ac61118f0532aa0ac42ba8efd0d663c3a354c2651df2088c782802500561aa435880d732a665547848efd32c60be478785750d671a141428f0c8d633c0435882231e0a040c0df8ef10d5227044068897100e099477c81db0b2a0614779811d00ce02e4018924d323a004477d849305fe1a0c17782771e1e4f843d68a388d631aa41118f05020606fc77889c1101a225c1328ef903b6165405c82811dfa122ccaa801124991aa61328ef9037e3bc40ed82231e0a165405c836732823bf477f9955050e09ec7438ef7007e01dc3f387e313ea225c341954884cb09943548ef484cb1ac478782651dfa061477982231e0a06fc7788103030e1acc17d8f0106da4b1491c89c08d67099477e80fb04463c143588f0f0d2206fc77886b30aea0db47808eff081607fa359c2231e0a1ac47878691037e3bc40ed8595017207aa358c2651dfa06fc77881db04463c142ca81851de602e408182fd05620bbc92686a906da3bd4780841101f6061c0ff42ef830a3bcc01982ee8d53099477e81bf1de205c4aeb82991d0d09960df8ef103b6088c782859504ca3a1c9868ef52b06657478644b18d2207aa132d955037e3bc40ed82231e0a16540c28ef3017200cc0f586910d123c3c786826505df02147838531031a139a132c1bf1de202e40ed8eff04463c142ca81851de60474081924d02e20d9c1b68ef50f363c0420683b5052a48da0f5d39b2926124a0c2c2231e0a06fc7788067017202040e982651df20bbc77e86a932aa1a0c0c28f0b0b2a147c3ff8897291d061601582ef1dfa07ac01299550d6203540df82231e0a3bc40c2851313de09ba0c2c02b05de3bf40f5802532aa1ac406a81bf1de2074c040817d00ce02e40818033003a1fdc40b9717030a04842e584b085df0bbc78781bf1de2009401582fd05622bd4358c2ef1e1e06fc77881d30102088c78280670172143c29885370ffe3c1c78588970d651aa61778f0f037e3bc40e9808104463c1403380b91dfa655435887ff112e1aa429885371e0e3c2c359c4370b2a122a354c2ef1e1e3bf40f5802b004a1aa2358cefd03d60bbc78780250056143c354d4e501a918ae9998f0a84df511c8d341ebb2aa0bbc78782651df206fc77881d304463c1405c81030066034c18483031e023bec1b681eb32e609ba177c2651df206fc77881d304463c1405c86910a421aa41778efd32aa18ac1b691e91e010bbe35480d304463c141328ef90d2206fc77881d302060bdc17d8efb1e02083ca6d836d10121634177862b1e1620ecca988171e12565c0c246a984463c141328ef90d2206fc7788103004a00ac35480d732a6035478485290a4a3c2c47f8f068d53088c782852104ca3be434881bf1de2074c040806701721ff43ff923d112e18aca76801502be124a315c2231e0a14840df8ef103a602e404082651df21a448dc457584463c140df8ef10206009401580d732a6035478485290a4a3c2c9c58f0684cb088c78281bf1de2040c012802b006209942ba80d732a665547848efd05f24b6ccb192f304ee14947878f0b06ce0a147838f0d0d0a4e2a2bac17d04ca15d40df8ef103a602041118f05017218ac7878eff05120a1c7868e870d0a1f1a315c081037e3bc40e980b900ce05f413285750ff61a841118f05020600c4183827706ce27047858537329115d61118f05037e009401580310a1e148428f8f0f1e160c1c13b80d5068e04842bc84b18aea579a252c0f90f890996132994284df088c78281bf1de202040e98103017249342ca8f0b00ce1ff443a87f7102e4d049848191270a0fec94b8ef484cb05f41118f05037e3bc4012802b0d7e0994183826f0a1e144c97a80d484df06fc111817d0d7e099418382b10d0606fc77881d30102088c78280b91dfe0a1c3e38e8684cb607c83e86b30ea60482111c1bf1de2019c9348db304ca088c77c84b11de6074c05c808104de1fdc40b86b10d52)) (q (ReplayFast.packedGroup 6 0x211415644d784460bfc77d83071e1e0474caa83011d0e63c4786873131ea3bdc93588070dca214c78387e11d1a1a62111c07104463c249278f070a4e135c782452784463c24038852701aa51fc2578f0c89af088c784807109ae3c2c29480d528fe655a26bc2231e1201c4cab811d06023a1ca3f80d50a563c3c34282e9123e0e4e26b8efe844701c408e830b06023a1cc788f0d28fe035411187c51e0a23dc78787c70a6e14c413b8f0b1e0e0d9c39399170b2a0e4c4f18005112e1f9cc86422386023a1c786811d32aa004c4048f050d5e14cc29684a11e1e3c2c783827104d605a411186b290131a0c28783011d0e047439d995511ee3c3c29b85311e163c1c92d889524c2215c4529233121e18b477a820707f6573418e8efb0576472a403c2e33209135e960822383b63bc20c2c04129d1047677e811d04450586c978ef4823b221c08e947f0d0e1a247878f0505fa463208ec3011d0e0614037807100e63bc40b08ef91e0a047440389c706da3c0477f828d1dee00fc03b87dd09ae64c2403c18506023a1c0388ef902c20d9c4028ef7051a3bfa08ec3011d0e061403980711df201bc0b086bf2b9e04741b3878107360a3477b8805b15e183e01f923e823b3bfc0c2811d019e102c1fc411d86023a1c0388ef900e63c140b086bf00263c04c1882f129ee144cc978eff1e12047477a4185910e201478783011d0e0bcc30792dd1df6061492e92450fba201c782852129ed201e1808e8725ce01da307c2f328fe0c0474380d30a1e201ca7b8f0511f214cc2968f091e163c1c39795a50c1e075c0ee820f1de64924780480786020612402d47f06023a1c05982fd1e120354ca9850f0a6a14c429b8f051e0e3c2c92d8085112a498491e897f007e3bdc13c8ef928ba49747808efb076e0ef41dc95b48e2f00dc21c84411e064a3c78344bd85d24992180d90931f663a478688051e1e51fc03687171e1203e425e852701aa3bdc95898e91e1a1cc41709955261a3bd4343820b04be46c493982bd10a63bec48383011e012016c748f0d28fe01b438b8f0901f212f429380d532aa4c3477a830306123bec78083fd31f6211c77b47f786da64b225ec7171e1203e4c748f0d28fe4c3477a806d1e0a1fdc25e8f0f0a560354183830306123be477d8f0124ba49cc42995c5324512f678287171e1263a4786873131f612f4c6447f781f263a4786947f00da1a243428ef91e1e0c1c93d4717a56263a478680130fee3bc438b87fd256e3c123fec2e50a261a2491988a524c249cc99a47f785ca6554c748f0d261a3bd40e684b51e0a144cc2a47e38a620bf4c904717a61a3bd4009862f0d634aac78542978a264bda0fdcf051df207ec77b87e31e1e4cbc47b86b083f70b9403599530a1e004cc7c8f0f0a6214dc7838f0b010a10dc0fd94950ffa23749328689247a1f749308f0d0916643c1b38717052d07ee00981d103b63bd4778930d03f63a1c4f18895112e48f43f384a50e2d1f8e18580d331ce4fec74347c79e1e14dc785820900d6654c2878215043a3bdc77d82bd109a1c9cc7547c59dfa1ceccaa85350a5a3c3c78387c5042a087477b94451df51f162968f070a663c2c29a8f0f32aa004c13b87270d66651a393c1db03ba64ca359c065010a0ba4287964d13ea513c01c843901991a9e25385a11e06525c25980411e0e3c34ca08efd0e7653a22d7c171322d16b606b807689af491444694ed002a50a2252c36702c90bbe29c82e532aa0194341936511ba16bc28b8f0d0d3a3c3a158d5c3010a3c1a132c16702ca167c2d597e284475c4478641fb802606fe2c68166830b3a1c0b0c0e11dea655477e99531e123bfc08ec41d24a502e60e8945e816703fccb140138066088c78281851de6004c287851f0a321acc78540138026099478582b10d4e047477c82231e0a06fc77880b901663bd40e6817103d63a1ccb295d68167004c0598f0f05de099478582b10d4e047477c82231e0a06fc778806701720094015930d2a063a1c77e87f902c2225444b923d0fce056c8fe416184463c1408e8ef9005600940598f0f04ca3c2ca818efd261a3a1c7728683037e3bc405c80670d4e004c15882ef0ff214dc06a89e303f63c1a059c01304ca3c2c1118f05023a3be434882b10d4e06fc77880b903d607344258ef480271a9c08e8ef904463c140df8ef10172129405984d71e1e1a440098f0105f60c0477e8efb235e49747848843112e518c5a58f07231e3c0a059c0d30d4e047477c82651e16088c78281bf1de2040c059995332aa3c2477e85ad05fa0bdc0b08f0f1df6202c348996089af1a9c08e8ef9037e3bc405c810306120c0c7808efb03b20db497544a58d4e047477c82651e16061477981bf1de202e408185e11e0e021425284d71e1e0c2478081d925ad135e25281851de6099478585e11e0e172c353811d1df2088c78281bf1de202e4348801309ae3c0437283011df5129606986a704ca3c2c0df8ef1020602ccca999551e123bf42d682fd05ee05847878efb100a226c25246a7823a3be41328f0b04463c142c686a732a665541588f091dfa034c31d85ad05fa0bdc3118f0f1df61a44a69954f09491a9e1118f05037e3bc42c6811d1df20994785802500561a9c0e681d91dea3c04986863f0d523a1c7878727271a3c249978efd28a61044a73472781a6) (q (ReplayFast.packedGroup 6 0x63dc46e82ad03a64b84ba0400d823a3bc404483011d0e0e1c04480d706023a1c032811d1de23c040ec81bf24ca49cc46e87dd001a3be41b691fc801b003408e8ef11e0207641808e8700ca022406b81bf11ba1f740b08f0303f600e401f8ef7042a022406380c501860c04743801304ee1a0c01b97ff08723c1c48f8f0483f704747788f0103b20c0474380650112035c0df88dd0fba10620dfc00d1e0204747788089018a004c0418085001e3bec78381bf1dee085c8078f0302c21f7492281e531ea3be20b0c08906023a1c00984b1288e05820dfc30b023a3bc478081d90112035c1808e87045207ec77a944705623be41b681bf054a12fc78142b1811200340fd8ef5288e0c0474380831df6004400180d722de1a0c77f82891e1a1cec03b87dd0fca223444c885711a2659c18d86cd1e1e1c6cb5589d283f70c04743811d02e23bc2006c11d1de23c0404483011d0e07ec77c82b105de3c0c1bd80851e0e02240408ef3001a000c1b3811d1de20c0429c9941020210643ee8803299e16342538f0513823c2c31f857488330c0474383938b5a0222177c11d1de202241808e8705de0e1e2638efc85df0ac40428f0701063bec08e8ef101120c0474382ef06f7511c25b42ef8112035c77f82ef0fca1f9c42b88ab05123c3439d8543062e13a415d95e285df0c042588e8685630d9c08e8ef103b2022406b83011d0e019446e87dd05de0ac42588f0285df022406b83011d0e0194784944701fe3bd49c28efc8563047477881d906023a1c04480d7018a030c0098db31dfe0dec1c382b11dee00fc4fa42b1842a50ba0fdc367023a3bc478081d90112035c1808e8702e23bd4a2380fb1dfa06fc78184a71e0a149c001800f26b24e1a0dfc041096227d43ee800f248a097208ec08901ae0c047438065002617642c6811d01f63bd40df888d03f664bc2d78eff1df20e042d48f011e0a073c17895d083f7022408e80ff1e121764289851532523c120f5c62f0c3506fe08e88870fba022408e80fb1dea03fc78485d90b1a16a42d28f051e16144c0e880cb05e23bfccb68f00823b17642968efd023a3be417285d90b1a06fc3ee888d248a07ac20c825f002a123a0f5c5d90b1a06fc3ee888d1dfa047477c82e5248a004c784851309160054252825c837f004c0b28efd023a3be42ec858d06ce63b417283011d0e022428f80cb03a23bd4a23990d23fa00249b488428197022406b83011d0e01940f5841901963c2208ec01332060592065c7f900066432044c1bf1e0a0ac4044853307263c2a044c2b105de3c240df8f0500e6032c77c811d06023a1c0fd8ef103b2074c0ed81cd1e023bcc7858ef5286a02248d18efb1e1e1ccc15689190c7e4c2a2ecc01302cd14b62d48f0485630bbc78482b1037e3c14039811d01963be417283011d0e6554009860d1df617647818041096227d43ee8085001e4914783825d0a5a0d9ca1a87f71e0117663068efb01160ac40df8f0500e604740658ef905ca0c04743995500ca176493280851e0e14b406a83031e1e18ac34193648c5706fc78280cb1df212a453986871e191836158811d01963be417283011d0e6554032808324ca17661808e8705de3c243f084b11e0606fc26bc4a71e0912c6020990c85df06fcca742b1837e3c141588f0b0a2a649a158c1bf1e0a129c2d08f03324e0c047438041017a06fc782811d01963be4288990d1e0e1f74177949683f706fc7828013256d06fe00981fb017a06fa156c3670026056cc9641fb83f63c241808e87023a65540658ef905ca1064a7b4223802616340ae82ac837f088c0df822300de12c428c82b11e0d12c60fd8f09023a032c77c82e532aa07ac20cc68932ad0ac60fd8f09249e07ec784811d01963be417283011d0e6554af48f0f32ae0c0c3448efb24ba210c92288970fba123c0049386844707ec784811d01963be417283011d0e65547788eff04461a0c1588f0f32ae51fca7b891f0a3e3c1c78591a70c8210642588f010c1a468a258c36d30c220fc92286a10fba533c0029386883307ec78486410b1a46842ba85d90832071c98142b186023a1c08e80cb1df20b94caa95e884473bc408e80cb1df20b94caa82231e1e1a4429084b114e6057c8dc422383f63c2408e80cb1df20b941808e8732ae1a2448f8f072b863bec92e92450fba4e2425c8f0283f7121408e80cb1df20b941808e8732aa4cbc0fd85131e1e53dc34182231df6022c18180d500de3bc426b82b10a4f019493289f50ff249cc003815f04b9135e0ec85271e01088e0658ef906023a1c08e82e50a266554a7b8683265e3c3c24281fb0026088c780830909ae149c778934701123bcc0eb86b08a4f076c31544d781963be410780830a260c04743811d05ca6554032801324ca1fe4939858d04ba057c156422381963be410780830a260c04743811d05ca65540328013044649943fc92730b1a09741b682ad82ce3bc2111c51306023a1c08e80cb1df20b9400981d91de2088c12e8843248a1f749c3800902ce16349b4422383b23bc41b398ee8197088c1838f0f023a135c78487330a2e0bfc77d8083060a3c0417080cb00e265541808e8700260ab477b821531e63c142938f0b0d4e1a0c24e827502d23bc40ec87188a4f0c04743806500260774ca888dd0072228438b42ad807e0af410680770fba) (ReplayFast.packedGroup 6 0x1ba463353af846a090c01b539b915e52225dfc40110f621f442e890d276d2afe55f812f025a2efa7f7d01b1fde19cc8094c9f9f2661147f44c9d993a1ba464f53658de21ba49b2539599121bac648538bac9231f29c2c6e915994de6b4f8d8aa46f31143758c5285db0bc417690c49abf4de437492371abd2bf691b8c7d03ce2bf29bccd632c1a2c5259ecb3d19d94da65828be519be5b846bb536596062c8c6b996e119b94d8637b8d78a6a304640b4534b8ac218442cb4c2d8ed61d94616534598561ddc62d533bad4635026a5ccff1a95212e124884a83cb0bc40f253358a3e652a997c76f2e194ca63af9732a63b1b64b3f530d81ba5be2500c51714014b4601892d0a6175bb49b0481d83aa2072878c51921e14c26289933687270f641c947e3811a1f8a97bc0ff26954bd62fd978c95cb6254572507b81c641ea979c03b30a1127e3bf849e9fcf14947f3402f8a624b1a011c02f00454a3e3c3928e815706cc05552eb834e063a1aec6dd06b94b9e079989ca5cb0f6cbf3522587a25f0a627d225189d4b761a397eca5af145cb8752d58882535a968c01d2f91473e3b791cea58b038c4bf52c1803a4b42011c01b00454ac62f897f2a52f1d84bfa528f8eca56da945c3452e99026e04d9634a4f70f2cb9a471f8e3e0aa2937c0ef2729483602e920ca4d70b94c834407880e104c3d5526986064ea2856c2f32159495e3a795caa493050c09e95aca47317dc2a784710a0948de0f481f315a94886b21922897772eec90751f98ece1e328f8c1ed2b2147a63059522a37311ecc0d86790ea6198cc3993bb2d0546c64358372a35f1cacb93480982be20228d3c6072a452fce3998404975b09cc11343c7856a0f1a437c6df10dd2c8e5f98b231759468636f962896472fcc37a8be316464646122918f8dbe3bd28c2c75d230946362fb93b4a2db22ccb444bad8de62eb287ac59b02f2204c45f50b3825e48ba858d0b11b061c2c6c450b18e021c0c6bf4d8d9b0e363c37f8d8ca023404476a4ee1a11240740b88ee0873b0e740b250ad8a421a4492b508f8dd65d4283ec3a302993d3607d82069e93095c18582a29e7707a4787c15f12053c3636e953e9e1741ac7fb81711d913c2618282769e0f47e41b94f058a26150a781c04708b656bc04a4f0180ce01940bc47cd80d61f3277fc37b0d693bf685490b306da3fba77dc755068e0d149454acf825a04d45674ef98e3619a48eb801f02913a5e07d8e969def1b7c8c94ef588e21a02779c6c30ece49ba778c01f0062052a743c0c703fd36ce1ad94409acf1b5cb794adf95be04bc0968bb8815f03bc0574d298a1a17c4273850699f31ee4a5b44938a3e16542494cb385e264fa654c51b28852d2ec8685132a812bd60e28057038527be02e8059038d27769be89e2923f4bfc99283c0923319e433096ba849f4ee4127867e831f04440c740ab81de015c0554903825a05d496a91ee91ff0eb4c0048f98c0e4fd247bccff1acd227e0c5951728b25e523e6d8e50a421f3206dc04701b60654a1d818091334ee433e48878892139243ac141019521bec1797372772119cb91484dadde47c4b4a484ba7e221ba423c7a10a1921160f394cc903f0f740e1480d893a202e138961a90131e3c0ba88111225200e3b288031a91201e1ec93e890071d943fbc6e91a891f1e1ec824126a91f1637486f319511c9e3748cfa8e3700cc01081488e331c64097813515791c66571812d17791c5e38b8adb025a2ed238bc12f026a2aca372c08d00e20c1c65946b3811a14bc06a46b18c0a45b20dfc1bf1e9a3cec15e8f488d53153c8cd46a7a02e3ec40b78eda8d331814691462b99f2182c694461b9a5a4eac6a4460d8de23452214c3cb085117663798cb08b5f46a431445758e9e1d5c1cc45558f720f5c9e8453385d65592296c7613059135e2b093ce898f0f6c9d744bd81ce48d225bc4b930e512969e697572f691066198984b24410e4e126814706c50e1e07980a886f71d543a683968603091499342ef8a2a077446e42b180b25362156c30901a909be07384bc84470f5c21541fb8a2a037c27785cd0302207c923889f0fde134c0048094837f06fc87a82c1216106fe16182bf2159058627e93f300425b5a08ec0e926a102261e9908e802713f4057400d823a3bc41808e87096e003404480fb1dfa0b9c78082e31df60ba478782e51df202fc08e8ef100263c140b087dd325616342ca86a91e15058604480fb1dfa00341728ef932266492009c00d05ce3c041718efb05d23c3c1728ef931fa1552006c11d1de202241808e87098e00340b085151e1614e40098f0501120c0408085a113b9058608e8ef125ea0222009c11d1de20224180851304dd00360098ef9001a0474778808906023a1c0b88eff1dea0dfc20697b281970cf491b401380263bdc10580cb0fba491412e800d0112035c1808e8700ca0ab4c7b88dc8197004c77b83011d0e00fc1c94013823a3bc404480c506023a1c00981711dea511c0b087dd09623c0c065884324e6225c0df8083010a3becc4c8f06837f0c047438089023a3bc40b88ef5288e12c478180d700ca499411184a71e0a4ca4c8640cb8112047477883011d0e05c477a944702c21f742588f03037e0974156815f0196135a0dfc3011d0e001cc864161801a0c04743811d1de2022406b8065248a)))) (q (q (ReplayFast.packedGroup 6 0x27940f3864d290657a485989b90746263aa87c64d0c5a42460fa83b10b913aee06281ff290a19344f2807300e201bc03685c50b8226f4aad83a31d76271c5168a7b0ed6057c0f98fdb1d3a3f8cb4c82130c123b9275dc5c12ab626f42e280c503fe1934039807100de0e8c75d89d5146a55440af8fdb1fc61a247f486df150d3aee32689e50b82556c3b3878d122620444de83a31d76543c848894502be07cc0ba944b8246032a848c9e50b82556c3c6891311b601c403681ed2d3218e418582a50dbe1ce4a258a689d7719341d189e5018a07fc14a824904823aec0f69091289b271437c895e9d773aec49a509193ca01c4037944d07be424436286c314d154163ab858aa96307cc109548580e201cc36c86b701a2033c391546f86625bf2a25c66b14c12a4e54986f114e150163628a5ea7ef1b1c3608a7a93f31bc437989f8a7c70f749fb4a87950e1bac537524d87ca504a900c63312a3563c201494b92a21bc44a54faf92d21be45154ee192ca1be45084cb384820a82526c6f108b9276e166832c8faf038407196988c9b51bc4f280c500e601bc036802500321f5c526857d029e3a3c4ed81ff0c7e16ec32689a9146a04d47b98faf0b2a3eca326c5bb0c9a5c6c036806f003200942be814f1d1e077c0388ee08c9b01bc0368019004a15f40a785bb1d1e1914326917512162174a63898f02be37aca254a4d8fae2794039807100de01b40128019149a48044c5814f125e3a3c4ed81df24a616ec3538a0522f2242c48a885d110210041ef8395136a47bc0af83e3026240547528ff70a2632ca900c7d713793b864c1898f072a45e41ef93b0949b1f5ca378a1d137b16dc2e081f48faf2794067807100de01b4b0687d71e16541c90089bd143e29344da83f92b992936038806f072a53cc1ef95e1142526f63eb806d00de49348c39201004a583400c952f029654b4091950700e23c2c4f280cf137a404491583f929e629f434893331dc126f6038806f07be0e54526940507ca4f8c4de4a4d87be275c3b59291149a4f8e19e978ea49b4804012960d00321f5ca97814b0246180c92693e32b5e4a44a829485279a2932a42d20100de01b43eb924d004a583400c952f029651bc2e48603290a4f8cad7878d121622bc09194b12ad2404490f986eaa0b56bc3c6890b115e5e5ca9754858fae5834a37924d0b9254bca9687610c854f8e3019201004a583400c87d72a5e052c091950700de01c40368f0b01a20e5492b950529e61d8c99293cd25223b843488a3ea49b180c926807300e201bc92b93e2a49b01b43eb89e500de16ecaad81f31d724804a978123277e18e40728fdf03b61634a83851f00e23c2c06783f920220bc41b69853125a1e3c926890b115e5aa2293c2e50a4d4806a37821b2402092453752018de22a3a3ebd46f018a081c3eb92010b7628d2900d46f2c1a1f5c50e98010246077c4f2807100de56ec0af89d5072a0f7ca429200ab77077c9d9c1752b76203a3ebc7d706ce03140ff9801034e033c1fc95c88faf031410385bb3002048c0ef960d13ca01c403793b32b5e26e44da87d70f195836062960d0b82081ab06d46f13ca0344037806d2a5e541c2db85c1028a556c0f98fdf2c1a28d42ca8629230d5836037955b03e63f7c036950700e23c2caf4960d27670e54a8283df0ec64ecab06d5af0f1a244c46d89b9127a165491455e986da51323ebc7d7243d57863488a7886bf05141ed98730eae0d7aaa5c06f00da552aaebc76b2c8957361f29010aa4316fcae6546faa42279406780c500e201bc03683f90b8e16fcaad836f28de081c0f98f0b20220db47ef49eb87be01c4037988e93cb27944f555d18b7e0ec4ae6c5c703e9279637489e4ab97017cbb655b7877e1d624bac6eb0df225d2ad7c7690ed626e2ad2c1ef2d32038c0bd558788f617ecac3559780660094a10932126a9560e27788f097ab2f540cb81951f1d2f5600681931e6d2f3e3d181c2978b2f545e28bceaaef1e7c3d3842eaacb13d40238433052e628422e4f2780fe0214793554f8bba14bcbfd40b98c5e02e2aa4c521092155061e783c0985b1da46165523a2e6162a931d5eb304535ce3748d72a06f01ac2909262a05b40dc816851b206140de28f8519206d060e40b8182aa271d64a7bc5790aee00daa60d4c1162153b628b87330a8953a636e96f2a9bb3544688860b1af10e3e1c782a0a9430f64a5054dbaa223572a6bc53109c1534e2bc8120a99f022caf052b981024ae2921c08124854b4e10599068173144407480b925a546ce17280e323664aea95ac0e3256a4e225efc0d92bd12f165ef86111789530eb9d8d54a6871d7c9a1517d87960f02863d17522fa5a526c3cd871b1e1b046bd4b81afbe60825bccf3f21960afc8634b7196f22e043608b70a927146489b548f88c64ac2858c08305c649926c6d0b11b1950861d19420a8c71d5c2b6856f046e131a95ed2bd2c5d517e3a887550d692a7e54f8cb70df62dc254fc6f9153d2df65be9776a8b35a846a14f079e0e1002a27c44d23411cfe202969910f61cfca8954478c7213dc41a544588662d2aa21cc170de2306aa1fd4c319d950ee57b86e915f150e63de883104614fee56b812d174132e637986f119714fd637493f18dda2eba9f4c6e916454f46c6d8ae7025a2f029e7c2292aa54eee052919aa76f) (q (ReplayFast.packedGroup 6 0x8be326948504c20ce44f280c500e601c4036822f143a048c09a8133025226a41d189d504b60cdc103844f02de3afc75a86890a4e6112227c93300e601c4037806d00c63f6c74e8fe304b21a247f4829b0dbe130c25f907b14de3f842289430866f2794326948504c20ce41178a1d026604a409a89a90746275412d8775126601cc038806f00da018c2dd8a350ab6057c2278ffd1fb63a7c24392531ffe0394a18865b066e613a227c64d290a098419c8a1d045e04d44d483a313aa16ec51a815f0ab618b44f281330252096c3ba893300e601bc03182590fae3f8c87a859b24a618fc45c902f206222bc072851529d650c422791c08faf1934a42826106722874117813513520e8c4ea825902be2794099812904b6048c499806f00c6121c34487c10fbe1f5cc869387120a3fa4929903a920b0a6c261900c8faf01bc0368eaf0a4f0a54065425b926601cc038806f00da018c0b9816d03e607bc0f08ea91d3e556c12c825b0b765f0451a4339aba21932130d5d114f508be32695d1045e077ca42864d13ca01cc038806f00da009400c81f32ab616ec51a826102e2057c4ea83a3029e60cc7458e9314161a443448e9b1d320a6c4d8933307fa3a42130ca1d13ca08bc0f9955b0b7628d42ad8773024a521432680d1019e01bc012801904c222b48bd88b70b322a3c54b87250c221c0ca2a8a4b1efa0f7c0a7835730b909862dd921f146908be117955b0b76171c50e8a3504c227540af93b284c308bcaad82610c7e193492985bb0b8e28d450e948500e601c401280190746053c4d48339101e05d40bd815d02b2149c7cf85951f45149e49980d1019e01cc2938fbf1f82039428a87d71f8663743928fc48faf24cc03986df097e0a545378fbb1f2e114492c4527890e1a247e7859505363eac0719259052a3e6a19cc8af29f50986117955b0b8e28742dd8a350ab624cc326807300e2009400c833913aa0e8c0a78f811f161a2413043398ee61934039807100de01b4031802502be3f6c74e8fe31ed605d412c84870d1e1a246d9880f1fd23f64480829b098600fc19c907b286108be092864d018a009400c862d040e149c2df8a1d045e18e446b88af2912292ca8b83d1031636cc0a7835726aa4ffa293d0910c9908be062862d040e1934039807100da009400c858d0a4e41bc7c08eb51b66053c82e834d007e64345a587df002a1f54117853f8df208ca293c5bf12660314316820713ca1934039806f00da009400c85271d7e3f8c7c58db3029e418c1a683a3007e2754c86825b02b60db43ef993f0faa1454afb82c52401149e2df8933018a18b4103864d00da009400c85130d221a241308db3029e0e8c4ea825b0a4e14fc8338ec5007e64fa29fc5130b7e24cc2c680c50c5a081c092864d00da018c14d86df14de2a3c37b853f13fe1fe49f195631d6d149e2df89d5018a081ca4280d1019e01bc0ad84578e423faa130c1250c9a3e4c14d86df052a3e0c53795630dee4f8c4ff4125a90a2794062807300e201b4012801903fe04942c685bf0b6e16ec0a5955b0fae07b41308a7b143a04bc7448f811f161a247c986df098612fc5378f8f1f12114422b8b4a84c304942dd955b0fae27940f685b7290a018c13085270ece5a643c6890b1226245441188db11024e9490586390802145407582e703ba1ce43dfd2350df64b2a293c12f1425098609285bb2ab61f5c4f281ed004a00642db814b0b1a03140ff807300e201bc0368f6b1d123e047c58527277e482c31c851f01ca241477287bf271e5a643b58260920b07b43b386890f1a5334485890510465872293c0c503fe01cc09285bb2ab627943eb81ed004a00642db814b1f1601c47c0806f1ed6149ca42864d14261a241d1884506da26d2293c1250b76556c4f287d703da16dc2df94850c9a01c403794bb076a08142938a1313161d9cc149539177d149e06281ff00e604942dd955b13ca1f5c0f68025003216dc0a594bb1f1601c47c0806d1d1201bc7b594852dc24efc4cf892b241618e43b381db0a3e039429396988faf04942db85bf128225543eb89392976520a3ebc1250b7e25542db864d0b76556ca42894d0ece27940f997390f1a244c46d86390a2a242449480250032052c2c680c503fe01cc0388063074624f43eb815b12ae05bc0728f811f16096c3fc4957927a45ec06281ff13ca01cc038806d1d7e3ad4348969512ad1f5e32680c503fe01cc038806f2aa1049632681250fae57444aa47d7824a2514a42894d004a006475d814b018a07fc326807300e201bc8bc89092a1e52ec3eb83a3127a057caa8cfdb1fc61a2406582951fd1543e092894522f2242c4578ebb243e25023ebc9e503c207bc4a0855b0ee624a4326807300e201bc0368063026604a4a5d817302da0e8c7548e9f127a1224243955704b61f0a092cebb018a07fc01280190296543caad85c713ca5214326807300e201bc03681e72aa2284c4978a1d140a1d9cab48fdb1d3a3f8c7b586890fae121c0928fe924b20a547ec556993ca45e44898811290a284c3b3892f004a00640a580c503fe1934039807100da057c0ac89b50746262ca5d96bf2b4a3a247c08f8b090e4962aa8c9e503ce3aec06281ff004a00640a5950f2ab6171ca42864d00e601c4037812f1ed63e047c5955114f61a247c9829b098658045475551825e) (ReplayFast.packedGroup 6 0x7bc0fd816f02523e048398e032a5a097631e87aa825318b40c880d100e200a431f90eb1f46069c0d9904b1e82074c085803b25e653ac3ee84e909de205409490e884b7172c26f41fb80e201b475a863f1d9d07be001800f024a17e42e085bb0c5a08bca42864d00e201b40ed8595145a28143b3878d121622bc0bb816f026a3ad46ce898f084248720bbd4890c2e233c93093370916157c2c141398c5a0644068807300e201b401490e11d9641bc0b7863f1f3e438c0d381b303b6412479f810b00764bcc0fd94eb0fba437c27488150253137c084c5cb0301003e039807100da003c08485130a2a3b2c87181710c7e41ba084c07300e201b476690e102e2147c838863f21d5003e039807124a618ec007817120de147c839400f80e601c40368ecf0a3e3b2a001c9e500e601c403780031ffa04240f9955b001e147c28990010c763ffa007c07100de01b40018e9f0c9a279408481ef004a07ccaad85c102e63dbc6d98fed007e01dc3f388ab0fba2234117800f0ece1e3448588af02524dbc7ff41298b8201cc038806f1ffa130c25c90031ff61b1499b921f14310426117800f0ece1e34489881100e201bc03680031d3e01cc7fe80c51fb605d41039253007a18b419b8ffe801f01c4037806d00063a7c0398ffd290a03140318a73001e04e47ed890b1226081c929863f115e20442dd85c11ffe40040ba8a2d14260394289858f007a04a49c79431086615fa007d48500e201bc03680031d3e01cc7fe89e5045e1934012801903e607bc0f081732ab63dbc2dd85c11b66053c5168a131fda0e8c8bc87690ab600fc4e38909252201dc43388b70fba0dc42cc88cd07ca60da001c9e5045e52140018109001e07ccaad85bb0b8228b450991790ed2156c48488b72b72147c2cc400f821202dc05f800f290a000c11787870c9a04e4489881102ea048c01e80770fba49141318367076a032c120824912e61be452f4139a90a08bc062806f004a00648bc9175145a271c2db85bb3092284c103814f133e04d47b54109801e000c117864d018a01cc03781090272081c7f18ee51fba0a347ec820b02ee45e48ba925e82ef4a844f241398006003c084948513ca08bc2dd85c1145a284c8bc8769121222dcadc8ee52d3104264f2822f290a07cc0f781e12ab61fd42dd82f105ca28b43e99178801f000c4f2822f290a01cc037806d1d5204240f9955b0b7617045168a1322f21da42ad89151212204c45b81770b32048c28f800e821308bca4280c500de01b40bc8e9d1026081c48a85bb22f228b2007c06f00da01cc7548003024a279406780c503be07cc0f781e12ab6525429982f105ca3a847538ea3076e276c9c14003a90a0344067807300de01b40018ea90d221c94758400393ca04240f9955b0b8207840f7864d045e1d9c3c6890b11c201cc037802502e6000c007803f008204e47ba8db31fe104e62dd806f0d1e1a242898489027219d412d8969048a28aa007d55b0b8216ec1178125032201dc3ef87e70fd61f54455935d001e0974130851f091258b451b42618c9a01cc037802500323dd46d9814f1fe20d34a2d425daab616ec062807300de006415d80ad09d2153c09c902f0dea151a09cc4890dea28c2007c07300de3c5c34485131e3a130c78d4003aab61704326822f13ca1d9c3c6891511021e1c092819100e601bc01280190006003c03b87df0fce1fac3ea88ab02720974130800d1e2e053c344834d1e3a57dc26186f50a8a3c6a130c07f24ea27d417883fe84bb04940c8807300de3fc478986890126096c37a8544827319342e0800f00ee1f7c3f581250322279403780251b660034146807f01263dc418689f4801f19340378025007e00ec0068db31e25000eaad85c1045e27943b3878d122a220448588af11c204e43478689001e000c003803f008219d4130822f0f0e1934037806324ca1fe4939825d06ce0ed4c1e8a110ab6160a007d55b0b8204e434885bb045e27943b3878d121222dc03b87dd248a233417589f5001e24bc49893c304ba156c86386190b310bae11789e50ece1e3448a888104c30bc417283fe84b73fcc2618ff48273049432680cf018a01cc03780251eea36cc0d58ff11fa600fc04089f505ca0bac80589db200d042611787670f1a244c40880c500e601bc0ba8179007a04247f1820724a618fc316902f2062039428a82608213193411789e50ece1e34489881102ea05e401e8915110204940c880c500e601bc036802900321a4434786890272096c1039253084218b4084903b09960394289990d29d61f7c3f384e90fd622ac2418545310a56340498f1c82130314326822f0ece1e34489881102f205d401e86910d1e096c103863f24a62424485812500de018c25f8339207240a428f843305364034172938701c61f7444692b9266e3f542c781a92aae240478d810900fe1ef219cc0c5045e1d9c3c68913102205e40ba803d0d22096c103862d066f03942898261b21a53ac3f388ab3135096ea4280d1019e01bc22b4139807a048c117878d121204940c880c500de15f42e089bd040e0d347f484c3097e3f94c39990d0ab21f7c3e78801021204e2117c125290a19344f280c500e601c40378261067208bc2e085b7137a17f40a2955b040e28d41ed83a32dca07cc4ea817d02be2fd47ed8fe314961a242b5983b1fd1))) (q (ReplayFast.packedGroup 6 0x984001807100de60fc19c807100da61c4152824530d90ce60018339074e272a19cc07100da006401382a905421b7c12a42eb85d651ac508426184ba09844de8eef066f1dac3c6890b10ba531a175d6f10de225ea130c25d00e201b436f891c84bb2a1c039807100da1b7c26582a508e209144ff86fb1301088e1ef82228267610c09942338ed6275a117c12504924782108c7b907ae499a0bbd50506c505760a284c70eae61ca0acc1e9127904e6039806f2ad904ce001807100de0e8492b9296825305c40b68d92824b000c038806d064a32ca082c14530e5003e2f793ea800708bc09294850c9a033c00181050b76170409c890b115e04a40ef816d001e2814a448a2302660f6c1d1833d07f25e3a099c0250032053ca8b400f800604a40b8816d020a1704007822f290a1934039806d004a00640af8133142626d41d1814f1d2660ccb168a1e826708bca4281050b7604e448588af000604a40b6921e82531934a42822f020a16ec09c89131022242c42e85c1000604a40af8133136a0e8c4c58159026205ec01f835482b3003c4f2864d290a08bc08285bb0272245444085c10266000c094815f136a0e8c4c584011216217410881e5248a1f7442188ab107e21cc41d840505ca24bc509815902ba1da448488b71222238c316807300da018c9c387c10ac6121c32c8ebf0b2e494c77483f101d6145491986930a8904ce001812902b2057c11787690c9a521408285bb0272242c4578909024a17e4007807300da018c2ad921f02de04cc119876107b605dc12e955703ca20ec13087c1090e3afc21087aa84c30e8c496425da90a04142dd89e5045e4ec409c423393ca08bca4281050b7604e448a8881080208bc0079485020a16ec09c8909121622bc094800302be487c09a892b133e04cc2ad815902ba1da445b806307be0bc411989932aae079441d883f0f8221cc243934b07e108ce326822f0f0e0ed409281fb87a25572094d485045e279408285bb0272242c42e85c1024a28b450281290ece263c09a969706a22efc511832f07be61720f0d2450fba4e1a0bbca2d0746542209cc78d22f21d9c5164105801e000c4f2822f290a0314aad820703e6041429c81390b6e05dc091863911b24efc48691f9142505de0fd863911b224343c7920f0d1229f209cc10513ca556c0f980c5040e000c1178787024a03442e481f502ee12dc09481fb0ad604e2082c9e52ab607cc0628207000608bc3c38125020a07d40bb812922f2244c46d81fb0b2a078431b41fb80e601b4a9d8ebe83c308bcaad89e503e604140fa81250f0e05dc0949179122a2204001815d07b617242fe96e5018a081c00780d100da144c2ca8a0b0c46177c202858b310612fcc2f98451f2504a60078003045e19344f283a32bd226e2082c10513ca556c0f980c5040e003c1178125290a01cc03685b702523afc75e84bf1d8a1a2450991e3026a267cc2489c70ed648b4b9c8a3f0c064f2a094c58d020a2794aad81f3018a081c001812503220344039816f03c204a441887d5111a20543ef92f303f63e3c84d90931e6e278c0d590a3208a538c0e98109821604220fdc5b70b1a19340398025321a002401f81ef1f1636cc83141ef8a26122a0f0c00302de16dc2c689e52ab607cc0628207001e08bc039806d00c6009400c834d029e2efc39f94831f163e3c0ec82f1310624bc28987f88253000c0b785b70b1a2794aad81f3018a081c007864d004a07840948015000e082c5a58f8f1b664192094c00f2ab6031410389e503e604142db800302de07843268025025207ec6d98f8f1f12144c25f81ef0d123e4a0fdd0650a2607bc8308689097e419a0f7c5b70b1a08bca42925f2bae284a094c129001d07863268073004a3e2c6d99063041604a601f853f2bed04164f2955b03e60314103800f000608bc3c381250c9a01cc0368025089a132c35f878f122a22040828ebf213605bc2588f8b0fba05dc92285b71b66418c10581e5080104164f2822f00da01cc22684cb0d7e1e3c48a88811226236c408955b03e60314103800f00061e1c09281291d8205ec091810503c24c2444986a1241254544e041e181a201b42c685950b923b0ca859872825310cc22689e52ab607cc0628207000608bc3c3812501a205bc02081290b9205dcc398f8f0ad62d2c09cc6230b2a282a094c04108662794117806d00e6113426586bf0f1e244c46d955b03e616345a58638801f000c1178787024a2794062807300e201b4007955b040e07cc8378eb502de3e040949071027241b40208433169616340bbc5c9028a07d209cc0c5040e01c40368eb500e641bc11787870c9a009425f85891a5e41d42e48db3069a163482e803f32220de45a587df0d8600543ea823282530314103807100e641bcaad822f0a7212e483681290fba223409c8767279104e6ae39335042504a6062820700e212e4836806d1d6a049406880cf25e64e2479790690aae3f9cbe5832c801f000c117948500e601c42dd800f0986494c31d812902e241bc0f79072825301cc038806d1d963b44767859530b628b2007c003001e17042dd862d045e52144f2807300e201b4094816d03c205c476581390b2a28b45028a3122da05da09cc06d00e2000c09481710b8205b4745952d2afa04942fc825d1d9d04a6001800f024a17e42e080710272) (q (ReplayFast.packedGroup 6 0x10741d3828d029e01cc99f85ff0d02097420b806f01820db470181711b3903060018063004e1074205801902b200941d6814f00da0a6c039933f012217fc20b8e091ba605cc6d1406f80de01b46f18dc702e63652039c06d00e6018c013829b099600640ac802500060eb40a78091064a03142a780ad3025009e0318003064a033c039807100de01b401381f504360a4406090151fee3a9480d901308661a2402082b9200a49744219245112e1f7424680b700ed0306039806d00c607d410d82910006212c06880cf00e2030476f8ed71db23b24344843302ae097485694f32b01055e03680711d9201cc76c80910322057c1b6815702b6123c76a888f112a205c91e925d1da60ef40bf8eb2818301b403181f500061d84048807100de05bc0608f0b045e3e72060c00303ea212c036806304360a440b880c104ba057c3b0809100de0db4130855520224cfc175c42329bd098603181f504360a443b08003064a031400c84110826552ca83908708661a2424788970fce4bcca708f308183018c148800300e201bcb5894f308222a1c060908684bb018c0018325289908ce0209444845f104421181b683eb07d436f806305221afc00c8159004a053c001832500e201bca978411072a08bc87782330f12242c42e825d133605640318003064a0cc4175425d93062714115895e845f01bc038800300c600640ac8025029e54bc20883951dfa61b20fac01902b200940a7809100c6000c192807100da009c15382552a5e108c0fe838282b302440ac81f506be26f20fac003075a26f20acc0910bfa1d7c0018063082e11bc4de806300060c9400c80c5015a02442fe83d701a201cc038806f00da0514044836527ae0724c0982912b9e1044aad94670d4e26cc80f8063052201c403780c1311d02460018159075a0244012801903ea16dc0a5415982b21bd43778a8083eb0314a9785bb04010566048806300060c944c0895b126a04b42db948312c902460318003064a01c40378025003205640fa814901220974a978411072a56bc13086f512be08bc4b44261812201bc12e80710006018c00c802502b20524a978411072a56bc0fa8a31045e274212ec09100060e9cad7806302b207d419289cb045e2514c31898e845f08bc49c84190b822502117d179121622bcc31949b137a262a048c019004a05640a481f5018a018c0018325015201bc4c08955146a26a4096800d012227fc2fb822f04ba0a6c1d38ef513aa43bc7b6425d80c6000c038806f2a5e077c20883951e1e2752117c06300060c9400c8027051a0954a97875d26c50566031800300e601c403783d3075a056404493dd06ca4f5c14895cf045e2a3c51a89d514de54bc0af93f7082227ac812422f80c6000c1d683d302b20d94148807100e64f5cae793dd01120304a978411224627acc36415980060eb403180d1019e056484e903f29e60a443928a87018245140ac800300e201bcb5883ad00c640fc148841129e6030400c80c500c6000c19280a900da0974a838f55045e3b7a12ec07100de01b4785422f85e62f7a0acc0250032052c2be8003075a03140318325015201cc037806d02b226044aa8a3513aa057c80a8ea51e2a00ec97980910fbe27fc419846f2026088e219845a82b356bc0018063064a1e34489881111b605644e5420588665d1a0acc0250032052c2e080250032052c0918003075a03140318325015201bcaad82012a0e1624425954b0866252c0f48fdf1e6205ec31c815f00762d2a060c24902b20304a0281598d861b1c53b40c1849229a2031c22f00e201b41548003074e05644ea822f00da01c41528229018226a4031853900e601bc4de8a1d026a0d4c43188b311b6522452582232ab608140fa857116ce18c2111c5bb29f628d20acc003074e08bc0368071054a030403189bd02b21ee432585bb2b5e1e34484886704ba262c50289b50662618c8f68223128109762dd95af018226f412e878d121622bca5d8581243e1d04a4e898e84bb018c2a78003018208a41eb86430eba2914b66899a82b312e44de822900060e9c29c80d1018a556c10281f50aae098400c8025029e01cc037802704ba0ce431c860303be55cc2d986790ab20954a0c94bb28f2056219cc25d0c6109864c596cd1369097646b88d9115e24343c6873d0ed6260cb9289b4845f130c03140c180c6130c09c406380c604e406080630dbe330400185f727b1030603180c1097e04e6001807100da0eb415440c1818201b4001806307a603140388019075a049442582a106be0804054842f0f4214344fc822e8183018c00185c901820eb4092884b1dc1030612e806d00e6132c35f8063309208cc3c4890922f6556c00180c10ab2157409c91c503be0eb442586d9084a0f7c6278a928273000c30183ad0272000c012801927ae052c9e68003024a212c4b686f9147908ce3b587670db2271a060d8490d7e000c060890b115e160409188fe81831e24946823280c70974001807300da009400c826106720e9c4c1876b0f1a242c4848913115e45ec45b88db137a262c0a783712ab608142e48063089a615c26540638ed624ac00183fb00e601bc03680630afe15642d989ab0c0647fc3d786330c620fb49ab80c113610dc600187b90ed626f42dd898b131e156ca4d815f12725e842cc433980e201b4c2b82a884c3) (ReplayFast.packedGroup 6 0x4e4123892d1182170463248c184e21e044988247125a338c65c846f0a9e54cc460492d848e51fc09c8157125a2e74aee8c6a925b055c1388781125a24c648b83df125d245e1a189172edd24b6b8d8be882730e9c2aa821105f60cac06a8139093657640a0880a922f55341cf4247848e203648b8d50848f247412341898312534a0abc78107b60ceca3f86bf2842565c1d1935504e2055c1cd849f02cd110e3af856b251661cc23b846f08ca4b4401b4247848e2f944068247088634441a189032ede35e41ef96b2920705f40c58a511a692036b8d85b719bd123e1ef81fa848f110c12383db0d8a51fca1087c726aa055cbc18898819b1afc138849f0f0251fc98e8903093a20343aa866706f661dc964852b2ca2033403c82a7091e132a0bcd179122620443b4978304e251fc35f81f32d320c2c152807500f205e41af8155312124963748d74921b09c41ca87812f9a1afcc62849d02cd1cfebbd8b3a848f110c12383f303f61b144948d6f1a621d9430387db0e5e471a123c4430d8a091c64089311add091e22182470f0e1eec138844306861cfc5f4890d07be5dbcc48954d263a537c65c490d83e62efc200813510fa338c48691790b6e345239fc27108860d0c39f83df2ede6244aa6931d29be330239fc1f31259091e13883431912091c39f890907be07ecbb7989118e605f4aa68925282924c60f986c50eca483c497969912260f7c39d88db03f6467c698492fa41e24544408a790e620ffa496ca79241e1cc4a9849258dfa203239fcc89124a3224b598c6a8887110c6a886c51a9a24a4031873e92530fcc1d396e68e7f2f5c63c8afb025a079c39b873e888724742218b05125235ac3b3834317ca24b41d38c8503da04b4b4c878d177e5afc162890b07be2dbc41196fb29dd24b62218b0517ca24b4b74817d1af204b40f495ff241d24b62218b0512522f9444f8d6b0ece32140f68203025a5a643c68f85177e5afc489858905ce0b14408907f256a05ea495c2e705dd24a64948be500c70e8c031492984e20d0c49483a7190a07b4096873f177e0f7cc48815502ea203c409882310ba237c0d28333288e0d52494d6e707be0fcc6428d79177647ca221c4430d8a2c0449483a715a607cc39a87372b2124a6b7383df16125acc5758925901a1bf453c444388860fcc1d396e71249110e37487350e6e47c46414247a41e3222031c21b048e1f1c1e68761068651fc35f878104e20e6c96080630a4e110cc0849258dd256fa48ec7c709b1245e3748d4e846f0cec0448237021e0e6a488c32509b1241696e97f8920709c4bb348ff8e6a1ca4b3548e18c161f6a460c6f516e508de11b903e913f2c1466f96e117c9226637a8b6a912b0cf41d6940891271cdc394847c90e74f8c18597a68c9b5bb4326486f87ba029c2ff81c49097057c492483f875a5282418c1e71205175646085d48ad3057c80d44c78ad2131a126c1e72b1908ee39b969882ef0f642c581770ade15b4126823b006d200618f832701a91fe6072897e8feb03240ff47d785c643123e9d4192dee4f8a3dec26b29e901ce1ee80728e7b5534b7246b3a6fe5b92001c0032a451a8600194ce8d27000ca89468f800653da33ac00324c5196e001920c8c9b000ca31464980064eba31bc00324f5177e0018b808b37000c924458f800646e22a6c0031131152e0018efa849f000c127453f80061aca293c0032b59131e0019790896f000c927448f800650ba233c003201d02ce00180b2855b000c156445780061922228c0032fe1113e00198c08843000c9dc40b1800602c2194c0030651105e001982a8827000ca81440b800621ba1f8c00324490ede00192e48743000cbff438380065efa1b8c0032fb90dbe001854a86cb000cbed435f80065f7a19cc003237d08de001823685d7000cb8b42dd80064f1a130c00308cd09760019452845f000ca1a41f58006245a0adc00327310566001938c82af000c99041418006468a06ac00301a904e6001854c806f000c01b4133800645ca092d56f29f50346aa68398819f329c46c8769273d03161c0816a818308a4b1e4091864a4f8a039c0a705b901c6078832c80df0f449f3406d86960cf40a4406380065ea2014d2030c71009e15a85ff014e009c21e84470a15009e00183d1244a00dc1de980c804b000c0a097e480335fac0b340038006009c1d98019004e548401385bf024a0d747d74019803217140134019804e54842c68003004e1edc3ad802500320f4c014836f0c06018c217952f0296296c2f994df113e5792031d55b004e0dbc3058063004e54f44eb4063804e556c1b7860b0b1a057c013836f00064e8406880cf14fa1b841ae813914aa1c9453884110d8227ac7fc40298b8e009e00c815900060094037814f075a02440318325004e15544ba8070804f0244013801902b200a403684830bfe01bcaaf8063080e000a038c00300320564012806f029e0eb40368a1114de048c013844d0b92161409988b328ee2712036c00300320564012806f029e0eb4038806d04921b7c153406f800602440318325018a006403780ad3026027a037c07300de000c04880630bfe105a039d52f0006018c0378027064a01cc23882b680e7000c0488063004e0564014801905d6120a037c75d14c1009e0ac80030122018c038806d004a006401383ad0536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ac031842f0d8a257c23a91a111322502217c0630256257c23a91a10d7e5eec15b8ef5085e561a0bcc5fd0d7e561c340813d02f1257e2db812a92b7468415b48e1827a102a095c8e100c61afc09582490f8e255e77a82b68257018c0958b23129a11c49f8494d96464684497c6ef164904ae09588e1929a1b1449c86c500c646444a0449f8dd2345a095d71b129a1c741a6849f19ce33cc50b8a1b19da5974666917911c2242466c8a790fb624bc1ef860319aa255c634812b03f62b8a4abc3a70aaa053438c8fac92ab3bd4663494d893e018c44cc75d28fe1afc3c0865f04e2564ca80853523be22624a5c5f90f72473249ec6e919c9127e031849f049224f459186e922e1251636289418dd21bd45ba493d80c6127c1228935ae362d4a24fc063093e1afc77a89350d8a24e637486f3197524d603186bf1dea24d43e382b6926b018c35f8ef5126a1efc5d7493580c61afc77a971b287d127e3ae86bf0cbe09c424f97d9126908e61258239006d24d6a3f86bf264e5cdc125803692630454697491d8d7e1a02331c6610cc604fa48bcd7d0dde2dda486c0c701a6155a44cc78125920064c4841798d7e606c3ae947f0cf21d4c3a681788f7f1bb4591461595321bbc55d459788d619e216ec68108d60b72243c6051ab50fa68eb97d087cf1bbc5b543338df21bac5ba412b83ce45e448a888108020fa41f389131022242445b890b10ba1d9c0969829025605ecad296bf06661d0401f943113ea121c30a85968e7f1e3448a88811226236c0f992290c725a64200851501d6077417387be8c130f7c9ea45ed8bda1eaa2c1c60b238d1296a618d2688e712e42c542758f020e5c1cc82752971110e3af856b0eb1107e22691c087475344265431387ee0352123c4e508e60294b5d413f828e04fa11bd01702e23b6a05dc3432baa034405d42138b52573a0bcc65b0b15055e03084ca819b423c39f4063819a091c03186c30d8e055c2db8ce682af1b1c361971b0c11033603182470d8e16dc0668313027103361d180cc82731bac6764063848e1b0c36380630c12091c36380630d8605e468c848f0b82339a031c2470d8e04e449881790b8204e403182470d8e24742cd413980c6091c36397bb0885018e138878102f2091c363947f00c60e9c09c821302ae2af4bc18236827304e4578421380c6091c3638179094a055ea3f813880c705e412386c700c62bc4363815717965eec10985c11999084e09a878d2d7e4a0448586730e82107a031c179048e1b1c109858300c62af22c1c6c7094b123c2e08ae28427084c0ab8be2842705e4123815704e21704363821318d2123e2ad81350ed245e448588af091d084e3c09179122a220410988990801084e3638781042645e448485f903be33cc1a183d1122e54dc1ef8cd52456062c30197c517b5123e2c196be842745e448588af094905e612386c70d8605e468c87690426110c3044213848e1b0c3638179161a091c36186c702f234646ac848f191a361430583a72d660f7c10986f903be588c5bb448f848e1b0c36381f322f2244c46d8ca71a7a2454440848f23f5202e17e80d48c135edc3e386f916ed110e096880a82f3091c36381790886341c49487690d8e31fc8bc81e712262454b4c8811110210041ef82e7121a0e8c5ee812d2d7e05ec116822b2575110e1238609088524c65e587c70df22d62221c6c7088518264948179048e1b1c304891d03d2084c3058bfa8c131da40c886c7069a18249fd880b8ce25afa304c76903da45e4b4c82131226245430488db110218e48f982e70df21bdc4f8459ba1662ef2252c66f238105e64948179048e1b1c2528aff15e22b5c30594b0894b055c1388781094a166c37e89308b3709c43c0947f0d7e202c35a87530b36129cc3944a5848e1b1c907891311b612945d08bdd1796182c90444a5848e1b1c3c086bf12621bf435a8753094a5c6c66c45838ce6160a252c917094a0f7c9d5922a926329e444cc3df122d05e612386c702f2581a217c2292e7905e6494842f048e1b1c0bc44438dd634720bcc75f2f061e04a3f8d651a4632548bc81f31226245446d8881194e47ec6a483df0ad6110c0bc813d0cb510be12386c702ae33cc189d71b17c5091e18985bb048d0c4e2178d1106262264123492f8c221da48bd88b72a6a1a149a54899960a42cc44c413f827e00da217c6c5125e35bc362892f06262c0412386c51a1a483c48588af293610ba11dc1e7047510a61f98428925f24a449782470626018c2e08bc71262332a499c6110ac20e5c1cd83df02aa4a22498c57d069a52f4a4148c18f022302497c2710f020c4c1238063126217045db8c65297a2b7467181e722f251b44978913065e0f7c408839f02aa05d2498c57d297a48ba460c2fb05fa3bfa44cc5c119bd10be2e08cda86272304123928f062634446b58d79085e34d430891790fb6242434288b7269510be8bc890b115e10bc5f2942107464854091921f19bd10be6bc971b19be15ac4994313a51e1b146868d6f06260f5c3dc81fd074e10bc192889886271b145398c81126234c4308917924561f6c4858909122a0f7c1f383e9118622dc44083432ede4d2c0be85d7062610dc81b49318d8a3204247892e918323044984933a79a07ec30198689263055c5f282470b825c6c66f492d8dd23372460c24728fe) (ReplayFast.packedGroup 6 0x47b41bb820b05e2097c41d87c10cba158c3e7444b8dd22f8c19b8cdc8477199424b84630aee112a048c42f02ee1b1c11d86e90122320c4498d74847710bc0bb876b0d8e1ba4581823b107e320a217c1770d8a1afc095c12b2d0e554c12282b6825704ac8c8842e87a7136466080a70ed61e34b66973f122a08a409188812c7a1f4cb0943418482136219fc7a305ad094e3768c6082f335e43618d8482ef018c0bc923702f20d041e9833f0bfa05dc2db8be3198213644e3955907ba029c6888d510246240c0e3417782f20f4c19f85fd28fe051466084d908de05da0bcc3d3067e018c0bc94cb28fe0f4c19f847502ba05e435f8899047f5564b668123045261cc3a9867c82bb05140ae987304a608fa1a0c5c1067f0cfc49c833f00c60d04304923686830cfc03192370ed60f4c19f834122ea242c48a88af110221cc048ccc109b20904048487399821364b0982410fa64f8c091830b0b0a5a6433781f31aa10d0619f89390b760d0230fcd711ad635e4247c70b218d0d061a0833f091e182619b8be2891f018c5c98c45091e30a21a0c33f00c648dc1e9833f0c3e153ca3f9175121245ec1a0891511021364b09824110e64de21a0c3ad0aaa0d0430495d88c3f0cfc660434187b617e41d681fd04221554aec82fb0656180c06a861f1a922fdc691433f86821afc19f8ef52e3645c21a0c0630d7e306c4f28bbd2d9a08a41a049e58d7e0ede12483419dea245a19fc33f123906c62fc87ab036206f40b58120867f0f4ca3f86bf04c25df41db42618eaa0cfc1a082612d15256e0af93da85a70b4ca0f491dae3622621e9c3d3026e1afc1248ef512b62474a60495b80c6532a48ec3d3026e09244ad84751239256e1e986bf1dea45d448588af12b6245c226921a87a7581c1e985c100c648dc3b589e5142258146ae4a118f1a244c408890b104607a4780961313ff4e9439f49eb9a221b0c68c49e5826e20fe44a84d887a7279409b83ad07a61364120883f2c7a015c99c49e5826e018c26c83d904822746b09960703ce48dc3b5859b025e24e6b018cec8b371e34b4c890b0616208cb7f82de826f24e459186e9127204dc2e08abd0b3616ec5e5493d93a21b14c3d4939826e170449c4227856a089a3dec7bd026524e649c89e50d8a5c6c49e49e592725c6c67386c319be2d4c8c88916933f32ac3768d40927325044f5813700c616ec4e38583988a337c20c8d10826f267c09b86c50b0628444f289ff127128464f29663133d27964cf81370b6e1b1c3748d4f0d8e1ba439a872913c9272e2f8850d0a0a029405084db1395267e09b899f27d1272e1c18456933f04dc362899f0dd2272a4cfca11026e1b1cb43899e942304dc36289731271272e67296e1161525ce6608301056d04de2c189cb026e25cc4ffc4750d7e16dc2fd968723921434a4b84cb23221f424b9c9cb026e11d44ad413793961afc09b897322e23bd24b9c899026f272c09b9687232225ca09bc0632996556448b81372981272e5f189cb0b6e018c4e389da93a32c343618b0492e7018c21786c513fd2516b4384d8802f005c445845e8cdb018c62286c31899160e33689d10d7e3bd4b43858300c62844ac38123128a25ccaac9170942319b44e886bf1dea5a1c2c18063128a45c44ffcb3d13fe1bbc55349ff96a61bbc09b9559166527462c182b68cdb13642c1c58313fe19b22c1c9d10b05282e56e921f15d5160e336858313ff46849739620913f32bc3768d5c8b07227c2db85830a721b1c37487291a9e27966ba966b1a1d160e29c806313fe160c4edcd511a222f945828f3b1889227e29c889f0d8e27945eb8bb7156e52f44ed4a0583d218e24f2c6c700c6281436394bd2ab1227e29c889f138e2f745de89e5157927ae363899f8dd2267a2c1c9c717ba2f2c2c18bfa938f018c4e349e58e32276e0f496da8cdb276c2e089e52322276c4f2866d0a721b1c39b86e91a9e320c8f88b028cdb14e403185b713fe11bc2fd8be32c26018c3c6890b1226217446d921713d61bac336970718a527ae6a8956b160927964f289db93d6276a502cc17171e5b8456449ff8ed21dac61449f98e0235ba4f5d1911395279666084752341276e66084b92341275e65286ed1a392756c5680d48f7b0ad43de49d18a9e33024e5c0630f0e2f8c9b29369138f19c437596cd18a527161808cc0938317f40a2817708ee11941208364937b0b9495d49b988de14324daccf7094926ceae98ead01a926c6c44916f05ad26ae46886c88b67129c2d949a9a936343a4cfccdd2dc22c0a4c5c76713150edea3f86bf04920eda315c62b0c0e340a4cdd4972781264e02e8036931f0edc33d87552ef9262e3b4876b184905e623d8178930704dca40423f847e04ca4afcc4514ce29ac15d895f1af1260632f933c92f71f4c66044c78ebe131a4bacd390c0a34524b9cc530dde2cca4b6d44b243d25a609b948692bf0f94863895f24552596198876b22ea5b84b669281122a2c14114812311021f4cade495f8e2245d448a8881218e148cb5597a703a212f24a6c0c9065925061809598922f3274379943e884300dc21095ea91334fd4591442f9282245a1bfc2ab06fe0a92095c939197a35f2031c063025610bc23a891d0b6e22644a686c517e22f242e088ff17b12536031812b08ea2474217847512992476124891c885f)) (q (ReplayFast.packedGroup 6 0x94e116855b026e45d448588af01225554129832f04925dd41b143338dd249c2129c0cf02761ba4375861e845b04dc02496030dbe0eda09bc1370f0e0ed4024815f012208b40b5901a845b45d4485885d298e42cc36f84bf09861ba455e85830dee2deca998bae826f033c02491751212219c374815f177a4f6c67940cf819e04163748c04819f033cb0486e90dbe092477a8252819f02440248787076a033c0b5901b02be318c19b8b98819f1b7cb1586eb18ca10645ce4049809204dc4c580910f122454440810508ea17048d0822d139a273c4e48c03184e30ec59881f3019e5634619873f001e2384565422d820a11d48d0878701221b7c2e08049045a0ccc10183e103ce0dc2199c10508ea170411fd1a1013d08b63778b26820b0f4c024c22d00921b7c23a813f234208fc2c796e2809308b409b80910b82012408296eb13160f74985833307ce11bc62e43e78bfa1e243758b9d12623202082c0490b8208b409b898b01221e244848c831916027c32a89e718da27a4bde8c7d0bfa219c048878707ba0ccc29683b51646406c198970b0986132477983770aca158c64790172a4a3a92024c22d026e262c048878907ce01240828a190912195c2fe864c820b1224082404987ce170411685fd026e262c3c383dd0a5a4c2c19983b5101225e404887890dd62424024865717c65c2c25f84a72036164c8994979901217f4048878912121bac5f180491263195c5084809901211bc3758ca0901302443c485fd1426195c326ca1117c50f9e2e0822d07ce027a082c64d020912262378b4487cf17041168137131602443c489151102242c42e83dd26160ccc59183e3adde47bc114812312f50cce1ee89c0845b024411684752342170419983e3143a1bbc77b8b3915363cec58b43e38f0e1b7c2e0820308ea3bdc34083b50452421cb66814783ce051a1f0d08723260ed2199c091045a1b7c3c385c1040611d48d08afd210e25e41da422d89b20f840488137045a0ccc2e086e913b50f86375822c8667582412083330dd6170423488088667262c3c4890922f61bac4e2422d87ce2c8c116887315a908b61f38b232ab227440918137131602443c4890b10ba2774b66822d066619543c383b5122a220448485c104062bf484384012e1612fc25984c309920f8c1f08561001e42048418eb914861224c9f43e78482271c4d44333826e262c04887891216217419989e512620f9a4f2c98b0f12242450b8aed10e62f22498c137131602443c4890b10ba0ccc4f28091026e262c3c4890b10ba0ccc50982410dd624c45804a0b856a53d2199cb0b1ad2522c5918a0b04820cca50fcb310dea314a50ec6ef166d286604887891212284c50bc6eb009329cc0248be087cf1bac1f3413f849204fa509c6eb1a192846485885d1212485cb854049ad9a0124aac4663a7a6634c3314979849225e415b93d30cc7198cac24a0b8122345c4988c8a86e30dc456149e58dd632021c9cad703e62bfa127c3d9295a093c33f875507252776581948b164527460968aee938f1bac3788c8f16225adc9bc49c59a1a3444ab88d14935302445818c831a1e24c60f38809a8962022130c6df04c1230617c88c08ed303aca7647638ed24d120f5c51503d51b563a9876282bb03a436a413f827e5bb40ae45878b0e24c2037c5f300dd165e330859693030204793496587164d422b6c56d25e9240e0329430912b00ec93a487580822772439c76b30c5215617291fc907f039cc8f411d83a204720f5c1d103d51ef607388548ec7112444e444fb1aa113a058c08701611b560e8987e8d671b648ef458fb1a6163a127d4a3049d115ec6184568cfb612c633452da5da1aca217cc430df22cc209bc1372cc60f4e91b86f1085d04de09d867d01221e3c48a88810a5a04dcaac96cd198213641e9812304521f4cb0b467d97c62c8c9fa86d5130104de36a93cf2d990126024886706624bc409b452d827614b43c383b5029a024436c8fb5157625043c383b5029a582c7da452d82761e1c1da80910db2170410190872cc6131e57e86eb08d311a40f396b9271511a656981f315f50dc60f98ac6828f07cc55a413fadda0dc209dc83f04821d843c393ed112a032c439813f10ea01cca6f80a702760ad401b87bb08c61aa209fc83f048204fc43988950f8e0c043c3814708d217dc2f883d913a21bc43748d4f19ba35d4a5a8d3288d314b42dd87ba844f0084052805f2d75051e065812307b20244616878b121622bc4e8867d0dd2282c4d48cdc827f20fc439824101960cf49f683d906021d84a568147098e1ef42938759044e1d8c09f824101220f649a1878b0f8e032c2fd8123112a0cf43c387bb08d219f44b286e9120525966ba8d0f09ae34ca33ec0910de21bacb038c530cfa323a4afc1e72951240e4af8c849127017c2414873938a20fec6b84d88f830f94422467d908a079c1f288091a45199604883e50dea2114552465d8db2632c2654609848a0c9415545838b062f92113c26b044d112ea4493ef260a51d20bbcd71190a337c4b28be482570cf466f94892f0a34d2048c6bf02ee1b14095809102ee1b1c031842f8dd2310a09bc1270c11024621781770d8e024409b844b0ed61e3437489130e6a330426c8be31a9e236c31c83dd014e567caac444b8b82024421781770d8e112a304c86702be) (q (ReplayFast.packedGroup 6 0x3cc27391c8866750b42938450865f11bc007424fa92e1412126d6950e5a5e9a120d58508f60cd41288002845b1ba4497417788f6003a09fc46b256104ee32f93288257295c9d28952820b079c1c940cfa97a3e12065d53307425242024c0910f0e01240828c030f1e24544408c53019e2b2c0f3958d080a2cc418583cf019604ac1da8c53180602443c789151102079cac68b310602312c3b38245079e093c09f8c1882570c0412282d722de1b7c15140cf8092041462980cf07a60cbcb3840cf8092041462980cf2ce1041602496cf025601241e7813b0482032c08286e90dda2b34bdc8c0f03ce198c2cd812f183504ee1e780cb048a04ac02481050dd22e4c56697b9025a0dc2095c0492d9e0124095832f07a504ae02496cf019f1e1c1da822d01970f4c024c12b066605dc02480910ed61e2448a8881019619945bf824d1625032e0488b110f82362a024c177066604ac3b583cf009204ec12080cf06c602443b58789121245ec1e789151102032c09183372ae20dc4589436399da0edc58843379616257c6c04049809205dc09580910ed61e24485885d164647bc2db8ae082ef0ccc09580910ed61e24484917b121622bc024833702ee04ec1ed84d90492027c1e683630196187409194891a8a55c469d436381221dac3c4890b115e0f9a0bbc337066604ac048876b0f1224248bd890b10ba012459185b702ee5bc41b1842f298e0f3219bc337065e0cdc120813b019e0124199812b01221dac3c4890922f6242c4578365079a0f8c37883e78196187409194891a810f8e6b88d692ae235d21b2c78719821d843dd94de866f1e1c1da822d01221dac0958789121621741998b23122a22041f143338256323c911812b01221dac3c4890b10ba0ccc56a948b1646323c4579615066e319c097944f0b090cde1208c8f0cc61bcc62f43338256323c911812b191e0ccc378832f19050cce024812b191e02443b5878912162174591833319061bcc8f7833718be048c9f28c66866704acb5a4177a98e2d4209fc12f0b3504ae3b5809102ee04ec3c48909122a45ec440812b027e1ba4377841f169104fe17c812b825605dc048876b0f12242c4578333079e04fc1b286e90dbe0924b1291930eaa113440381230b0a0dc45714365866604ac048876b02ee04fc3c4890b115e1b7c8c986e9089a2b5c90d8c68866704ac0bb824f950a0f3c124824f090211b42c4836482ef04fc095804902ee02443b58789121621741f380910ed61e24485885d0dd21bbc3768333164905de0bb80910ed61e24485885d027e04ac12283cf08321ba43b5871923de0dc455e4419812204ac09f81770092091437485b5079e1dac3c4890b10ba1bb41998abd028e4fd42cd812327c90cce8f7812327ca04b456c417781221dac3c4890b10ba04fc3748ba127f647ba09fc6e9009204ac048876b0f12242c457833302ee04ec197813f0492106404f80cb0c3a048ca448d49091e34f220fd5f3218e123cb5597a70e1e1c440e88a7314ea12f20bbc04902ee107a217d8d12ddd107e048876b0f12242c42e83db07cd1066679848f19cd0f9e3778b530dd2531c59243db8b6a027a199c12b06660cbc17c43d98dd231da199c17705f31ba43778b3e82ef1e1c1da822d025713643759609009204ac2dd91751226204448588230ed611a478086e9160a27fc6a8412b82ee09043759175121622bc17c86e90afa032c091812a82ef1bac17c857d0dd205da17cc2f9019e04ecb2586eb19b6123c67142f985f2033c5a742f981221dac3c489151102242c42e80cf2c961bac5db96ef23de08a409194bd0fa6326a067c5b70093012406782f9184e45e448588af0666287c1ed8c1885f30f6417c833307c3094c15b43d985f2024409d898b019e1e24484917b07b2345c6368d1d2ae2347a1ecc049019e0be409d809113161e24484917b06660f6448588af07b7107c8d043d998ce0f366728ced2ae233ba199c4d9019e58c402480cf05f204ec120809113161e24199890b115e25b2199d61f19b90be6067804916460ccc0678b23079a02443b5878912162174b77822905f21b7c4ab43cd819e2c8c024833301220be4180898b0f12242c42e80cf16461e1c1da804923de08b457042f9819e012417c842f164602443b58789121621745bd8363a98e337217cc0cf1646012417c8333ae36306217cc091019e1e3c48a8881121621745918049066219f4b3c91ef0452048c4bd8ae083633a1c0ad40cf8362033c130825307a5098637494c884a71b7c1248ef48363033c02481b117165c6c60941b1819e094c0d890b3270906c63c383b500920244130875d0dbe08b42e485f902d6406c15b96871dea48e42388597304a1aa4a4b8679047244cc3a987550b2a06c431e914084c3033c1e94253819e0124ba7422d8dbe0c0412283dd2342603c5b689b1026f0be413b40cf826e033c0248253045a0ccc1b186df04923bd415b9175121622bca5191a104c21134656880686c71dac26c83d904820d8c1dbc12f06e3079c2cd436395e21bc45754333826e094cb1b86df04923bd415b832f84921b7ca51898e84a704dc8ba890b10ba094ca6396bc84a704dc024822d8dd2333209bc137027608b4859832f04a61ba45864253826e0f34129432fa2ea08b409b890b115e0f6c129832f049225b2197c13b0665) (ReplayFast.packedGroup 6 0x457a0bcd1a90b5e1c944dc806302f2292c7d685ef025a2c3a4dccedf203605bc7da47c784fe60ecb1e81b30f8d137e1d38425247611cc2ba8269147a0aacc1d84df0b27069cb7444df84da46a40ad820101fa26e430e827f138e1612239c61d0b920e9c91d954d084a059c08d85930c4a00cc00e954304da09a430e83fb06ce11cc2c584bf08de0aac12a82bb07aa137c0c881c7059e29dc25290fb224241449518fb294ef0d9c89190fd1f6a4a8c82944df8c4a46a493784df0e4a260453b80630b0929de89191151dbe44f48299141228a0ba403281d5204514de29b92fc94eb271c54f4a718062007412a4a6fa1a6147c86c4a698e324f443818ade811751fc043808b220e3d8416090c092f30ad44bc4a6797aa41145ea8f291efd2986c07803704a20b7252fc60723ee522252dd1af230129569f791f52911058e3c1816294a31ee41f993a69497354c6898b071aee35b4522d6ad281e5de2482c7b529d122f6b4389048d671acc45e899b8dbe187448293f88d671d74359463dadd20fcc1e5954d0c7924162a7923908e2266c8cd46b38f021acc138865f120928fe9148b1494631374518467b8c62503cb3742f985f24a1a33ac6032f8a2f1221cc1f3173908e63be86d12af2554c32f875b04e2540496e84390471018633c867b00c219d2068c34301a20f0a51ec25525065caa51bc13519bd28d63818d74946315dc95885f13006178a516d1db034928ae637940d1929288ea7f8598943f167c998494d84e209244a694412a3e0a9a0b1c34702c5287638d856c943313042c54a17864a2df24ccd7d31331284eaa6859287c3050c1f04a118ea61d5c482494d868e043c4ff45ef97f21b045f743618bde0d82236c5fb129a11b2507c6d931b10d862b5859286770cec9b3836093ff09c4b8249f980ba0952016c2b5005927be33586f12c252796018834504d25fe24eec0a707ba17fca0c89e50389028e2ff80a32c651af63dd918a8d7708d40244525843200da25bd29f25e508d612480c083f31af425986b48183024411a85c113ba08d423789c5018207e44ee85ff16f65f2ca9998250a4a12dc1948ead0a1103064ee89c516f61e3c485941902461bac0538b2301821aea315c9ef0c563f424f7c1d303ae40624f2c1111a5d08d64e289dd13ca2dec1eb85ff2f4a029c192963d0a1208a412182350f1e242c3758b230d76048c0e381871d5a0ce406549e9821e2f6a4f2c9c513ba17fc5bd80a703fa0f5cba4963c93bb19ac66049dba6fe05941a5976e93af4a9cad181c2938b02444e2866b0de24de24e2c6eb049227124ead3ed13ae4fb419e83d50a9215441c189d4938b2c8c946890b10ba1bc44e249d7a91e272a327c5cb0c9d2746434885d0ce25bba4e7c6f5163d27264e48bd69013018c40449c995f6522c61b49c7922e33024e2cb112916314a092c135024925e633389788ec716343b146d58a621b5213ac34704e9091e01082469383092498d487781d221da013c08b004d26c63b791e89353064438b40db8396036a4c7d71b19b9257e1eb8a0e922f257c1248916923b5a041e14917923a245a4bdc9d70de61ba46514979868a2eb24bad7cd13310986130982692db1bcc60848bd8eba252a3e3d1a902b51dde1618f4e8bdb598467744198f7217b204ec09d2d1d0d0619c850c866b27bcbb042538eee094a169c05905a5094e45e972082ef05dc19a424984a609243e3841884a7094c1a095fc86bb47aca4d425384a60d724afc4752c310d76660834106ba330a23bd50d2a4d0f8623b800e86830d041f087c700910f861f084d892af5aec02b8387015214140649690929b0e1c2824809988a1b1462040cd88d22024066419f83ce067a404d70103da20223fcc46f22d10ec60f9802884930d0402487f90762253412486df1dea330a4a6c34100921fe41d8852d06821fe41d880490de235ca498d37f27fd24be1f28d7a91ef31243788c5891c331543748c56897b34940af8c5a891312f42448e9890131be43788b68900f130409b47f98436092419e940909b11f4e06983f88f83539ca3446998d325974b3247b18dae59a23b5c03f0ff11cfe35c871c8d27008401a808d0d26138a388c7710f6246c4491469999e65904677467db12633c209bc2ab026e0a9a0bcc1791b0d16162c286f30de232da332c15f1a41198e069894c8caf57c48e582a88c9b36348a1417982f21b143638d6e8c8f4a6c69c44a5894a0dc231ec42704f20e52315c1db20a1187e3aa875125c51876370953e8c371bfc4fc459b898212fc1544593afee17922c2ccc50dee35da252c4a50b0a1b0467b89748b0b18ac69f86051a3512962c286c1094916163158d5a8b071bd41d6c6f91aed0d061d6824906810eb61d6821a8acb33fc47b8d4b0c0a34922b1c6f506e114b66bb86eb1b11149e2959466897b327c0b981711ef5123e78d9009057e4032244d8451d5d1206b7483f32a9a0e52236c5fb0a151146c9f89f501b23d4a217c42f0d0e1a2489a442fa1a61a1486e441f8c8e4b0a20cc35d09b11016063820087cf0b2cbb443e3807a00ec00643b785523c24213437186e20eda1edd49b23ea5ab21e6c15f187d0ede6838d650c22186a1b8d3ab0d32186a1b2d4ff2e410d8e89a90dd0d12451219bd343056d0cd6ac298d308f617ecc0396bb00b2000c19a80a90192)))) (q (q (ReplayFast.packedGroup 6 0x3c40768ec901f2435c10b869b059e19dc23a469b9d926444854421781f2435c06480c70fba2234959925a802303c486480f921ae145406b80110fba1f9c44688ab042e15043b4843109d2535c86e401181de41ac0e880f1219201ac07c90d70a2a035c0648e2d00221504919876909d2436c86e8693218a42c44c99261042d1a4ea5f94d72b861a6c3494993819210cc48fd4ab21a1085e07c90d701e243243b490dd01da3b2447a868329c90046077906b01da01ac07c90d70a2a035c45288a124c2085c08e92b900223c2c823848b09531634aa6421781e243240768ec901f2435c06482e905c64374862821709c2578c21882d111ea1a0c48f421781da3b2407c899321ad01ee07c90d721b2145403d84a921aa110410b8f3d01da03c476490c905d22a1486e88a529ae1f844c9c4ff1525085e86c80f921ae145410b87f311562a1486480fb01ee41ac5538ec8842f436403d84a921aa11040618aa51d9203dc07a90c920d60ba417190dd218a535c27491b52af656242f890a91f3a61d410b8992954b03e486b8515154a432407d906b154f12ac0b98f9c954b2a144528a9f8fc24bca54bc195208d12ae03a8a96895303e486b85150952229445187e111361fac25590c901e203ec07b8f3d20d613bcac48f9d152f3c2c2d49542895703e486b82e705c6433c8628a971e7a2a7c86892f309563b2254fd5ab0b9a2a6e1de9046952f431407c90d701da3b24c8890a9059e46f2549c4b121a112a607c90d701ae150427784eb1e7a434407884a9219101ee07c90d721b2145403d8f3d01da03c407790c9150a3b2403280f921ae145406b88a125723c2cafa9046950b03e486b87692466437486d869d29c901ee07c90d721b2145406b807f00f63fdc03381db11ba2a1203dc0f921ae436428a80d70192031c061807b20d603d4c9c8ec9219200ec03b94eb0fce13d445590d1095348cc25490da950f3b2401d80f921ae1454674407b80fe03e486b90d90a2a2a1c03d811c951f0aec16182bf21524ea48624a8781f2435c06b8a8591421504540c4f514fb129c868407b80ca01ec7644a1f80ce3fda214cf9d085243522d6c0f921ae032427484ef29564352214c191032a411c08892de81f303e4764806501e63cf401d807f01fa41ac07f90c9018638b4785817314963e74aa1810f0b1a16a42d290d314de43640e885ad0fba1f84446883f08524cdc24590cf218a43442188a1f044a017c01b4a7b9e1605cc2d28a5a94ef1f849c444919d9241ac78581731f3a550c2c685a90922434a53ac097057e0ef48624a5baa863e72528d5891f39292e8358ec91e1605cc9208f9c945b37743d54a198eea0f94381951a8db71edc36d918894231c748a24a0f80c6514233fd5cb0cfd282e35a86b90a6a4b1a27dd69d141613ec8d04a0b88e25f2a065c3390146032a4dcc339292126d6096948b03d228b24cdcd7f0dd2360a488d4bd0d762afa47fc60b11fe296a47dc60b255a4cba45ec249164517862f0917e8f9710d42788ca92e3a0252090c7530eaa04823e3c5891a5d1ea61168b228bdf17bc5f3471b803e6132386c78700c608d41da44d58e1a1352359c72f0a85030662b80c118891a462e5862489234cdc248912b0d2243422edc5db0c4919361148f4888431d7421046478ee20dccbea91fe8c7b0cc41f292d88c1307cc903459384a2115a2bac251047a00da2a6c51f068d137e03580850a324992240c2e52ae90cee19d8d2e872707240e281112a3d04161c981e9020a31fa139d28b04e6282a145c28b136a345223ac21704920952239c60b0ab61f2c997445f8f72461214bc4f523320a5a214c0dd21610d1e07182e52c7d0cde075923525960aec274981c866b0b5419a428b936a191a134d4e5040d092e7a681c884873e3c760816f1fc9084676386731dad0626295872481630d1c8ee4003874e120423983a704d209c40588283051609f403c807b231e245c0018337042229444cd4003a31e245c78683a70b8211d40998243000615340c4811126e502c62398f0d074e092c058814d0b921ee421440b1874e1b7c30482690cd60fec2be84750cae15d403184df1dbe43f489482790082445407180770fbe1f94419885708c2117c98684e9086202c47aa45759e1a32fa26fc91708f61a02125c4731e1a0e9c36f86090496137c2e487b908520e9c78686df0b921ee445e863d122d137e1d386b3066f3c342e4424b88e60e9c36f860904d211d426f84a50496000c3d087a9066d137e23a85c1001e09c478683a703111296ac2891688e711cc0bc442983fa10a2239c3f30f720e9c9d384d882f318742e4875f02f201ec30e83a7094a11cc26f82832a86101c1ca44df874e05e430e807b094a11cc1f983a7084a164c1d3919d084912961d385fb04860c941478a7488e71d7c03c846504d209b450c424391f6090a232c4c1000505e61d381790f0209c450786d913ca0c9419182a704aa0074bfc841f8c3e517c24d872282f324440bc426d8e9e28420bcc3f302f1090e3d0947283131c7431285650c9905e630e83a7247605e4beb83950552550cc1d85c882f318742e484df07aa0e9c239857504da48ec21287c702f2164c3af91a90e36107c251929882f3137c1d38425247609b423985750f8e0aac121861d0b161194324835f02f2062431289b9094a) (q (ReplayFast.packedGroup 6 0x1fc02f906b01ea03ec76490c900ca00ec0f7807b21a607dc10b8ff706765ec4823818f04ba024c867892b0fd10cee54f881884bb0eec008421782324ada0fbc0c300f6434c86c801103ae076c0ee90471fee433c1c5942483df017c83580f502123cf4061821721b107ae0f790d480bf042479e80f921ae030c86c85150022035c317805f219e07dc7fb823303d64342119c4f52eba4cb202fc0c321b203e486b862f03be042479e8011046605741fe90c901ee3b24785811902ce16a402f90d28467030c86c81d101f2435c3178515105a233430c87ad26f64372084c0f921ae030c86c85150022035c07680f101de3b24864906b00ca18bc0e8810903ee433c1fe82e702ba20b446692b90c2e12a482341f782320e2c0b2410981de03b478540c384ba07dc119906b002203b479e80c300db06647ce805100d9030e19d90d101f2435c0768f3d0022030c119906b08524cb43f48815084a25941dd95e71fee0424823442581ee43240fb8011018608cc83587550ea238b4867842507fa2b4400c89751fee057c56141f786764344119906b01f2435c0c881f7208e097407b80ed21923cf402384f5265a489c3f988ab14024374c3b90cf084a0ff417389d9236e144c18cc4b521a507de12e81910676434400880c3046641ac21487550ea203e486b80d71c5a03dc07690c91e7a011c27a932d031e1fbc3f887f3105e215c4558a0121ba61dc86783fd05ce07dc18c853b0032287c41c433b867613047644429839e073486789651fed0cee03a825d8466030c00887550ea238b400c8f0a8467030c0649468831f00443aa87510eae38b415f825c818708cc06185a121a5030e0c790d101da3cf402380f921ae13d42c69309111e226c3f580c2846716340c790d101f2435c76485a10466434a12ed5b72189063e2d28ff70022063c07a81eb20d5063e0088ec902de063a0a8c191049205420f5c16d031f3e7412481130f8d061607c84f721ad030e0768f3d01ea41acac48f9d01ae025419d8191032a172c05cc18f208d004600880f921ae035c05c90d3030a3cf406180f701ea432483581eb21a213d402384c921b61cec78288a51146498444d87eb26120cec2c685cb2bcd07ae26080c3830a3cf407c90d70172434c28980110192031c0618ec9085241ac12e90c9086207ac21b8467897e434221bc0f921ae144c06b843325e600ec3ef87e7106622ac22e86f10a8510c600881851e7a03e486b84f521a2030c06480c7085241ac12e859a8853077c080433b81ae562404a90f108510a5e37a8542830b004407680ef020341ac53d8ec8817312cc05c8f3d01da03c415440b98192004425990db094e43442d080f921ae035c27a80b9219203ec07b8ec9030a086486e81012329086628b86b28203434407c90d709ea023c00880d71c5a4dc408090d50a22150431681c0830b41ac45187eb09562942080c5dd2a9e466cb8c40b98022129c86880f921ae13d40478e2d019212cc86d85a106161cec25a8ec9020207ac31f8623030a145c86a90dd292e17749b8401181f2435c06480c721b21454008862f20d603d40ad80fb1d923cf4864807b21a602e425981eb81f2435c06b90db25e61cec95f40b9802201ec86980c7019203e486b90d90c5e41ac0ad8a811e7901ee06380c901f2435c86c862f20d6056c79e807b21aa07ac06380c901f2435c317906b02b63cf407d90c9151e031c06480f921ae18bc835815b1e7a03d476484b711e101ee07c90d70c5e41ac07d90c9018e03240ad8f3d01ea3b2428a843709de01ecac187ed0fd2498444189e30c0a134a03dc0c7151d004686c807b21a6004479e80b920d603d410bc1ef150e43520f7c0f51d9200ec07c90d70a2a53ac0f5c0f921ae032427484f5123d02e603f806b01f2435c28a80d7019202e408e88a10a8213a427784f5123e435205cc0b901f2435c28a805f1d9203dc86482e705c6433c86281eb1146226c3f581ef21aa10dc2778ca9153507be07c90d701ae031c0f7957b21524ea415d83bd152e02620f7c4e909ea535c21d90d083d703e486b80d7019238b42a0923309d213bc86d869321a9017e07c90d70a2a035c02f88a509ee150202fc07503be03e486b80c31c5a4984785817314963e7408795430b1a1e0c2cf930903de4344218805f0b12196c19d40b980d603e486b851501ae437410b90c901f603dc8358ec903d6435421b84ef0a8202e445288a308ce226c26a41eba1ba085c86480f71d9203ec835806b01f2435c10c8297121e22944508467119a1c540f58f0b02e6163452d4297842e432407d906b03a203dc76480f921ae145406b80c90e0a1c2414b90d108ce229446785410c3213a42e5929288cf4984aa493350b1a3fdc0b98a5a843341ac0e890dd00fe03e486b851501ae21dc932872f24c2436c25f8490842f01fc03580f921ae145406b80c91c5a0ba4399876910ee229445188a120d61f843f588dd05de4ae407a869b03b6433c8238ec9150e3fdc01d90d5022e29d427484f502ca55348688391310e0864233401180f6434c03590d901f2435c07880ef219241ac00890d5010a085c86e82e90e6621da10bd0d501da3b2407c90d721b219dc10b90d08cef145402097ae842f4354077906b03a203c486480ed1d9203e486b80c9018e085c86282e32566246a10bc05b21aa) (ReplayFast.packedGroup 6 0x5bc7ce8089036e0802044c2fb08220fe202ac3950002005c835841103fe0f447a685f9008738b4988401b802a43442608ec900aa005c83580431e7a01b40b3802b013205ac00a90d1000212fc86d80630036435407c842f0d6e266c2e393751331006e277801a80ab005453e4043808601b400b906b26fe0594019801d000201544ed863703fd01560b2802b08221f4c0fa40438b1a01b400a90d11e7a005c835878302c602e47ce80430112064406d90db28fe018c08481f526ea16f42d490d300aa5dac9c9899b21aa14c4217410981b63cf400a90d100da02e404481911f3a010c0b1858d073a0d1410b8055a1b651fc00090d3272643541d080551d920de421780f985fa14c49a340db802a119a044cf9d002e41ac0008e2d112207fc2de85b501122afc03190db05223a5c4e340b9802a434412480ad821e1f1a04bc0df252a0252036c0150b36434200dc03b321a1f7c3f580df012a53ac0c8862d0401005679e84f5008e113429c801500da025c056808d21aa141c21a845b049215f4015801b1312053c09a8f9c815b3b2427a80df002e41ac04c84b10fbe1f9c3f588ab052e23c204bc0151d923cf4008c88b002101b600a8ec921923cf454f84f50fda2294478957b14020aec15f90a921ba49a4862405386060ae200acf3d09ea011c036801b003a014c85484c921b619cc04b90c92af620d43f680151081025e18c84f5008e005c83584850866559422e842f110a104c44690d9261216542c681671fed01b626490db00da3cf414790a909ea025c44495a708660c6204bc4f5008e037c3f682c9012d026628b851521ba104c86c406da1b6092479e84f5089a037c00b906b00024324151873b00da411c04c854311461fac996819104021704b0787191f39026629c801720d6000428985110a2a434c86a90d90882178447e850c80db1ceca3f84f501be005c835800100da50cc50085470a86435486e862d0a1e145415690d9219e14fc202830303222074862406d89ea011c06f88a5114622243f5932d012e06440cb82bb057e3e74862814d08ea15f43358460802f01b476480991fee05b47ce84b50982014426290d321a2435c21985130992092407490db01f2411c08580171e7a065427a8233265a02e406d80ad0c5e1fcc90290c9115650ca00bc0991fee05b47ce806d1d92014426090d1098a435c25a90d30866092407480f9208e042c04084c90a2607340338017015a040408492cc815b01b476484c121a2131486b84b521a610cc07484c921b6144c14790a92b4e222445287350a85005e86d800109d202b415d8109051e515c00b90a9218a114c22a820d2871042686d90c905461cec19b82cf0fad005e1479457215243140258673041a005a080d0db21921cec2a188a3102e05fa07cc1110292053c0c881ab0afa3cf405cc4f51e0502660368ec90132132486d4099813201b476480b90187131486b40b981d255342c695f50982645486990d121b229bc984862f24c22294919890f0a82432439784eb21ba1f8c86a409980da3b2482380991f3a064c08384c121a2030c01584c5099212d486b90db21a603a428984330202436405c80f88203434c035851300024c7c031810102821a8486787c92189040686990dd085e50a4397952881f3030c00e84b521a601ac26290d70a2603a426490db0492046c019802b0062130486890471f3a041c0c981cb0102077c71690d90c5e08cc79e80f9219e05ac1c893310006040486482a30e760cdc17182e9218a437416791d28203000426490db049213048688f9d051e42a43398101270256748c794bc82031324c39936b103e1e842fc879d0b9103e604083df232e1f2486490c507e262fa061c4c121a24aac86c84c5096a435c8698a6f02ce02e631780e90b1a4c2493088a522c502660368ec9021e0924a8f85b702cd01b60ef807502e63c2c7ce810f256e01b203dc249029901b603a81df020229bc86981731f3a3c2c08780e102ce163412487c721a201049be933680bf09240a740118fce4bca000c01100023cf4076806d0686292a000c0c321b201b483580f921ae18bc28a80d700fe06142a088a31142229c3f5882f00be057404a8001008a00ec08e90a91d920a3c864830d0131017e03d8f9d00da41ac02f8191032a02e203dc0f921ae030c86c806d20d618bc28a80d70086066411990d10b5a5d7404a406d8186436406480c702b603ec79e90c900da3e7403d88190212063c82381d7032e041c0bf410980f61fb406380c902b63cf407a8ec90076017c07c90d701ae4ddcac1809721a24354274929280f701b47ce80c70192056c79e80f51d92030c86c801124c205bc7fb811902ce085c2c690d300f6278c0f5406d80be030c86c92eb208e075c00880c70192056c79e807f01ea3b2401d80fb219203e486b80c321b2145422882e705c6433c1dc90c480bf172c02f806d208e042479e8195032e41ac7ce80f501f6044c02e82a0822700442e5805f00da411c0848f3d032e3e7408980c313460542084c0c30022172c03689a3208e017c0c880ef20d6064c7ce8113067a637a036c011068601b479e80ed01de292a036c01100be06441df90c501060eec86782ed018643640ee81091d9203d4036906a821303e486b80c321b2145401d993e80bf03e486b80c321b2004406b81091e7a))) (q (ReplayFast.packedGroup 6 0x4c60af89ea824f0924044813503d604c4093812d024605b40b985c1067624f40ef8063067e16dc4c582490112073c00783410d861b144048d5113d634d43c6967b2e410d060078063067e17f42db947f14e60d04747901300f212d42628465202a405c104806b0866144c987434180c60924169870d07ae20246a68d0d1a625f3c0e141cf83be129c25c84c11d523aac747851301d21c34404878d06622424a3d8867039e0ddc34482f129290cfe2db816a86770cd40ef833996fa50642c24335961e2c1a190c5c103d707ac33e8ce10d761b1466d40158222069c00a43198de230f2189c6e91a850c36a888d56860709241c942eda5de03120d8c1b103521fd2169c24907690b264598742813b0f7404e401381e6004a0b1c11902c50abe0e997b083f7634c0fd429781f22fe213ad825068109ce9f689b2802f011c00b425d825a5d4a12ac84b0e825e2a0f0c03f03c21202120c0630f1d08e61229191122d08ce031928c845b0e9c9d3421b875608e210cd3e917b9054e9f480f88143054c05084db062508362cb8a6083f717ec12041f7824a335a06fc0df046507be044813503d7018c67041b1835206c20ebcacf155506ee1b28ca683732d7c0d241b7879a34220dac4952e41066611481230949063e2b585e5001e5cb4b134185830a146c2919158830b455c28e916082c70df40b4415da1420ff48a5415b8f561d2c1e04153879e4e5c3ab83c70d1d054697689972b3904fe1248b92823b182ca00410984922e2a080c12f025a2e2207ccb2301f22ef40808bd317f61d949fa80c32c8e2af2080c109014a040448b40a581222c8c2f8810909d21d744d089a5134e044c55e811d19f22f745fd928d12121bbc8bd8b2502962e4c0ad8bcb0c420f2c2f880a502a204fc0a980d50652180c05091ff05be0f7c2c9415ba51a244c46d890922f64a14305918127be0fac1f6972726ae5a120a8c3cb05660fd41e240a58be21d74a5b8cf9031a0294159832107ea0cfc8be85750eaa11ac26e83a5146102960c683cb0eba17c4052813f08ae15d420383bd05ad04fe19c813e82971d742f88cf906865ba4a0d83f3031a0ad40528457084211ac51840a584a20294b1e411d82122c8c2f8875d0f0e269c024822d276a1eec5fd83cf06860474aa082b505660dbc09f844f08fe4eea08ec34301222c8c2f8875d07be0fdca28965b06de180c32f942b027e5b647db868f0aea09ca089c75d09f6027c4a58049068647540fd4109abf62f92080c2452dc503e644c8be30186040459180910bf61d7c11691ab01f104060bb812308f6024455e85fb17ba28740f4878f2442242c30188232ea606940be808f13465aea07ccba10b6a5eec55e878b1216208c5918049045a17ec4d382410246067c422817d07be53c206dc539027d030e5918be309f608b205cc057022206ac0a440af815e1ba445e40af8dd21bc44c74099806a008412a4089b16e17ba02fc0e3055e00fc4244055a62e4bca028c0011dd60d8a021c0c705fa62c200dc907107e213a00bc51309ea025a00ac14d0296017410d400b821e014402f4001802a435c00b906b0002192c1008191002e41ac00a90d70c96002c79e801b1d9200ec06c84b921a2130c25692f321b60aa486987dd0fbe10cc44687eb2852025486e84e90a4d002e00a90d700161314764400b802a435c04484fd21aa13a4021801720d601540d4904703663e7408381bb032238b40b78ff724a6036c05c840926c6436486790c90a36173417380e30015022600d801521ae130c04482d3054d022600a90d7002e41ac02a81b31f3a006c76484ad21a612e486884330986436c0dd816f1fee010c05c8a6f0352411c06d803d0102041c04390c901c6240c4fa938f05c2105c2174043802e41ac0218055802a435c00b906b00024be200dc0c3002b005402a801720d600043228200802b022431680550036434c2898015002e41ac0008e2d01323b2407280f9246202bcb8a8f9d09d2007402d816f0a8243447fb88a50866059c930858d091503e67168001002e41ac02a95a0813356843e8408980aa005c83580010401015600d90d30a26005400b906b000206cc0d481bb1f3a411c02a8ec902de00f47fb8089040e026406dc1d721b202e695585a50236284c31240999d920204716840926c6433c86482e7327d022600a801720d6010e0dc81bb0085015600a801720d606e40dd8e2d2622000400b906b040e005400b906b0376006c71684c926c6436c83583fb21a6144c03590c901d61cec02a90dd085e53e442c88d300db02443664055a19206a48238081037206ec0d986bf0e76015420a90cf03aa0b9c19b4055854643240758f9d208e041c0c88e2d084e0cd4ad984e921b2075c080401b896a005400b906b00363e7405592310366129c29c80011c5a015428095a080ab02ac47e850480373b2425390d101ca05bc7fb85a902ce553401990470966436c00d9353292e64ec86c90d521ba173427595ab2f3a086200dc01720d63b240b78ff70b5205ac0b384b3002a021c000849b04ea07d41544015802a4344036801b1fee005c83580011c5a1304764816f1f3a01540ff81b51e99015600b906b002a4344036801b00aa3fdc2608ec902de3e7404485890132155403d409980da005c835842300363fdc7168001002a434402a84c11d92) (q (ReplayFast.packedGroup 6 0xed40408085025606bc51d835d19ae068441091e50bae16e451441a1831a06bc095819d13c2020403f81e703410d7651d819d13c20204042807f0697157412ec1e70ba906be050825d11e6232415981af01420ed43da825d11e62324159875b010202149ce96c30bea4ed2159c081010a290c9ce85d7142a16d4517425d84ba5b2437496c084bb0ed43da825d15060f3c8c2840684bb021404186e7060229ca095c02502550636012818d129e0094b65418d833a02841da8081010a01fc0c68a4f13e607b42ea855d0ac228842dc8a38831b09240508081010a06349d2882123ca4f1452181af8dd2291a0c6c0a1033a0204042898513be4f14465882b04b9028605081ae82575b2c4a740a181420d7405083be81b71bb44fe40a1833a00b41da85f1004a0f3ca1e80a10af215dc2b883b90dd2294c517860b0ede0f12050c3b50eb6028406d876d0ee229cc09596d3139a1ba44e9412b879e028406d876d14e60ed42f8943d07760ee2050c3b50be20f3c3ad93b5033a01f4040807f00620074019834b031a113c9ff80a10f323c8206dc2b30c060ed42f883cf287a00941e2895314ae2a0c09583b903da20ac37588df14d6036c31a42b3876a17c401283cf287a5b642f184dd07720acc1de83c58dd2253c52981ed274a2084415882922f6237c43f87af17e618d21dec5f1079e0ed4a1e96d90bc613741dc876d14e60eee37496872d8d0ace2f883cf076a50f4b6c85e309ba0acc1dcc3b5004a01f40428083150604ac41386eb11d629ac373857508090ace2f883b5079e50f43748a530c1616fc5174025876a0674bcc802484e704d431e4227826a335a012c025013d07d637a8a8283932a543058a32830f13f49f9406f92c61bd44f6402d93da1ba44f3402792fa1bbc5414025804a0f1403781c9298a0f14012806f07ba07242ff808100fe020c0168f1f1e5621bc0e382b3005e46d41138f2d1e4a009c0c383f927fe4904791956d1e221eb42ca8a38830f5ca4a739690805b01bc3ad94df078a01fc041802d077a1e647a1402d805a0f14012806f039213ec2ff8187018e034c756827300e6142412395c0830f01bc03e81870195072603e808500fe020c7a382b3137106be1dc8a9480df009403783c500fe06bc00683dd010a020c7a38981077a3d640fa94e703923cd41e383cd1ece0eec2ed43cd810a01fc3d68f690a563d9431783f683eb0f1403f80851302020c7a383bd1eb200940fa43bb810a01fc0b6841083eb01fc04280831e8e4b1c3138f691ece1eb41e341af83ea0f144c081af010a01fc1ee875b08121eaa0fac02500df138c297888709ca111c96a9729004a0eec1e683f4804b0f141ee85f303160714a73841300fa062c4c08081010601fc78f82b5004a092403e806f03162604b52977103e900960c5806f09b61374012841303ea10562df862883eb17cc1ee818b038a01bcbe285e528821d5c16f81f529dd104e2dc83608823169478c44098f323d42203c6f313f51016ab38a72877f0efc4fe435d8de60d721fbc9f70de6295a1fac6f315290f3637989ed0102291c4e9944914650f1e54a86f314050f1605383bb0de60efe3768a82877727f41aec6e913f506760ce85c7076906d6040807f126e25ac1ae93ac833b0eec0ce83b504920f141df80850b8a16fc503861d036a26da1dfc081010a020c9ce91e7118e113447583bf16461bac4d6899d0dce55e453943c5878a16fc51243c5932a0f142e28a0c878b53ec45a88650c3a531c4df43bb833a296451d8a5d0c3a09244e18219077628a42dc8cd7077f04d49e143bb81021844b49419d876a092430e87b70eb60eec4af83bf0b7e06744ac893b128e53f449f419d810201fc0f4812f033a2094458921f132226d44dd43bf810201fc10c89c32bbe25221ddc3cb0f6e0eecc1a8cd68777092430e83cb0f6e1d6cc1a807f131a26dc4da895f12850ee63748a8a876b2a443748a88874b092437a89a4874337646e787331bbd0e76381847286530ca41ce424388ee090a1ced2a905bd0e466a7922116050dde01b82eb31150dbe83f90870ce6417a1b2cabf1f090d8e1d393e0868b4fa414b43418cc215ca19fc02d013d0cee48883399ba21eaa19acc2b0ec63492197c38307850c864cb81630eb1094e79d946f19ad04060808ac5026a2aa20f5c1192ca5073e37a8b1c82f31bc45e341278122048c1248089025a0cd419c81230492022409a81eb025a024419a85b71336049ca3f8253039e1b04689815f188e05e464383210b6e266c3608d1306760cbc2ec433b9aa634dc30287372d4d073e0918249011204b409a8127012207ac19a85b71a420c846b181cf001e351c35884cd0b0a5f2c5be425383d60cd44cd824901120cec19f8d770caa17042fe85b71a420cc46b181cf0b16003c2ac82531a8d0cfe4cd81eb0b6e1b0468983211aa6073c00781bb1a6d0cee0f5833b067e0c846a9433f93360cd42fe85b71a261dcc0e7858b001e156469b86051446329a19dc1eb066a266c3608c5706760e9c0f5832113361b042db94e7039e358c69085fd0b16003c2b786231a8e059c302866f20550cee19a85fd0b6e3484a3f81790b82358ca7381cf0b16003c2b786231a8e059c3029018839f11bc2c24179849207f40bc4131839e1b1c098866c839f073c404815f1a19073e36186c51012) (ReplayFast.packedGroup 6 0x61e02c81868027067404583fb0a36147c3019253002612b40c681c98576474c83b909920f20afca5f84fd1e65063625682bb23a60724a5f86d509fa05f49bf95a306ce07ac8798f4b00aa06320e4c3fb223207ac184838107f1004e11284ad07f6494c28f8e0d20f208cc0098183843a5f82009d2530392147c845851b21320aecaa681f520860d9c1c295c320de41dc15f81831e66064400942338466494c706825c844b0fec0e4851b0a3e089425681eb1c9a08cc12ed7e106fa09462df82d2846707d41c284c3302107ae1fe81eb228d089625683fb0392146c28f822522320ff48a3422587f6072428f81eb031e089411941f583ea1e4c1694233ab860f220c1c0bd107a4b84309818310750896726821d823209920f5c3fd036907261c0816b24f24c4c08c97e0836b0aec0da81611ead06d615d82c3057e42ec93490fe833b022c28d851f0a2a02fc2878603033a06d40f5912f2ffa39cc88d81c90b3e16ac112821d0eb108961fd82bb23a61b5488295a3057e45247af83fd0362426a0f5d1bb03d508761be8209823205920f5c1a3226d06d605b80bf036a455473d85a90d561a9400c41b5811a0aec0da912f223607240f591d30daa11243339105022e00dc15f82bd1ebe016485f41eb9ce607ac13241c99ce6553436a816b2a56059a0dac68307f601d42d486af0d561a7435284a7036a010403b87dd0fca491446881c903ea0aa20e4c3670392098c18890cc83eb4c4c19041c986ce098c87680630d9906d67368018833b0fec15d900d202e40d48178311033a1a0c3578fff034249143ee9389035f129c81441a184be4974105900924d23fca0cec4b3207637cc80682bb094e525c81485bf0b4e16749c482d30fca018c46886cf0cd619cc7f9926913820164247408b87f6146c28f8515016e02fc15d92f70116405c81a902f0342129c14090290b7e3ffc02082d3033a01dc1b39358833b083c0ce41a18882129cc9e949720523ffc341804100ee1f74922825f24ba0676105900907ce3fca045c2bb25ee01d428d851f0a2a02dc05f808b225e44dc2d48441292e129cc9e84b30d064494000804100ee1f74922825f24ba082432b90f88117146c28f85150a1e180c14d828d0342067404541a38b52525c2518e7b006611149ad419d8b520aec97b81730339022e17e82bb25ee147c28a850f1ce6022c85f80d501e23d7c160813b22090686146829b05fa0aec97b81a12136022cc9c41a1a5ee16a40b182fd297205ac0b380fb0712046c708937117d50676aa1954d02d6059c7e38dd90daa54aa0cdd37f2a9a0df4a59418f822e0994aa685a91c990636865900b209a052e1c2937e8277031c15c803180620d2411297e102cd04ae04895fc8227199406040db80f21192052cabf00c62442028c7b728160294089832500a2425416c4051a94a0c94124953f0ef6036ca53827d098a171c2e284b50e3a01440958bed19ce34646268d8529fa3562095c12b222e1cec89f412b8e5e1cc488841138f6e04ac05240db814a036ca9f94a70f6e0fec2609129274e0c940958f55008e044a095c75b0b8e289c8ce4113a22a0aec7aa81131e12087413e82d88227000417285c7249606448ce40db8f6e502a052d53f294e1edc1ea83250e3e0edc13382a8810b32643798cd4810714a406a408187be034203fc14d0406357c1b2407d87965d0a037c40d040500b69a1814d014e5d22013c47b0d0219e42c78597031e255a012c0250dd62a0c3788025804a009c1fd8049005a298c54582331216208c03781f512ee092427d812b129e28549d285c114a501be0168a83004a00b453189170dea09144bb402d804a0244016967511dd00b637480db004a009c1fd8049005a29cc3c08081010a29ac54a865f0466242c4618343285601bc523939d0bae286c09d8a3280df00942b88113088628cc4a98a1b049258ec052402d810a020c37486e71529009e01380250f1e02440124027805a01bcb6082491216230c42e882300fa26944e98027004a020403f96ef23de08a4091891709f656144a993ad143501f63ae807d010202141a1941b2dd20fcc4d28a830dde25f415a814b045209440c689531296062c1f88a57148e1984af581c90ba50636040807f275a0d5450d812303f6036a0a5c3cb004a01f40408085122e117c52b8a9502964f14523406f805a01bc3748025046a298c0c686e9117a242c411808100fe1bcc0cd894f275a068c0918a1503f627ea0cdc4fb13f5063637486f512ed04ae042808111864e745218823004a01fc59193ad0226253a037c02d0de201ba050c39b060a0e62037c6e9121601bc3ae88c315160f2c37a89770142294c20c82b28143230c03e8081010a1bcc9e289fb0296290a037c6e914c500960ce8025014201ba012c0a1031a0094124895c804b063409580a1076a00940ce807f069a066c4b881ed040604b44da89610756020403f8f31208202e47c2419b831a02841da80250b8616f40da8966831b1bd412489a50256079c0c6808100fe04b40cd88251052476443f835514ae0b14bb1418d874a04ac1da808100fe079c09686f50df2066c41291d92916274c4828a6a81430284012819d0102021403f818d149e25644f981a1069628820d0c3b5031a00944ac819d13e602845278081010a01fc2dc8a390ac209720c6c18d0142))))) (q (q (q (ReplayFast.packedGroup 6 0x1374231850a86832134396932a833349b40cc956081bb03741618314866f5b849f441538492054a09cc6f1027102be1248787068a02bcb8d8938866704c46f543258492273a17ec6df2c490036af789f900190bbe3c3893506890b7636c976485b324b466f42c1955a04bc5d242b9a9ce4d1a15ac2412f590726b4a95f30a460f94198888110ca08841ff84012dde470c07381d103910ace24f8d1885634edc634423d847a25e2137c5f72b2900963748cee8037009400d4267804a0cda132c0250f990976012826e84a300941774233804a57b2112c02510ed087601287c2840300944fa41f5804a49620f5c02525ad07260129212836b0094a3241af804a51720d6c0252595068e01287fe834300943fd419d804a23720cdc02524c906560129234831b1b4c32f9703094e52620c3c4e90c0106164b49866830700ec4de416195f2055eb708cd482972bdcb708cd282771bc408dc6e91a65046659688731541022ea378c2e810f305456d8253199101663fb8d4880ab04d490840318062148c28a915c8063456c28b9160804336cc3af865a8027143c0098157011600c4952802080571e7c3d3842b2625008628f86030a1e146c01084ad005601543a783890b56067202ac51f0c06143c28d8021095a0aec015805902c2021c02a814b070a1b540c1832080ab12b4261873f0a3e180c287851b004212b415d805902c22de474680b70daa4dfc1b3811b02320154879411b9e8a07d47ad41198c06143c28f851b00421b5408b94bf09d211243a984ad057601640b080871d1a023405b803b05860afc85591010cb64e247d287df02e604643f581c9012a03f40c882008233147c301850f0a360084256802b0daa4dfc1b395a32a9a0aec02c8161010e192c2da8643039204640d6907c8233147c74680bd017e04640b98fa6823306d41f788710fc205cc9c48fba810f370472082bf1c99016625691d32396570c261805880570aec887802b24d205843bb90b480b3068435c402ba21e0aec87b9547057a061c85a402183d612b488c80210056007408181190236045c82a8059071216ac0b540599ce20aec3ac91d322060afc7ae80f3259e0e1c983914d0322451c9a08a771031008625691190042059c25691191ce20aec2cf85ab0276440c15f82bd1eba42f404380590a4904ee2568e7123a60992029cbdb0299008601a84ad0576059c2cf85ab0042014c8814021804239c415d82bf057a3d7485e92cf06822702018c157095a055c04580310576180c291851f030a058489a8f6322120afc1608251223900c6291851f0346180c291851f030a063415d91bb226a00c4019844904c900c6291851f02c23d8c01d80b7098601dc3ef87eb226a04ec046850f09ce1384274854f012a064410090a1044a05cc0ca8fc520b246940cd82dd00625b7a0c2c4ad0309068e2568e7883431d3c3bf8781033b508c44e803302d1063615d91cb2c21022e0ab851f0a46022c0ab8603043a055c28f808d033a0634059900a831b0aec0c6419d895a055a0aecdb306b64c8a0abc0130a36147c28a8523016e02fc28782bb0c06055c80b9035207a40bc0ae8f770342067402081ae83431104259808d1be60aeca4b84a70b4e16742db81a12fa22c6c32d83571fe60ebc0a78f1b003e0b0416190092be240320d0c08d1be61b54b4881110cb61a04b6f818b1de1057628a8523207a147c817851b206a37cc05b80bf0a1e0aec301803d02ba05cc7f2819d088212cca4b84a7163652fc36a96910be2068477a82b11a510686b6f801f29b214320aec5150a4640f428f902f0a3640d405b80bf007a0aec0ae819d8d061abc7ff923f034105763aa84b32076525c25385bf0cf2049a0abc2bb0a3e145405b860302ba067489797fd02ae068c062954d2292415c0b58367070a570c870842d2209068ebfe85150a3e39cc05b860303464dfc36a82092fc1068e7398367070a0df4ae190e12fc24414a5f81a3097e453c0fac0412631068e03a84cb09fe01547af4157811a39cc03a86830346167c0fa90e104660d9c1be96510666201434b8157217d08ce73981f526fe1b5430f97e083eb01d40a5869f099610ecafc41a39ce6553436a81a321c20e14356832083471b6412b981102d506760ae851b0a2a02dc05f85a9094e067489b91250882525c020993d0d06000403b87dd248a097c92e820b21f249a485b419d894e16a428d8515016e02fc28781a30d061aac35286af033a39ec8a990e7064201041b3991b00ed067628785150a36068c24b86a50d5616a4aa68603113a1d2400c415d8a36147c28a85230a1e180c0ce40138a36147c28a85230a1e180c009815d207a067689f8f7922ba068c2d484412a9a12cc44e874f0ea6265c1c286b482bb004c0ce83fb0a3e148c05b80bf24a612b425c91352142454402080770fba4914112927902ba44740fa828121ca08cc1b3957504a30a34861423384a24bb2112c51f0a46043c0fac1731f890676009851f0a46022e25690328027147c301808b033a004c0fa84ad201507d60fa821d895a40b20fac2bb095a06360c6900724d205847f882c31e2d063615d82bf057a3c5c0c38ff08027067404580750a36147c00981eb031a12b4887418d8576063493491cb054107ae256912c831b06342569546831b02341fd925301e64c1c25681eb2101) (q (ReplayFast.packedGroup 6 0x37d413d80b30fbe4e1a059c0151ca6038c73b87470e8a1ae471d92771d0a02cc72293192b160d9c0818164816714ac97f4093802a394c071875d0ebe1d8413d815d029a38ec6d982bb03224e1c08187df2b161fac7228093059e371203fc7470e8a460a038c295005d014e01782951b5d00be01784b91cb10116172991b270d00be01780151c8e368473280451cc64e243ee888d31ca12b472d40459b4200bc13f8001095e005472380e31cca49dc72d402f802a00bc26182a8805f12b42958307005e01140298720808b3f9c2dd864b02b500be183821504fe12b400a8045005e49a47238da11cc636f471f82bf05c61cdc95a402f802a1e9c01782da808b011413b80538d0600547238da11cb6397402092c4808b11343d2850b0eba1d6c1388e631b7a39742788cb08087010401f8e1e802b0d340228761008600540ff841d000602ca00ac04301f60054022829d00a60a6c14282911b42000470d8207007e12cc26184bf0c7e01fc72d8e5f1cb239842ca80e5086637ac0fa810302cd014e022875b0ebe0c8a021c01500860a6c14e8da0808701d400a80450536056a00ac0450f4a1d743cf875b0ebe1d8400a804305020a3414c805300e205340528dcb1b9a37246c9803f01c205c403b834b0fba03142e492451ba656c4178836725a64c7c6eb84ad0ca101c600a80430532014c14080450f4a1e7c3ad875f0ec2064407b8d9900e255346ca8129022206ac2e487c71b221aa431680ff1b4a132c6d5865101be53542888da880e3010c14c828101ee367400a8053008a1e943a387450f4e1e7c3ad875f0ec261940e296a500e203c46ca85c901fe19440bf86b50a6e202a0bfc75d0eb61d849a98da70d12266c15980630e1a057c62040ff9b3a1d743a387450eb612b40e98da681ef064400a80430532014c1468281008a1d743a387450eb603dc7008e0302fe01c46f180ff1bf2070c0728e11095a38340e9c6b90d1204c44cd41c38216074c193936c81ff01143ad875f0b9201c46f187612d4a00fc10581910f4a1e7c08881ab0f8e36dc3548e0b25e6036433995450fba1f7c70792450fd617840f280930ca2382415d80ff269d05fe3d287a71b92070c0b7954d1bc503de00a80450f4a1e9c0b8817301ee070caa68dc681ef0054021817101c2064414c8053051a01143ad875f0ec25a940388de50b924db43ee87df102a1fac07b811103561f1c6da86a91bda19cc99695451be65b5c6f840f783221e943d3875f0ec22f6c6f08103039605fa038c7a50f4e1d7c3b0954d13d1014e02287a50f4e1e7c3af87611c2636bc03881731bea28b4aa6810f00a5010e3ad8e63002a0114021815b01ee0a0c00082cd13360bdc17942cd808a398c021875d00c605ac1994043802a01140ad80430e8e1d1414197813241056e70387a50f4e1e7c6d0815b02e6550c19c40158e8e1d1407d82cd05e60054341849b1cb61ae4b898279050614ac2988e1b1b42397c3b58e5c802b03ec166875b1cc60244179899b05ee00041418da1008a1e943ae87a70f3e1d6c3af8761024e0ce420d80152a8605346de8dfd1bd606440e9810b25e60c9e3ee881502fd0bde34486871cb614d473242f385ee0352166c75b059a1d74afe42cd85021d6c20e82d306ce077c185875d00c6090471d89151102494c73f82cd05e20bcc2018a79272907fe07d81fe864707f42e442fb8f4a1e9c3cf87611b5e384c0b98171145a02b46fa42cb912e068a0adc3271bd501c60b882991b5d0116165804506560a041428e6328fe01c4191815b1b4209e470d803f25b61a0c2c687470942396cb6a837924fe397a165c0710e8e0b720adc0710e8e0a0c14e976481a71e943d3879f02e605c419c92411bd502ce3d2875d0f4e1e7c3ad875f0ec2053419d404580e21b640ad948d00e21a0c2c687470166010c19680f701e21274bb2828104f2397c6d08dbd1c36396c022837880871d1c3a280d3008502cea4687470e8a03fc05997ef0659056e17d815b063e0fe20adc15b05f64c4a0adc07105f60c7c1aa8e570f4a1d1c3a2874b0f4e1e7c3a480490786056c1658e1b06ae0d6c1ae82851cc619cc72c988d24fa4dfc2d9435d8db20a9a1adc7470e8a0a0c14e8a0a86af1d743ad892f190d0d56024875b11c10d2e3ae875b0ebe1d846fa80a51b8d0bee98e807083131c740c442f78e961e9c17d82f7078101c6038829d05360a442c68e1b1b4200fc03fc4c3097e12cc72d8e5f288a3962038c75d0eb601c450b807100fe1d6c38e834a83133634732407f8eb616ec038875f0ec20d541ab818900fd0c9e6d081711c0d06263ae875b0ec21d7c3d381270f3e1e9419c96a5063e0c9c038899b069a200424c8e5b0d121a140008e650dca0a0c0c4949107450d5e3ad835500e2266c1a682811002126438e8e3286ab1d743ad807116f90d2e6c68e84859b398c1a582992aea36bc922803f0fba6432038c75d0ec2024438e8e8506aa0f9c17b8e2506b60d5c35d83671cc61bdc3758b2304560a041d382991c7636bc179957510761fac4788dc5059a01c21abc3570e161bfc6bc435b81221c74742875d06ba0d6c6b4435d8dd60d721aac75f01221c7474283550d310d763788d7c86b7186c6b5435581223914371835486af28d46b843558ec25c6c591434d8eba29921a5ce25051a398a1a4c5f3014e) (ReplayFast.packedGroup 6 0x17c01780150eba1d6c3b080831c9e037c73f808901220394079807104560af46bb8e43062245bc1d38c8680e3005401780713166017c3ae875b0106037c73f80e501e64db43f2885704f6393c3d3875f0ec203f416f82d722de0dfc0f78e671bb221440a681b31c21039601780831cbd037e1448e5e81070054038805f0e961e9c3b0808301be0a2407282bb01fe45bc1d3837f070a0f0c0948e531c4a0b0c6e280b903621222094c0150eba1d6c3af8761012207bc0948de91b9e05c40a681a71c0904a63ae875b0ebe1d8439d8d7719265e8c70e8dcb07fa05340d38e0081ff0aec144875d0eb603fc0488b7c81ff00547298e25057a3912072c0df0512020c00a802f00e262cc02f87a701ca0fec1d3916f05ae03f47298e251c8a00fc17193153155039606f828901060054038805f0eba1e9c3ad875f0ec203948b7837f070a03fc04880fd03de0b7c095873b0252324c6e58e1d07fa41f40d98e00825700543af8dcf1bd241f40d981711c0904a63ae875b0e7619c46bb40ff802a00bcc5980651ca638947348df5007e0b9c0ec81eb1d0a570c73e85110401039606f8289002a017c3d3808305ae03f4072807081fb1d743ad809116e1039600a8e531c4a04ac38e8e8481bf0054041805f00e200bcc5982ab0d7e00547238e1b01be0b149b687e7115600fc00a8e470eba039495d80bf05d20b9c2a187d926c1039600a8e470e661c7473240df9c36005472380df002a1ce472340dfa6da1f9c455803f0eba1d6c3b082971aee08ac95d80bf0dee150a041c05f04f609fc73180910eb60622038c07104f63682038c05f010636bc048875b0eba00546cf802f1b561cec6bb8a8d0ec2022407587a70556366c03897a304560b7c16b989f22de36a41bf83850a22368c6ca82e703b2065202fc0e501be1b6400a802f00be03f407286830f4e39fc0ac8e850d5e39dc2658e6304f603fa02fc0fd01ca00bc094805f0d461abc73f8e8502b304ac712827b1cc504ae01f873305d20b1495d405f802a00bc09498b304d603f407286830eba1d8436c8e7f1cee132c2899283271e389401f93870fba1f7c44687d52c7239f4c4f91cb1c8a06fc02f86eb046104a607280de81ff0b7c712989f007e4e1c73e92e924b503f607280150db2394a078c1d903350396078801501ca09ec72340f181e200540728d9f005e393c35f86831c3264443f282ab11a203f2078c01501ca00bc39a8e4e81cb1a0c01780e501e21cc439d8e810d5e00bc35f8e7309960054c5980f3007e4db44bf87df1cf61fac298989f1b8655ec27494aa81e30394341802f01e20ba407f827b01fa0054c59868311ca234c44687e700ee4db400480f31c4e23d43578e2081ff03c4174868301ca00bc72f80ff1cca239446986af111a1f9c72d990d001223d2078c68301ca00bc3ad826b04e21d8414b801531661afc3ae80f101e603dc15580ff11d2234c42987e7062e643497982bb007a003207fc68300d903de00a98b30eb603dc07ec6cd0d9203ee3b0870c81ef23a4429831b07f60b4a079ce2304f6397a078c03f270e4aec3f2822b13550396138875b0ec200bc6d5873b052e03ac34182570eba0394bdc80f10d9231146bc88e90f1a214c484891522f6219c0e4975b05ce0c6a078c23526263682072c02f1b561cec00a875d0f4e1d6c3b086cd1aee23944468da104f6366c03897a3094e0b7c6d3989f2c7236a203fc6731c0101c66cd86731b4900be017875b0eba04aa017c02f002a01c425684b9098601fc7378daf1ca639dc9c387dd111a03942c695c7266e1a0c28f85211d064ccc74240e5898636bc01784b900fe005472993870fba2234038875b0ebe039431d85c881cb12b42618e77097239bc2198e830a3e123424586830b2a37d4072852b26490396341874b00a60c141c6937f22de56a2038c071098636ba06fcdaf01070a246d0407180e21a0c00a87470e8a037c25684b909861ae473b97131cde394c183843301c64db43ee87e5111a215c24696390a3e39f4741808d02b2020c70940df805e130c712407180e21c7401784c3002a36bc7298e251cd23a0c74280e3007e0b9c0ee8523040103166d28da71b3608146ce4093802a392c7268e19040a38aa038c74b0f4e60142948603005e0054038807f098639bc6d78e531c4a39a407182e7012603f4320855709d201dc3ee87df0fc2223444187eb2af637147f38e7d095a39dc26f88752c7243c40ec81d50ee6597a049c0150986394c6d7802f1c4a038c038807f1c2601dc3f28857054a020e00a8e531cd20ff417395c501ba39146e282ff01e6020a03fc0431b4a012c6cd4071897600bc00a8daf1ca63894071803f05f60564320890d00ee13a428187df1b8a1facabd402f897200ba029ce3331c500be02986bf005e1d1c3a284ad230600bc02984ad00fe1d6c3af876104f6024c031899b016636cc0a6810f00e1024e017875b00a61d7413d8761095a01fca3f82290f4a1d2c3d3875f2626024c4cd8e33016614ac6d9815d029a044404e832e80ff1afc3ae875b00fe049a059cdd70d123732049c7610eba1d6c0448127168e5afa038c06328fe1afc3d2875d0e8e1d143a5875b0ebe09ec6d9815d0d720e7c088809d133638cc29582ac80a712b401780150f4a1e9c3cf805300e2394c7378e77008210cc0498a2d02de))) (q (ReplayFast.packedGroup 6 0x6c01780170106017c39c80150f4a1e9c3af87611c6e38446ec8e23029a07841b3802b13ae00b60b88df28027008400b808300be00bc3ad875f0ec200b471b80131bb2053402281910366388c44a8dc28027010c041802f00be00b471b82e50042005400b98b30eba1d6c3af8761007a049c03b8e7f0fba1f9414a8815248a215c711807103c20d9c3ba82d312220fec2068191062a03747338dc332b60da40d48dff020e07540fa82010302196426880130ace4d7a021c02f00be00b471b8021002e020c3a3875b0ebe1a0c16e8071008a376402185c8808b0054c59875d0ebe1d840a6815d032206cc15d80971b85010e3ae875b0ebe1d8401e804506ce0b4c0fe8910805b020c39c801a804300bc041801b0e72397a00dc015005e005c041805f0036008415082a904521b6400080152aee397c703802d00ba034a016c7610eb60a5c3af8c930562323409a87672d7d008600d875b0ec20a5c00a802f002e62cc041805f0eba1e9c3cf875f00420b9401683fb074e10ac18d80c107be214c19887e124e64db403b8007007a0104c5283530eea216c433837502e238046e48e0b2d4a05340ae89dd31c100b6041802f00be005c00d802105ca1d6c3b082970ebe4c4c1b381e1008600b402e8c930562090409a9656805b1e943ae87a70f3e1d7c3b08e01052a384c03198bd1b925a940ae82bb005a4ad4c708e0a80bb1d6c3b0829705ca01943af822502e20ff402e8a0f2e3633ca02ec75b0ebe33c40f98d630b7634842ad92891b1d010e3ad8e111c4605c414a8df31cfe0e040318e6707fa324a010c015316638dc7018043004201dc3f28857120e38bc989838102e2379a021ce03002a1d1c3d3879f07f610acc5d802100ee1f943f3885711560c6ca13890f017e38f471c854502824ccc31682dd038100863ae875f0ec200e401e8041007600fc6e68e311b72385c0a7814d0172057443793008037005401780173166020c02f875d0eb61d8400d802107f60e9c20680c1012a0aec02e8e2f05ce0c6c42987e125e601dc01e804280bb1d743b082e50636214c3f0927326da4bcc03b8007007a01746e58dd314e20db40b28dc6812b0054c5980650f4a1e9c3cf831d10a6213c3f0927326da4bcc03b8007007a010c17291b300ba372c6ec8dd3052a0db41288a2d1b8e376c05985b102d501763af8761029a49040d98db503ca36fa021c75f0ec236e404a8dcc8043077c00a802f002e62cc041805f00420a9435f86d900ba010c03b89bd25761f9c71b80bf05d20b8c45585431c7a38a4ae184ed1c69010e25f804280bb026402e875b0ec20a5c3ae875f056a1be4485891519be32146bc885d110252a40f0977281330b1470b40218036017c3ae875f052a008471d809905764c4c0ae8063317a373204cc01b052a017c0108e3b005e005400b98b30ebe1d849898063317a37340a68191036636e404bc03b286e4bca010c01b002a00bc00b98b301060b94010831710a61f8493980e510a90086041801b03be1d6c00b802f0eba00842c182e50eba018c07b80fb0d0e32146bc979f188900863ae8761057629c404c875b052e0a543d287450f4e1e7c3af87490df2337c5368021026a28b202ec75b0eba0eb200dc015002e020c02f82a100021d6c3b082970f4a1d743d3879f0ebe006c19c803d137a1be451b401b8eba1d7c3b0805d029e053453881b30576060c6de4017818a364c06f80a51b4a020c02f8d9d05ca01a40178dab01d61d7c3b096a5029a064404b8dad002e36c428b80ef09d213ac27a8da91b2245fc2f083af0366172c6cb8103021e6204921401781e600bc6d5805f1b3a01a404182e5014a369406f80c51b261d7c3b0814d012e36b40c88da10e8e1d146d3865d0a26005c9998d911b4606cc00d8d9881e700bc6d5805f1b3a01a404182e5014a369406f80c51b261d7c3b0814d012e36b40c88da1002a1d743ad84b30b420a942e4815d0c5a18fc15d8d990f7a61dc6d140ef9b4203146c980df0106017c6ce82e5005e36ac075875d0ebe27c42a182bb114a22a40ae927310ae366c18d848107f603961b39312812f064428a82251b3206cc6c884f5008e025a062c75b0ec2037c14b808300be36741728069005e36ac075875f317a03bc0728515018a29e40ee81ad0df60652062cda1014a017c3ae87470e8a1d6c37e81f9018903963af80df0eb61d8414b98bd01de3684052805f0eba03943ed80c5824e36bc2598295018903be09a8cf281cb037cc5e805f002a1d743a387450ec21b6435a8daf05521bf43ed870d1af1037e041802f0e7236aa052c0a5314600bc6d580830eba1d6c6d7873b012214b2052c05f002a5e4a04ac1b30299020e01780151c9e367cc59805f1c56020c3ef87eb0fc21f7403280150f4a1e9c72380951b9e05cc0b78e051bd2037c05280ef05da392417882511ca24c7c981863f074e5b92052c0151bf6373c3d2875d0f4e1d6c3af87611b76071c0cb80a5265a394c25f8e4a81bf00543a395a3031e64547248513035e394204ac0150eba1d7c3b096a5029a064406f8dbb00764cb404a8e4b09d2224a06fc75f0ec2053400a83af0366043c70281711bd1020e00a875d0ebe1d842588e4b26da4bcc03b8e191b7600f46e78e4702ba5a940a680a7112501c602f802f002a36ac71b8e4f1c4662cc30798a680bf) (q (ReplayFast.packedGroup 6 0x13ec4cf402d82361e5400a84fb0f89006e15d8794802b00b42e08031008a0054b8d8084802b50ec022801b00860054016803100b2079cb8d803d2cee305423882410d52242c047964e808b054c0184043802a00c402c8249005a2714120890b1046011455981e70b8226a40cf81a502fa010a022c031005a5c6c2e09786806300b42e39458802b00540188c76808700541248b9b10061e3448a888108020f7cb4c96ab058e2e34a788b1e807b5c6c668402f81ce0652016c02f005a092410c943b002a31c4b3b8058805f092401e8b2300b200b401e943b005e00540218c75066207b41f2972f10be21e4114917b2ace5a5492a8d3a808700b4a1d8015008659dc6394043ad3600f6a1d802d04925a3400a83d9007a0f9402c403d83da100443d885d291500b60168c350dd230ca017c015005a0124a2c402d805a00bc021402d8086005401880431a5600b402186f500b204ec01e805307be0c4c1a194ef2d021df40224053801663340f6834308024af443c86e922f6350c69d9285047a1b4432f806119f500f60f68b6312de00f41ef92bd04362d7201ec66b0efa0d0c01e83ab0f4624741cc404587560e62021ca49005a351c021821b2675010e0168d470756005463b8d2d15f207b402c8d3d1a821c743858203211100f6a748b5a80631ba463a402dae8a00b4a1d402f8dd22bda016c78704921e5400a87bb079e0d1402c96e1005a350466a9343148100b647f86e919f616dc0a54015802a1e52015c00b2319005600a802b0f720fcc116402bae8a00b4017802b1a8100be017802d0c5a0dc2015c02d002a00aca2c8241121245ec02c971f125234f2017c02d0056516412480f90b6e00b4015816128b100b600a834307e65ba4b4083630056516402c88ff0e4d00ae30e80148043015446b401b825a04d456d4015803600541898021003609240158ab3066e2ed2015c02100361ba40a540218056008400d8091005a07ec13781230dd200bcab08c32805f0164124821911fe16dc5e1402d938e08a412486f3175249b4605402b80360c9437a811880432714618809104922f44579812d2ac1006e00a801b1a8e271469a401b802a351c00d8c3515f202440cc8156803709245e94015849217142e385bf00b21c5c00a8087004200ac00d855b0b0222bc46b88ad116e45ec3b7860b281a4cbcc2c85990c6618c417a93570e565abc03581cd01d2061c0d6402b80420aec2e285c70b7e005404382490e2e307c67a8ae9066226d40f480552916260c407886309f2011c0bd88b311e216043f6855f19fa222452640218b8a171c2df8015010e016431282490e2e05341d9802116aa158c7d940218036182c7d9401b8036459200ac05904920054559401b87b6022a00bc6eb2d3500562e285c70b7e2ed410c83db1785004e07381d10329002e01080170026002c14980148017006c00984b52e261e943ae87a70f3e1d6c3af8e63024e002c19c4015802612d4260801b002a00ac74240158036004c25a97130982131400a875d0eb61d7c09382870016014c1d08dcb25f63752015c0131cee39bc7128287040a38ea00bc0170036004c01580212e261314260802d0c5a16ec31f802f008a010c3988031007a382a021c0150eba1d6c6f48e4d02621a144cd4031808a004c0188deb1bde37cc14387fd1bcd00c63ad875d024e04c4018899b0d0a39aa017c01b002a3a146fa8e531cfe39dc7098067039a0ba43b480eb0a2622ac0d1402d804200ac00d97130026005426284c10eb61d7c2e4858d005e077c07a8207005a3a146fa8e531cfe39dc7378e6300ce0ba407585132612103493080f11cd100b63ad801300ea1d743b0812715ca0224016817a805f006cb89801500261e943ae87a70eb61d7c3b0802f024e01140218e6d1baa392c6f68e0b1cd61ccc289814d05d2019c0e682670725011600d8013002a39547408df71cca385473c80eb0a260734143985f1c79010e00980150086391c14382930125010e3ad875d024e0ba4398803d01ce00c46f7868504ca078c6ac403d802638447068e070a2610cc342829300fe6402018c0670e620ba400987a50f4e1d7c3b080e7039a09947398dd70a2e099c181814c805f006c00a8e851bea394c73f8e771cde384c174851700ce03ac98481cd059500ae25a8012802f005c009802b0992006c00a8013098212d47358e771c9a39e46f78e751ce600c439882e900ce076c07581ad09ea099c6e0402b890a566c3ad875f0b92004c26080210f3e1e94328802f090a006cb89959b00261d6c143805313360acc947878d122620440158df50b2a3a0a017c01b002a39946f58e611cbe398c72c8e4705d2076c0758264805b0154407401b8026006c143829f0e8e1d1425a873e8057004c260801303be01d43ae87470e8a1d6c26284b50cba049c0bd401b802600543ad875f1c8e006c0108e63098a12d42608e5f1cb63964075873b0b9216349849261114a13cc78240218992004a00dc01300361324731401b802a391c00b8e5f0c5a004c3ae875b0e7612d42608e5b1cb21ff4000827d1c3619cc0488d76802f1314009c01b005e005c041801300421ce40b98e108043004c010801b005e005c041875f0ec200ac14a803d1c223764a20810f005900f63d287a70f3e1d7c3b0873b1c2628b4a20810f02e237d2015c0130042) (ReplayFast.packedGroup 6 0x2ee45228bc081eb01cc124877b295e2f8a079c3b300e503c61138218816b239446992450fce097c05a807681df2d945908b2f15463cec5ab40ed96522c645a18b411e762a72075c15f056503a62e2807281cb024cbb740df8492080c082814d1f090206039877d010103765e58ba117f6029c5c9408181ba0ac409a8081145503760f9812519e6036e040941281a3337c6888c8517ca18246bc401780e6361464682b30c16029c3b78c4d0efa00c43d180d107be005a069c2b31872182c62840cd8b7e01ca065cd010de2341a064c6d700e5031e90c853e818b1a4489d40c38ede505c90f40a5823e0292008c3d701220042060c2b30c22121a05fc209126102e6049801481670cc43b88f06815f14c412d40998b460052046c0af226d01f6048809307a201f402c8015011a1d4c22383770aea19fa03ec0930122026203cc5c700fa171c03c40b1a02e05b484140afa276173482740a78c160f9412a40a58b9615ea04fc5cb0c4d026e2e584e2802b179400a40998bce005204bc5e9002902562f580148127062c00a40918be60052045c57100290226c0582b8810f030c44c4047808e1f2a042c6890005020e50291f52435000e00186ca80ff000c3674079800601e413795fc80fb000c65f4073800601cc65f9191198501e60018cc280e7000cafe4071ac6e343a02cd7c50029010e1a1800e80070164021800304720ada02cc0590087010c11c80ae80cb2cd437a8c5880c7079c09681b880c304bcb7a949a80bb545c00a40598006330202bcc6f0dd231b2005c00b07d1014e0058320809f002c1364049801602c200cc00b00310116005918a8083002cbe8403d80162faa01cc00b2da500de00594de806b002c10f402780160b5200fc00b087d004600587aa801f002c3ac40038b8a003c00185c1003e0514008401f88de17ec2b6801e8023000c2e08011000617ec23785c1304a003c0138143027a1fe42618919013e032c1e88ead00e6570416d402788de17ec01a801fad760046053809e8007170400785b70c4a000c01b856500220b4c6af820321090046124800b0b6e000c0138037001e15942fd83cb003e2874a5b846f002a00e420780112b3a00f4b5d40118ab21d5c1e1817d0ba2230c46b86f1002100e6001846f0b6e05440078565066a18942fd9127203212f408981b7007213142648847227645049a4873b222500e60058015230e3b748af81df25d64d8c02088f90c56444c174870701c60802013c00f0b6e1894124802708de4682013c5fb0dbe009cac34037801617ec0018037296e012201bc7a3000616dc61686bb0bf611bc00780150f7602443c4890b10ba230c01c828b006e244c46d890922f6024419e8391008a135c6aa9229161101166888b831a2900e6007824902ee17ec23798250e362874b5d805701720bac8d0807c806f27248e385390a0a13342e7916b0e822f1cc148aea803f2f9c6238d531a263cec583400f809e00dc022823b0b8211bc00793910bf6007c1ea89d5139615442a4803907060d64b1e4037801617042378037009f2514022c0450b82027c00580450b8211bc01bd533006e1af2022c00b0b6e000c3c282490b8211bc0079391143a1c6c022804f23420fa43fc80530c92130cb1e82d3026d013e26c85b708de17040228249001e17ec36f98093006009a022c249001e02e41b040398ad611bc00785fb09fa17a412480b8806f029c1ea85fb08de60942a4800f06920f8409e8329006d004651f8d628007170400885b70bf611bcc1280030b8a007e00580648023004400f84c30ff1007e03885b708de092400f8a1d0172015cbaa846d01920d842734011808a007c1248071143a17ec23798250b6e004403080570fa20e1c265804f2e620172008c5b70bf611bcc12805900c6000c0388203003e048c1208913102209242be84e90ff212b403c840b0292033401c817b212e3ce4008909e80f31fe42a4846f049201c450e85fb2d76007c2db8082808b007c1248071143a17ec23785b7008a01e403f87f92d761524041c62930e901fe124807108de17ec022801d003e045438d87d12e960e1c265837f00ba063451e407980160924038846f0bf6011400e801f022a609438d8a1d0dbe1b6426484c313f23be43fc98190bbe5d2c1c7404580e2092400f871b0b6e17ec23798250006102c0a489f900f2026c02b936b0ff2130c1bf401f849201c450e85fb08de6094007858b02ee5aec2b780450986141427380c922ee007c099824709b1007e00f8377015101162fd846f0b1615bc03885b7304a016403180030b82080c02284c502ce1222022c5fb08de162c3a785b7304a003c28291b5099601144f280da80e317042db85fb08de609400185c50bf6002c04f80658f764ed2001c249000501863ab835f00ae567202fc6d92e05017623785fb0b6e12b412740118022088a02cc46f00b246842e295fc80b3171465f404587560a4c8c7846f0bf60114afe404faa86059c2b7858a808b01143c383a70b821eec9a1404580160e9c03a8241122620443d185c1304a0114029804f09921a04143805901b6162ca7a82d129c1016609181bd098e05ea029c4c50ff1011606380ed04e9010e12482ee807b015c05c863680631df43ce402d8ab60b24a7d401b8dc2014200bc1f32821005600b802d1a6a00b400a801b16c2)))) (q (q (ReplayFast.packedGroup 6 0x924025862d028e00a2011c011002a012c3168089004602441e896e4804718b4303809f00450226008807300020eac3e9402380223f2481c816d02de4294a4f8eec802b01cc008801502460924025862d000205341d5807b2f661f4c048809307a2016457a822f30f90056039800107560044124814d0096048c03d8091253a5a9431683d100460fc4049976f15ea1d5c00a80730022539c20a407b94be2e2402080758ee2469a02cc011040d012e12480f30431011e1e880930131010600882b107ca2e2201dc083155d009e3748c26801b0054bab8096801307041e880c6800b1adcbbf872280030044039824900023b6c2df86e10b8e44f4a3f8005001a080ca7386290322002489d8027202e1a9c0ed81a70366413c7a985c5094e042c01d96a5224a614425180470fba1de489b88150f3a0604423864e804f0044039980b29ce05acc9c877d31b2085c01e400d80e616fc12480011db6420c0b9823700ea3ec4aa685c52d8a043c0a687a10f462f6a002c0730dc209240008edb099600148418173046e02b47d84005802201cc89786e1227a0014342913f0d06171c13440098022000476d80d701b203847a99083011206cc353400580e600442e380010dc21714013912f099644f4a3f8edb001a19ac238800311ca234c44687e7000a1234004985100ee3d4c06b80e128e2420c20582fd011202ac0d48120800b01cc370913d0b8e00042e28027001a19ac00188d30fce239c40b84cb08e2064489785bf1db602f405b851f0a3201dc89d9137000a1a44bc48181209d009e008824900023b6c101814d210605cc7d8400d80e6004400086e10996092489e947f0b8e16fc76d800d202e02b47d881732106539cc05946902d6059cc9c913b00b26364060400d80e6064400086e10b8a092476d815502e21a9c84181b32d4a0e8c7a984e901b200ec9a69850800301cc12480f7210603e480b80b1039a3ec406686e10b8e13042e284b5227a01ec892951f2d4a4a7489781910866040c088904f015e023c7a9804b2222039c046827d00021a2417280c504ca19ac89f800d10de009c167879121f2010429994bf29250236039904f08660644370913d0b8e42dc1518673018a1a0c342913f060e1c949fe8531011a0162062c00311ce239440b888d055e124c062404b80e610cc370913d051e0a0c85b80010ce6012c34481b511ca000a047c0730492033437085c701ee03e40588fb10b8a01ecb5284b5225e547c08880af011e0f441c940af80e644f43d080910bfe1e7434887792276023406080af0d0a44fa07cc0730b7e01cc008824901f23ec40aa80f72106553482781cb01d21b842e384c1096a44f40789125225e07cc0f882b100ae04d45d1987911f60bd413240f980e6043c2e2951e81ef01cc2e380f58022527a03ac07300ea05cc11b8fb10b7e4bb2076cd650dd2358206dc5c300e5020e06d80ed0022092407a8bbd01e60ac466b81ed01b6020c2c6820302d605340af8f6b0dea1bcc54c82c10de2464416c40f581e6094c04140f38b8e01ca06dc0730b8e00441588cd703da036c0088073075609240a6820327a23e1206dc0730022335c15881ed0756092406d814d040618547c240db80220ac466b81ed010601cc1e783ab0efa163406d40ef8de2006a041c01100e604e41588083019a332c5048c130dba1df448283ab0436333466b82b3199e07b495e83df0dea1bcc1a195d5169a325c1cc9815041903b660d80df8dd23062041c011056203341248bb32cee333a03cc5bd00e501461d580728037004438c80de802301cc1d980730492020c03c80f50b7e576c3a6801100361bd437986f101de5d7c076401b803601ca008c0730b7e03d403c8083002203a40288cd7199a306c79d8ae280a301cc2df80f500f203dc0288c3d18b20f6c614405180e603dc370805101d200442df80790662094c4c18b59089a1be407940f780e6020c00881350b7e03d4566947d15e103ce04180f5002203cc5828c45030a344207ac61d00e5030e38180c28173024405c40eb8eda1dbc15940c7818e1a44048809307861d5c04b40d38dc201ca041c0730dc2020a052c6dd00e5020e03983d700a2501c2ff82b680c30294049401180e6092407480610b8e08640088083174a2ec423980d327422eac3818bae81a701cc124808300c2171c10c80e9174a00445d883db155a11cc305855b130e03d43cd83a9170e057c46291d130f2145c45c88bf11760fac1f688af1186204c46c9839033a068445092470a86112c90f8633260a1cbc049816b1fad020e12487be802301cc12480e901ea2ecc0308ba70022113422980eb178d0046039824901ea2f2ca0e80f5056601cc07a82490b8e08640748bb300c22e9c29e808315621edc5e6867b0c0e0042030c24916461ba4039824900c22c8c36d966c80c3034c030847101e5018603982490b8e086407a80e9178e2edc55b81e900c218745c740f380e603aea5786dd2db9034e03980f5049203a42e3821901a62f2c5de8abd03d2018430e8b9281a703dc079807327420924074814d0b8e086407a80d315622ae437086c11f6a2b04534847281a701cc9d0824901d205342e3821901ea1edc0f4812f1f0a1b84b628fb502d616bc3608f731f6603ac06940f780e609240748aaf076601cc12480e901ea2ecc2e382192742) (q (ReplayFast.packedGroup 6 0x341c6108055124255c2013c0e9004e304c0298ccc804f0924099806d04e6009a036c24901e608645e5810900a728641f28739076100b606680f301d202d4036824900a601dc02b80a902be00b4a7e860b07b661e480c809707be0022016c2190162025432a802c80ef014c12480f301d201dc10c8cd728de032a03bc0b500a603a405398a9049209cc00880a7026d014e07480b501e609240298c1700ee30dc6118609171d014e079831901e601b405a80e900a6020c3788c288107092406e8b9117120e74008405380ae01d40418053073a02a206ec609288502d605a80f30492033406980dd04322f345f48b9502be406c360801081bb033406e88f701d2034c05a815f28de049c80d40b580da092406680e9056633ac628946f17e10276066805680db092406680e9020201b40458057015251bc025406d8202033409680b5019201b43d080dd11ee07cc07980e9019a057c80d8fdf0226023c00e80c120321814391901d013a51bc3948cf2813b51fc12480110e5e024c08c8001013a0352080c24901d203340968101026262a4099811f026f09241398178826730a41398010826307cc12480a70c1618cc46b88d5115e45ec9978131002253ec60d4131814e1c0460c82490c122c8a080c0e9019a04b412480570152182c239813102021bc403b410181d202a42ad81010e5e2312098c05700ea53f4008412f974e2ec45c380a7013104b607996051a9e1bc46ae4101819a03242b480568043008490440bfa7a204041f280bf025e02a2095c30d0e06536a094c1f30151049e67986c105b1048690c93fc823f1bc461140dd8c1a348a02cc0e700b1004600880dc8103004404040d18022034200bc011002d02fe00881d680e7004405f4031806201ca08dd79900e50466bcd807282270044c0541118022092a087c01104d1042e0088438820f004417c4105802227ba081c0110e7903fe00887d281fb004423440fb8022584a07ccd6700e503deb62807281cf0044bd940e38aa601ca070c0112dc90366b94807281af59cc03940c78022599a062c01124a5030600894e6817b1ed403940b78efa01ca05ac77900e502c60088c7a815f004464140ab8022300a02bc01100ad02a600882b0813300445cb409780222aaa04ac01118f1023e0088202811b00445d0408b80222e8a044c011191d02160088c8081070044600407f80222e1203bc01117fd01d60088c0480db1e74039405380222ff2025c011180d00fe0088c88806f004464840078f3201ca001c0730b7e01cc00080030f363f2a001c0071f7e12d402980371f523a540038fbf0002129c7de93890fca2344001803f1f4209ec02586731f3100fe343803e800719bc001405380e6004401b8fa91d2a001c7df800107561a0c3bc84a71f7a4e243ee87e5248a2344001806d0ce61cc47cc8fcd04f61a947d0805305ca3ddc131836d255e3ee2003c0371f52121400380371f52000414382931f423e64172868925a6210c46980030ce613047de403780e6171c066807300020eac0b58f7700e6004400082811f420a347cc820b006e1f7492281e51f720eacbd54037806e000414c8e95051a4db47cc40378022000414c8e9501c23d347c7400780e6004437085c5019a00dc0008fcb09963efc1d58e950616038c0038fa1054a0b942a68689068e3f242908519263e3f347e38f77255e10ec7dc98e106da13fc13183e3247d001e03986e11f963efc003800104f63e64338804b80e61b847e5873700fd00de03980010f3600dc7d4866b1f963a540258fbf000e000c3418685007f1c747e6400781c6000447288d3248a1f9c03b8007007e49ac7cc827b1f41012e039801100021e6c01b8fa90cd60eac7e58e95094e171c7de93890fca2344001807f0d061cc47e6853502d61c84c058242806f00dc000865f2afd00de3358fcb000200dc74a8281051a3e847cc803f0416012c03791951f9a1a1c05a800280df0044331404b80020a047d0828d1f32082c01f82bb063e08c441b88d3000602143438fbf326e3f3201bc2990001008e011802981062b12011cc0909f62caa00ac07300020eac00a401d80221f0200ac0cd002201cc0258249002a01049d1801d170a015c30588fb0ab618c437e88d9117661642cc848506d623b4329868b0f622e7a00ec2490096005402083e51716182c2ad863111ae22bc90f857f00e6113400a83e504920104025862d0002040411f8b8f0f32114c01b8b86802b008c00e801500963ee481080110c5a05bc0b68ee3293e4232011c01100e6008c00083d1126216fc0b140238022012c31682030022092401d8015009602245558aa907ca00a200ec0150492012c00083df00460e0403789b126fe004400083812f660bb41fc8309060a0b843e9822f2f5601d400e85a50115007600082ed070205a45588965003a299c8d680a8811701cc045809525aa518203ac62d0c0e027c82d90a51f92447c875910b22ce072c0738193260a041c034820f1036491c38781a080df0044000802307020f4405f402380e6012c124802300de023400083ab07be2e2403a8092811b01cc00883df136202340f985bf00ad02360be863911ae230ca3a809280df00441ef80150492012c316800100de00ea011c0110492008c01d83df002a012c316800100df01bc0148aab011307a40978f8e8053) (ReplayFast.packedGroup 6 0x9c005896d017a00ac0324027804e00b60058c58804f015446b887b00ee03b2012c0190016012a00cc0e9003202a41989481089a041c8d0810501f61ba40574021812602440e2401981d247bc42e887b10b645ec00c8021004a5a5431e83e519ae0ffc03c872d199900960748019004247bc42e887b10c6236c6798ccf00f201dc66b402181d247bc43188b31022216c433815f27b620c40ba8ae701620f440718cd6803347bc43188b310ba21ec46d885b22f653ec06680f300325d8c13993bd0e72348a00cc3671a16093400c401f80ea1ba4055401d987a1ba461d401b83e625449de40138026002c381870b18a5004e009870b1179004e013801b00d200b4010865506621c4c38187150eda0f9400993db004a007443d89010b22033400f401b805a008419887130e061c5401391c313a2006a016c6f900430084013c7030e160222010c70b0e061a0c0108027014e531c09580db0d310086198885b23b2219c01091c2804f3474a6385b70d3100863b687150e260084034868d04b2009c9ed83e5066221f4491840107fe57cc0e8830f04ba222437d82c5058e0d3c430885b0f9e1644086816d02e247ec119855d0ace1164026821c804f0f94434886b10ba21f4b8440218e161c0c04487030e1600840668d1c803b100400e83fe80430cc438587130e061c543b68020804b546400e951c80430f9453f801323d9007e381806c803b07340174013844221ac493887d0f66100400983fe8037195419883e50eda02cc1b9864703a221b443588e310fa1a541ff806b005d001e19889211246249c42e886b11020d44c2393da8003001c0004017802e03cc0474019987a51bc6834017802e25cc00080070089005e4a084d8801f493413981cf0265001600280988017014400040058a7a0232000c0f3001600040138271019263644608005083e27fa002c027000209c400780f90f46032400582a731b2005c1c598cf007256d4aa681170b5219240378004802f009c05b8395072e0dec1098018801f009c027859f24ad002e000800b004e033407480c9096a00c43d087a3129a09c402f81033081002e000802704920634074801b0de209240a6808f005900060668021003a003c00b80d300163fbc1b781cd00ce005c007802101a6002c1b7801d1fde00040b880348003009c00e80b700020a0c00f4001898a000400b800f01a6002c012871d00661be40f5400b803a009c05b800b04fa007e02798410085002e01380f70f461e8405b8021003a03a400b866b0492007cba48e8f00160eba01ac2111dbd008600780208067451489586732171009688a910d0ce642ba010c02701a6030405b80c501ea132c1a1803c803b003c010954d004a009c074824901ee1e843d189e90039008606080c501ea059c01984a301a6132a00ec7a1179d003e01380e9002e092425f80310f421e8c00780ad020603ba007c027097e00c43d187a101d2005c124800f0b0e10f400f806101c1003e013800f0686009c05b80a0801f009c25f80310f461e8426084b901d2005c33580b70492008401297a5003a10ec01b80a306be0e6c00780352dbd00de01380310f461e8424198e100b604441554025802e03a400fc24901dd007601084c1003a0304747401d81d2092401384bf00621e843d197a5097202dc00b866b01aa11e4980801d0686036401a801f0cd1008601380b701d2005c3358249009234ba00ec027016e0d0cbfc401780a600fc01080a5003a005c01380a500621e8c0748249004a2fec6c5808104521bb44aa4025804a02a4044870b08e5009601380b703e601c4a09401d81d2014c01f8249003a00940f9811d1646009430586090d325a9c39c88fa804b02a42398701018d00760108053007e0924012808b17e226bc0f9871d16461bfc844808f003a450c33a840a804b03a4012807d0dd200da03ed4fb115e235c45a888100ed014e03e805301d901f601f80210492086407480a503ee08a477a889e80a700fc0108027014a00c43d0871d02562844a3f854b00a61a0433c807d04f21cdc88b407d8ea6009c05b839b12665534006405389721cd4000403f804200fc68386e91a0900fe01f8d230dd2347a01fc0e9004e0acc02b80b703e6014c01f8ccd257a01c61ef80ba80a703ac159824917961c0c47c871d2112023c00e807d023100fe02b81f3004e029409a8055101e21ec0ba840112f605541ef981728050086038808501d2014c1248603003a048404a8d55007e0b640108be8812b092404a80d12ef21c0c4909089115e042c058d4fb0251021604294dd124a182c406409599ae03c40618d50810b034c029808522624504342871d2285021601384b3292e12b42538031228244e400091270f4213ac28287351969014e12482b317c235340428d6f0c1203a466d402d81fa033a013c027019a05aa013c02d01d2009c0298245049208a43d4812516a5014e0169327014a5cdc4038680804f027404a802d004e4c9c11480a50cbe19e418080f304920334b4384b9094e000406b86fd016230a40298bca816302c43cb821881630d04bac4095804e00b41808b48804f009c06682b2804f03cc1248027019a2f346858d2301d2333c02a887b0107235c03bd7630e724ef2013c0cd004d01b63858d1c80a70cc41f2847d109a1934388402781e603a4036802719ae))) (q (ReplayFast.packedGroup 5 0x21f48fd80f100f233348e7805c801303a40028001000604d405480f301e21bd48fd81f310f24af4378917b250a033401482b306022d32002c0e90002000c09a80a9017e0f9460d811b01d204d4054802301e1000606680010006001400580e904320f7c09180bf004200440068009179a0f9402b400984320024012808a801308640f9801d037603043148008801b2e5403f8b8b03e60474591400581d20004001800b023602fa000c0f3001e00341b380cd02d6005c001821900b2023c08780110032000400d902502be2f3400982b2800303a40008367002205ac81386f502de057c58e8ee7179a011426280050029003e06680e9001a000c07982190032003c9e8803b014e62e2007c0e906ce0044091801903e600745e68bb3001e5064379812e803b07cc0dd805c803303a4054808b00ae61e40b69412800b14f40029251174d0036591800b2cf9000e00182490032007405e802b1131002604880468007092400c8b230016000cb2c8009027e0f9404640098032092459182190016000c00e8009005a596408e80cd013a0f94084400984920864005802107be2c8c006800914aa007c5fd402181d201045e0401f801609241ef833f00122c8c00698c30432007c01085390a7a009c051953308c60fc2013d7c71761008607482190c7201ec46b939b17810026072875701720334004401f84922c8c00682190116047404e400d843207cc374808c800700641248219000607cc013808c8007007c017800b01fe4b2402c80e70032092410c8b23003a000c018800d013e00845ca81bb019a2f32010c701214d003607483cf00b2024406680210126003408a83ae80630864066801080074b2402e94191f263e5404d809f0aae3e347c88003099e181c3978cc6803f03a4017800b003a0f3c03980ff2592016400c8249043205340168f931f2a3dac0668011003e006e398872f0035009e013808a805f0064124808701d208640a6808f1f0e00b60f981e9012d00a607480a9182e029c665402781d202a40798219019a015c012c4730e022c8a00fc249001601fc0af8056803b09243d48019803a0064005801e803b0064012802700160072013c029004e006400586f50dd22cc2014c0270032002c05e86f30dd200ac6064027804e033400c800b185200a41e9919104c100a6599802902362b32014d49b23d6018a013c0e9004a006466b800b01d2046c0144025803200b4066802500320154304887b004e002c614402d81d2002c60d802381d2002c011887b00aa037a011c0e903e61bcc005958d004e008ca21402780aa020a012c0e9003200940058c1c804b006401680250032) (q (ReplayFast.packedGroup 1 0xc00081350bda03a40008003026a02a400280091836001c4ad80cd1999001e0748003000204d405480072d2a004c6738017039222fc38c812310d6) (ReplayFast.packedGroup 0 0x34c124800b01d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39556 : (runProg 6 (evenMask 217) (s39556,get4 s39556 0) p39556).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h93 h100 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39556 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z7224,(R u1 Z3 1)⟩,⟨(R (R Z806 u76 76) u79 79),(R Z4550 u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5438,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2396,Z6294,Z2396,Z2396⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3619,(R Z7446 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4710 u117 117) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1758,Z5638,Z1758,Z1758⟩,⟨(R Z2612 u118 118),Z6686,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z386,Z3835,Z7660,Z386⟩,⟨(R u71 Z1169 71),Z5042,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1959,Z5796,Z1959,Z1959⟩,⟨Z2827,Z6892,Z2827,Z2827⟩⟩,⟨⟨Z621,Z4246,Z621,Z621⟩,⟨Z1373,(R Z5310 u120 120),Z1373,Z1373⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5865 u117 117) u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7069,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3451,Z7260,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4587 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1651,Z5474,Z1651,Z1651⟩,⟨Z2438,Z6374,Z2438,Z2438⟩⟩,⟨⟨Z289,Z3689,Z7473,Z289⟩,⟨(R u84 Z1017 84),Z4929,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1808,Z5719,Z1808,Z1808⟩,⟨Z2647,Z6752,Z2647,Z2647⟩⟩,⟨⟨Z436,Z3882,(R Z7738 u28 28),Z436⟩,⟨Z1210,Z5202,Z1210,Z1210⟩,⟨(R u7 Z1996 7),(R Z5814 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6922 u28 28),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4301 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1421,(R Z5349 u120 120),Z1421,Z1421⟩,⟨(R u108 Z2220 108),(R Z5990 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3202 126),Z7102,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R Z7297 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R Z4634 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),Z5494,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6466,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z317 7),Z3733,Z7550,(R u7 Z317 7)⟩,⟨Z1082,(R Z4951 u127 127),Z1082,Z1082⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5747 u117 117) u120 120),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2667,Z6788,Z2667,Z2667⟩⟩,⟨⟨Z483,Z4082,(R Z7766 u28 28),Z483⟩,⟨(R u121 Z1271 121),Z5259,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2052 u36 36),(R (R Z5832 u117 117) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2947 57),Z6968,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z700,Z4342,Z700,Z700⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5381 u127 127),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6074,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3319,Z7155,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3568,Z7403,(R u65 Z71 65)⟩,⟨(R Z941 u20 20),(R Z4678 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1738 u36 36),(R Z5605 u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2541 121),(R Z6558 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3776,Z7613,(R u7 Z339 7)⟩,⟨Z1129,(R Z5017 u117 117),Z1129,Z1129⟩,⟨(R Z1920 u117 117),Z5777,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6847 u28 28),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z519,Z4195,Z7831,Z519⟩,⟨Z1338,(R Z5289 u120 120),Z1338,Z1338⟩,⟨(R u57 Z2095 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7020,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z764 12),Z4443,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1558,Z5403,Z1558,Z1558⟩,⟨Z2336,Z6170,Z2336,Z2336⟩,⟨Z3353,Z7194,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3427,Z7233,(R u1 Z7 1)⟩,⟨Z811,Z4556,Z811,Z811⟩,⟨Z1635,Z5454,Z1635,Z1635⟩,⟨Z2406,Z6314,Z2406,Z2406⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3635,(R Z7452 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),(R Z4715 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1782,(R Z5642 u127 127),Z1782,Z1782⟩,⟨Z2623,Z6733,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z395 1),Z3858,Z7672,(R u1 Z395 1)⟩,⟨(R u71 Z1175 71),(R Z5046 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1974 u118 118),Z5800,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2834,Z6896,Z2834,Z2834⟩⟩,⟨⟨Z632,Z4272,Z632,Z632⟩,⟨Z1377,Z5317,Z1377,Z1377⟩,⟨(R u108 Z2177 108),(R (R Z5869 u117 117) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7074,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,Z7267,(R u65 Z27 65)⟩,⟨Z864,Z4595,Z864,Z864⟩,⟨Z1655,(R Z5478 u120 120),Z1655,Z1655⟩,⟨(R (R Z2452 u79 79) u127 127),Z6402,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩⟩,⟨⟨Z294,Z3694,(R Z7491 u28 28),Z294⟩,⟨(R u84 Z1021 84),Z4937,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1847 100),(R Z5728 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2655,Z6757,Z2655,Z2655⟩⟩,⟨⟨(R u12 Z444 12),Z3899,(R Z7746 u28 28),(R u12 Z444 12)⟩,⟨Z1222,Z5211,Z1222,Z1222⟩,⟨(R u71 Z2012 71),Z5818,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u54 Z2879 54),Z6927,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z680,Z4306,Z680,Z680⟩,⟨Z1427,Z5365,Z1427,Z1427⟩,⟨(R u108 Z2224 108),Z6006,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3209 126),Z7123,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7325,(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R Z4640 u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),(R Z5498 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2497 108),Z6498,(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3739,(R Z7578 u28 28),(R u71 Z322 71)⟩,⟨(R u54 Z1095 54),Z4960,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5753,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6808 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R Z487 u76 76),Z4095,Z7777,(R Z487 u76 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5265 u120 120),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u100 Z2057 100),(R (R Z5836 u120 120) u127 127),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2952 121),Z6980,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z704,(R Z4353 u117 117),Z704,Z704⟩,⟨(R (R u93 Z1499 93) u125 125),Z5385,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6110,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3324,Z7164,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3574,Z7412,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z945 84),(R Z4682 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1743,(R Z5614 u120 120),Z1743,Z1743⟩,⟨(R Z2556 u117 117),Z6594,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z343 7),Z3795,Z7620,(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5021,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,Z5781,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6864,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R Z543 u76 76),Z4218,Z7852,(R Z543 u76 76)⟩,⟨Z1352,(R Z5295 u120 120),Z1352,Z1352⟩,⟨(R u121 Z2112 121),(R Z5853 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z7026,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4456 u117 117),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1563,(R Z5407 u127 127),Z1563,Z1563⟩,⟨(R Z2346 u125 125),Z6190,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,Z7200,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3437,(R Z7248 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z4566,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1640,(R Z5463 u127 127),Z1640,Z1640⟩,⟨Z2413,Z6330,Z2413,Z2413⟩⟩,⟨⟨Z267,Z3645,Z7459,Z267⟩,⟨(R u84 Z1009 84),(R Z4723 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1790 u36 36),(R (R Z5649 u117 117) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2632,Z6739,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z3862,(R Z7692 u28 28),(R u65 Z418 65)⟩,⟨Z1197,(R (R Z5051 u117 117) u120 120),Z1197,Z1197⟩,⟨(R u7 Z1981 7),(R Z5804 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2840,Z6901,Z2840,Z2840⟩⟩,⟨⟨Z652,Z4279,Z652,Z652⟩,⟨Z1386,Z5322,Z1386,Z1386⟩,⟨Z2202,Z5954,Z2202,Z2202⟩,⟨(R u108 Z3103 108),Z7079,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7275,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z4610 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6418,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z298,Z3710,Z7520,Z298⟩,⟨(R Z1049 u29 29),Z4943,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u100 Z1851 100),Z5738,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2659,Z6763,Z2659,Z2659⟩⟩,⟨⟨(R u12 Z454 12),Z3939,(R Z7751 u28 28),(R u12 Z454 12)⟩,⟨(R u57 Z1239 57),(R Z5218 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2019 71),Z5823,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,(R Z6936 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z686,Z4318,Z686,Z686⟩,⟨(R u84 Z1435 84),(R Z5372 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2233,Z6026,Z2233,Z2233⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7132 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R Z7359 u28 28),(R u65 Z63 65)⟩,⟨Z909,(R Z4658 u117 117),Z909,Z909⟩,⟨Z1720,(R Z5502 u127 127),Z1720,Z1720⟩,⟨Z2504,Z6522,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z329 71),Z3754,(R Z7589 u28 28),(R u71 Z329 71)⟩,⟨Z1110,Z4982,Z1110,Z1110⟩,⟨Z1882,Z5762,Z1882,Z1882⟩,⟨Z2694,Z6816,Z2694,Z2694⟩⟩,⟨⟨Z491,(R Z4110 u120 120),Z7802,Z491⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5273 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u100 Z2069 100),(R Z5840 u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2957 121),(R Z6995 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4358 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5391,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,(R Z7178 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3609,Z7418,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),(R Z4690 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1750 100),Z5625,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u54 Z2573 54),Z6630,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z363 71),Z3806,Z7631,(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z5026 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1931,(R Z5786 u120 120),Z1931,Z1931⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6884,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u12 Z551 12),Z4227,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1362 u28 28),Z5301,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2121 121),(R (R Z5857 u117 117) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z7042,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z776 12),(R Z4466 u127 127),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1579 u29 29),(R Z5411 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 Z2382 126),Z6210,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3378,Z7208,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R Z7254 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4578 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1644,(R Z5469 u117 117),Z1644,Z1644⟩,⟨Z2425,Z6358,Z2425,Z2425⟩⟩,⟨⟨Z271,Z3661,Z7468,Z271⟩,⟨(R u84 Z1013 84),Z4921,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u100 Z1796 100),Z5709,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2642,Z6746,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z427 65),Z3868,Z7712,(R u65 Z427 65)⟩,⟨Z1206,Z5197,Z1206,Z1206⟩,⟨(R u7 Z1990 7),(R Z5808 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,Z6911,Z2848,Z2848⟩⟩,⟨⟨Z663,Z4288,Z663,Z663⟩,⟨Z1390,Z5343,Z1390,Z1390⟩,⟨(R Z2212 u44 44),Z5970,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3116 108),Z7090,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨Z35,Z3498,Z7284,Z35⟩,⟨(R u84 Z894 84),(R Z4619 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1689 65),Z5489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6438,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z3718,(R Z7530 u28 28),(R u7 Z309 7)⟩,⟨(R Z1072 u117 117),Z4947,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5742 u127 127),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2663,(R Z6783 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z465,Z4058,(R Z7756 u28 28),Z465⟩,⟨(R u57 Z1251 57),Z5240,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2030,(R Z5827 u127 127),Z2030,Z2030⟩,⟨(R u54 Z2894 54),Z6944,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z692,Z4334,Z692,Z692⟩,⟨(R u93 Z1484 93),Z5377,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2271 108),Z6050,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3306 126),Z7140,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3551,Z7382,(R u65 Z67 65)⟩,⟨Z932,Z4667,Z932,Z932⟩,⟨(R Z1733 u36 36),(R (R Z5507 u120 120) u127 127),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2521 57),(R Z6538 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3760,(R Z7594 u28 28),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),(R Z5009 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1898,(R Z5771 u120 120),Z1898,Z1898⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z6841 u28 28),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4119 u127 127),Z7822,(R u12 Z497 12)⟩,⟨Z1322,(R Z5282 u120 120),Z1322,Z1322⟩,⟨Z2083,(R Z5844 u120 120),Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u125 125),Z7003,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z722 7),Z4425,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1544 126),Z5398,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2323,Z6150,Z2323,Z2323⟩,⟨Z3339,Z7188,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3614,Z7437,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z997 84),(R Z4699 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1754 100),Z5632,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2607 u118 118),Z6650,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z367 71),Z3823,(R Z7647 u28 28),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R Z5033 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u54 Z1943 54),Z5791,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6888,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R Z4240 u117 117),(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R Z1366 u28 28),Z5305,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2128 121),(R (R Z5861 u120 120) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3046 121),Z7050,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z798,Z4530,Z798,Z798⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5415 u120 120),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u126 Z2390 126),Z6234,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3385,Z7218,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3422,Z7225,(R u1 Z4 1)⟩,⟨(R (R Z807 u76 76) u79 79),(R Z4551 u127 127),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5439 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2401,Z6298,Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3620,(R Z7448 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R (R Z4711 u117 117) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1763,(R Z5639 u117 117),Z1763,Z1763⟩,⟨Z2613,Z6702,Z2613,Z2613⟩⟩,⟨⟨Z387,Z3837,Z7667,Z387⟩,⟨(R u71 Z1171 71),(R Z5043 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,Z5797,Z1963,Z1963⟩,⟨Z2830,Z6893,Z2830,Z2830⟩⟩,⟨⟨(R Z623 u29 29),Z4254,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1374,(R (R Z5311 u120 120) u127 127),Z1374,Z1374⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5866 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z3060 121),Z7071,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3452,Z7262,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4590,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1652,Z5475,Z1652,Z1652⟩,⟨(R Z2449 u79 79),Z6382,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨Z291,Z3690,Z7474,Z291⟩,⟨(R u84 Z1018 84),Z4931,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1817,(R Z5721 u117 117),Z1817,Z1817⟩,⟨Z2649,Z6753,Z2649,Z2649⟩⟩,⟨⟨Z440,Z3883,(R Z7739 u28 28),Z440⟩,⟨(R u84 Z1213 84),(R Z5204 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1997 7),(R (R Z5815 u120 120) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6923,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4302 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1422 84),(R Z5351 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2221 108),Z5994,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u126 Z3203 126),Z7104,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7300,(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R Z4635 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),(R Z5495 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2491 108),Z6474,(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3735,Z7551,(R u71 Z318 71)⟩,⟨Z1088,Z4953,Z1088,Z1088⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5748 u117 117),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2668,Z6790,Z2668,Z2668⟩⟩,⟨⟨Z484,Z4083,(R Z7767 u28 28),Z484⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5261,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2053 u36 36),(R Z5833 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6972 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z701,Z4343,Z701,Z701⟩,⟨(R (R u93 Z1496 93) u125 125),Z5382,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u108 Z2280 108),Z6082,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3320,Z7156,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z7404,Z88⟩,⟨(R Z942 u20 20),(R Z4679 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z1739 100),Z5608,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2542 121),(R Z6562 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3789,Z7615,(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R Z5018 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1921 u117 117),(R Z5778 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u54 Z2723 54),Z6851,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z535,Z4203,Z7834,Z535⟩,⟨Z1339,Z5290,Z1339,Z1339⟩,⟨(R u57 Z2097 57),(R Z5850 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z7021,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z765 12),Z4450,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1559,(R Z5404 u117 117),Z1559,Z1559⟩,⟨(R Z2342 u125 125),Z6174,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,Z7195,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3428,Z7241,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z4558,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z5456,Z1637,Z1637⟩,⟨Z2407,Z6318,Z2407,Z2407⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3641,Z7454,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),(R (R Z4719 u117 117) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1787 u36 36),(R Z5643 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2625,Z6735,Z2625,Z2625⟩⟩,⟨⟨(R u1 Z398 1),Z3859,Z7679,(R u1 Z398 1)⟩,⟨Z1182,(R Z5047 u117 117),Z1182,Z1182⟩,⟨(R Z1975 u118 118),(R Z5801 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2836,Z6898,Z2836,Z2836⟩⟩,⟨⟨(R u93 Z635 93),Z4274,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1379,Z5318,Z1379,Z1379⟩,⟨Z2187,(R (R (R Z5870 u117 117) u120 120) u127 127),Z2187,Z2187⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7075,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,Z7269,(R u65 Z28 65)⟩,⟨Z882,Z4598,Z882,Z882⟩,⟨Z1656,Z5479,Z1656,Z1656⟩,⟨(R (R Z2453 u79 79) u127 127),Z6406,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩⟩,⟨⟨Z295,Z3696,Z7505,Z295⟩,⟨(R u84 Z1022 84),Z4939,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z1848 100),(R Z5729 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2656,Z6759,Z2656,Z2656⟩⟩,⟨⟨Z446,Z3911,(R Z7747 u28 28),Z446⟩,⟨(R u84 Z1225 84),Z5212,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2013 71),(R Z5819 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u54 Z2881 54),Z6929,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z683,(R Z4310 u127 127),Z683,Z683⟩,⟨(R u84 Z1429 84),Z5368,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 Z2225 108),Z6010,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7125,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,Z7329,(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z4642,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1706,(R Z5499 u117 117),Z1706,Z1706⟩,⟨(R u108 Z2498 108),Z6502,(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z325 71),Z3741,Z7581,(R u71 Z325 71)⟩,⟨Z1103,(R Z4962 u117 117),Z1103,Z1103⟩,⟨(R u100 Z1867 100),Z5755,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6811,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R Z488 u76 76),Z4098,Z7781,(R Z488 u76 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5266,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2058,(R Z5837 u127 127),Z2058,Z2058⟩,⟨(R u121 Z2953 121),Z6985,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4354 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5387 u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2295,Z6114,Z2295,Z2295⟩,⟨Z3325,Z7165,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3575,(R Z7413 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R Z4683 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1744,Z5619,Z1744,Z1744⟩,⟨Z2560,Z6602,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z344 7),Z3799,Z7624,(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5023,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,(R Z5782 u127 127),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6866,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4219,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1353,Z5298,Z1353,Z1353⟩,⟨(R u121 Z2115 121),(R Z5854 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z7038,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z773,(R Z4458 u120 120),Z773,Z773⟩,⟨Z1571,(R Z5408 u117 117),Z1571,Z1571⟩,⟨(R Z2347 u125 125),(R Z6194 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z7201,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R Z7249 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),Z4570,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1641,Z5464,Z1641,Z1641⟩,⟨Z2415,Z6342,Z2415,Z2415⟩⟩,⟨⟨Z268,Z3647,Z7463,Z268⟩,⟨(R u84 Z1010 84),(R (R Z4726 u120 120) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1791,(R Z5650 u120 120),Z1791,Z1791⟩,⟨Z2634,Z6741,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z421 65),Z3863,(R Z7694 u28 28),(R u65 Z421 65)⟩,⟨Z1202,(R (R Z5053 u117 117) u127 127),Z1202,Z1202⟩,⟨(R u7 Z1984 7),Z5805,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2842,Z6903,Z2842,Z2842⟩⟩,⟨⟨Z653,Z4282,Z653,Z653⟩,⟨Z1387,(R Z5324 u120 120),Z1387,Z1387⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨(R u108 Z3107 108),Z7080,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7277,(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R Z4611 u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5484 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6422,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3713,(R Z7522 u28 28),(R u7 Z304 7)⟩,⟨(R u93 Z1051 93),Z4944,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5739 u117 117),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2660,(R Z6769 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z455 12),Z3967,(R Z7752 u28 28),(R u12 Z455 12)⟩,⟨(R u57 Z1244 57),(R Z5219 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2021 71),(R Z5824 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z6939,Z2888,Z2888⟩⟩,⟨⟨Z689,Z4326,Z689,Z689⟩,⟨(R u84 Z1438 84),Z5373,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2241,Z6030,Z2241,Z2241⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7134 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R Z7360 u28 28),(R u65 Z64 65)⟩,⟨Z910,(R Z4659 u117 117),Z910,Z910⟩,⟨Z1729,(R (R Z5503 u117 117) u120 120),Z1729,Z1729⟩,⟨Z2507,Z6526,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z332 71),Z3756,(R Z7590 u28 28),(R u71 Z332 71)⟩,⟨Z1114,Z4985,Z1114,Z1114⟩,⟨Z1893,(R Z5764 u117 117),Z1893,Z1893⟩,⟨(R u100 Z2695 100),(R Z6819 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4111 u120 120),Z7803,(R Z492 u76 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5274 u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2071,Z5841,Z2071,Z2071⟩,⟨(R u121 Z2961 121),(R Z6996 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4359 u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1539 126),(R Z5394 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6134,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3333,Z7181,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,Z7420,(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,(R Z4695 u117 117),Z958,Z958⟩,⟨(R u100 Z1751 100),Z5626,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2576,Z6634,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z364 71),Z3808,Z7636,(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5030,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u54 Z1936 54),(R (R Z5787 u120 120) u127 127),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6885,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u12 Z557 12),Z4234,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1363 u28 28),(R Z5302 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2123 121),(R Z5858 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),(R Z7043 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4467 u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u93 Z1580 93),(R (R Z5412 u117 117) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2384 126),Z6214,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3380,Z7210,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R Z7255 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4579 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1646,(R Z5470 u120 120),Z1646,Z1646⟩,⟨Z2426,(R Z6362 u28 28),Z2426,Z2426⟩⟩,⟨⟨Z286,Z3663,Z7469,Z286⟩,⟨(R u84 Z1014 84),Z4924,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u100 Z1797 100),Z5711,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2644,Z6747,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z428 65),Z3875,Z7713,(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),Z5198,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5810 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,Z6912,Z2850,Z2850⟩⟩,⟨⟨(R Z673 u30 30),Z4290,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1391,Z5344,Z1391,Z1391⟩,⟨(R Z2213 u44 44),Z5974,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u108 Z3117 108),Z7092,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3500,Z7285,(R u1 Z36 1)⟩,⟨Z895,Z4623,Z895,Z895⟩,⟨(R u65 Z1692 65),(R Z5490 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2485 108),Z6442,(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u7 Z312 7),Z3719,Z7532,(R u7 Z312 7)⟩,⟨Z1076,(R Z4948 u117 117),Z1076,Z1076⟩,⟨(R u100 Z1856 100),(R Z5743 u117 117),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2664,Z6784,Z2664,Z2664⟩⟩,⟨⟨Z472,Z4059,(R Z7760 u28 28),Z472⟩,⟨(R u121 Z1265 121),Z5241,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2038,(R Z5828 u117 117),Z2038,Z2038⟩,⟨Z2897,Z6957,Z2897,Z2897⟩⟩,⟨⟨Z693,Z4335,Z693,Z693⟩,⟨(R u93 Z1485 93),(R Z5378 u117 117),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6058,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7145,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3563,Z7389,(R u65 Z68 65)⟩,⟨Z935,(R Z4670 u127 127),Z935,Z935⟩,⟨(R Z1734 u36 36),(R Z5508 u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2522 57),(R Z6542 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3762,(R Z7595 u28 28),(R u7 Z336 7)⟩,⟨(R Z1126 u118 118),Z5013,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1899,Z5774,Z1899,Z1899⟩,⟨(R u100 Z2706 100),(R Z6843 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u12 Z499 12),Z4190,Z7824,(R u12 Z499 12)⟩,⟨Z1328,Z5286,Z1328,Z1328⟩,⟨(R u57 Z2086 57),(R Z5846 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7009,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4430,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),(R Z5399 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2325,Z6158,Z2325,Z2325⟩,⟨Z3341,Z7189,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3615,Z7439,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z998 84),Z4702,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1755,Z5633,Z1755,Z1755⟩,⟨(R Z2608 u118 118),Z6654,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z368 71),Z3825,(R Z7649 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z5036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1951,(R Z5792 u117 117),Z1951,Z1951⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6889,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4242 u120 120),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1369,(R (R Z5307 u117 117) u120 120),Z1369,Z1369⟩,⟨Z2131,(R Z5862 u127 127),Z2131,Z2131⟩,⟨(R u121 Z3047 121),Z7051,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z799,(R Z4539 u117 117),Z799,Z799⟩,⟨Z1606,(R (R Z5416 u120 120) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2391 126),Z6250,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,Z7219,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R Z7228 u28 28),(R u1 Z5 1)⟩,⟨(R Z808 u79 79),Z4554,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5440 u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z6306,Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3632,(R Z7450 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z4712 u117 117) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1765,(R Z5640 u120 120),Z1765,Z1765⟩,⟨Z2619,Z6710,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z389 1),Z3840,Z7668,(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5044 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1971 u118 118),(R Z5798 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2832,Z6894,Z2832,Z2832⟩⟩,⟨⟨(R Z625 u29 29),Z4263,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1375,Z5314,Z1375,Z1375⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5867 u120 120) u127 127),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R Z3069 u127 127),(R Z7072 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3454,Z7263,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4591,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1653,Z5476,Z1653,Z1653⟩,⟨(R (R Z2450 u79 79) u127 127),Z6394,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩⟩,⟨⟨Z292,Z3691,Z7480,Z292⟩,⟨(R u84 Z1019 84),(R Z4933 u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u100 Z1845 100),(R Z5722 u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2651,(R Z6754 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u12 Z441 12),Z3885,(R Z7743 u28 28),(R u12 Z441 12)⟩,⟨(R u84 Z1219 84),(R Z5205 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R Z5816 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6925,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4303 u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1424,Z5363,Z1424,Z1424⟩,⟨(R u108 Z2222 108),Z5998,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3205 126),Z7111,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7302,(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R Z4638 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),(R Z5496 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2493 108),Z6486,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z319 71),Z3737,(R Z7568 u28 28),(R u71 Z319 71)⟩,⟨(R u54 Z1089 54),Z4956,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5750 u120 120),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2671,Z6791,Z2671,Z2671⟩⟩,⟨⟨Z485,Z4086,(R Z7768 u28 28),Z485⟩,⟨(R u121 Z1276 121),Z5262,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2055 u36 36),(R (R Z5834 u117 117) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2949 121),Z6975,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z702,Z4346,Z702,Z702⟩,⟨(R (R u93 Z1497 93) u125 125),Z5383,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6094,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3321,Z7157,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,Z7406,(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z4680 u117 117),Z943,Z943⟩,⟨(R u100 Z1740 100),Z5611,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2547 121),(R Z6566 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3793,Z7617,(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),Z5019,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1922 u117 117),(R Z5779 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2735,Z6853,Z2735,Z2735⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4214,Z7836,(R (R Z540 u76 76) u79 79)⟩,⟨Z1340,Z5292,Z1340,Z1340⟩,⟨(R u57 Z2099 57),(R (R Z5851 u120 120) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3019 57),Z7022,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z769 12),(R Z4454 u117 117),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1560,(R Z5405 u120 120),Z1560,Z1560⟩,⟨(R Z2344 u125 125),Z6178,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,Z7197,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,Z7243,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4559,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,(R Z5460 u117 117),Z1638,Z1638⟩,⟨Z2409,Z6322,Z2409,Z2409⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3642,Z7456,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4721 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1788 u36 36),(R Z5644 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2626,Z6737,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z402 1),Z3860,(R Z7689 u28 28),(R u1 Z402 1)⟩,⟨Z1184,(R Z5048 u120 120),Z1184,Z1184⟩,⟨(R Z1976 u118 118),Z5802,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2838,Z6899,Z2838,Z2838⟩⟩,⟨⟨(R u93 Z644 93),Z4275,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1384,Z5319,Z1384,Z1384⟩,⟨Z2189,(R (R Z5871 u117 117) u127 127),Z2189,Z2189⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7076,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,Z7272,(R u65 Z29 65)⟩,⟨Z884,Z4602,Z884,Z884⟩,⟨Z1657,(R Z5480 u127 127),Z1657,Z1657⟩,⟨Z2454,(R Z6410 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z296,Z3707,Z7510,Z296⟩,⟨(R Z1044 u29 29),Z4941,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5734 u117 117),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2657,Z6761,Z2657,Z2657⟩⟩,⟨⟨(R u12 Z452 12),Z3915,(R Z7748 u28 28),(R u12 Z452 12)⟩,⟨(R Z1232 u120 120),Z5214,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2016 71),(R Z5820 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u54 Z2882 54),Z6931,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z684,(R Z4311 u127 127),Z684,Z684⟩,⟨(R u84 Z1431 84),(R Z5369 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2226,Z6018,Z2226,Z2226⟩,⟨Z3231,(R Z7128 u28 28),Z3231,Z3231⟩⟩⟩,⟨⟨⟨Z61,Z3524,Z7346,Z61⟩,⟨Z907,(R Z4646 u127 127),Z907,Z907⟩,⟨Z1712,(R Z5500 u120 120),Z1712,Z1712⟩,⟨(R u108 Z2499 108),Z6506,(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z326 71),Z3750,Z7583,(R u71 Z326 71)⟩,⟨Z1105,(R Z4963 u120 120),Z1105,Z1105⟩,⟨Z1871,(R Z5758 u120 120),Z1871,Z1871⟩,⟨(R (R Z2691 u20 20) u36 36),Z6813,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R Z489 u76 76),Z4102,Z7797,(R Z489 u76 76)⟩,⟨Z1288,Z5268,Z1288,Z1288⟩,⟨(R u100 Z2061 100),Z5838,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2955 121),Z6990,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4355 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5389 u127 127),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2310,Z6118,Z2310,Z2310⟩,⟨Z3326,Z7166,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3577,Z7415,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z948 84),(R Z4684 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1746,(R Z5621 u117 117),Z1746,Z1746⟩,⟨(R u54 Z2561 54),Z6610,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z361 71),Z3800,Z7625,(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z5024,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u54 Z1927 54),(R (R Z5783 u117 117) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6875,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u12 Z547 12),Z4222,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1358,(R Z5299 u117 117),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z5855,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z7039,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z774,(R Z4459 u120 120),Z774,Z774⟩,⟨Z1572,(R Z5409 u120 120),Z1572,Z1572⟩,⟨(R u126 Z2377 126),Z6202,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,Z7202,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R Z7250 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4575 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1642,Z5465,Z1642,Z1642⟩,⟨Z2418,Z6346,Z2418,Z2418⟩⟩,⟨⟨Z269,Z3649,Z7465,Z269⟩,⟨(R u84 Z1011 84),(R (R Z4727 u120 120) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u100 Z1793 100),(R (R Z5651 u120 120) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2637,Z6743,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z422 65),Z3864,(R Z7695 u28 28),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z5054 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5806 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2843,(R Z6907 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z654,Z4283,Z654,Z654⟩,⟨Z1388,(R Z5326 u127 127),Z1388,Z1388⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨(R u108 Z3114 108),Z7081,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z7278,(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z4614,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1666 1),(R Z5485 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6426,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3715,(R Z7524 u28 28),(R u7 Z305 7)⟩,⟨(R u93 Z1054 93),Z4945,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5740 u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2661,Z6780,Z2661,Z2661⟩⟩,⟨⟨(R u12 Z456 12),Z4054,(R Z7753 u28 28),(R u12 Z456 12)⟩,⟨(R u57 Z1245 57),(R Z5221 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2022 71),(R Z5825 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u54 Z2890 54),Z6940,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z690,Z4330,Z690,Z690⟩,⟨(R Z1443 u76 76),Z5374,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u108 Z2269 108),Z6034,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3302 126),(R Z7135 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,Z7377,(R u65 Z65 65)⟩,⟨Z915,(R Z4662 u120 120),Z915,Z915⟩,⟨Z1730,(R Z5504 u117 117),Z1730,Z1730⟩,⟨(R u57 Z2509 57),Z6530,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3758,(R Z7591 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨Z1119,(R Z4987 u117 117),Z1119,Z1119⟩,⟨Z1894,(R Z5765 u120 120),Z1894,Z1894⟩,⟨(R u84 Z2696 84),(R Z6839 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z493,Z4114,Z7818,Z493⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5277,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u100 Z2074 100),(R Z5842 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2962 121),(R Z6999 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4362,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1541 126),(R Z5396 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6138,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3334,Z7183,Z3334,Z3334⟩⟩⟩,⟨⟨⟨Z141,Z3611,Z7421,Z141⟩,⟨Z961,(R Z4697 u120 120),Z961,Z961⟩,⟨(R u100 Z1752 100),(R Z5628 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2584 u58 58),Z6642,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z3818,Z7641,(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),Z5031,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1937,Z5789,Z1937,Z1937⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6886,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4238 u117 117),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1364 u28 28),(R Z5303 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2125 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),Z7046,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z778,Z4518,Z778,Z778⟩,⟨(R u93 Z1581 93),(R Z5413 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2386 126),Z6226,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z7213,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R Z7256 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4582,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R Z5472 u127 127),Z1649,Z1649⟩,⟨Z2428,Z6366,Z2428,Z2428⟩⟩,⟨⟨Z287,Z3666,Z7471,Z287⟩,⟨(R u84 Z1015 84),Z4926,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u100 Z1799 100),(R Z5713 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2645,Z6749,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z430 65),Z3880,Z7717,(R u65 Z430 65)⟩,⟨(R Z1208 u20 20),Z5199,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1993 7),(R (R Z5811 u117 117) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6915,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z674 u46 46),Z4291,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1392,Z5346,Z1392,Z1392⟩,⟨(R u108 Z2217 108),Z5978,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3119,(R Z7097 u28 28),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3501,Z7286,(R u1 Z37 1)⟩,⟨Z897,Z4626,Z897,Z897⟩,⟨(R u65 Z1694 65),(R Z5491 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2486 108),Z6446,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3722,Z7546,(R u7 Z315 7)⟩,⟨Z1077,(R Z4949 u120 120),Z1077,Z1077⟩,⟨(R u100 Z1857 100),(R Z5744 u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2665,Z6785,Z2665,Z2665⟩⟩,⟨⟨Z473,Z4062,(R Z7761 u28 28),Z473⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5243 u117 117),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2044,(R Z5829 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z695,Z4338,Z695,Z695⟩,⟨(R u93 Z1487 93),(R Z5379 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2274 108),(R Z6062 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3317,Z7147,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,Z7398,(R u65 Z69 65)⟩,⟨(R Z938 u20 20),(R Z4671 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1735 u36 36),Z5602,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2524 57),(R Z6546 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3763,(R Z7596 u28 28),(R u7 Z337 7)⟩,⟨(R Z1127 u118 118),Z5015,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1902,(R Z5775 u117 117),Z1902,Z1902⟩,⟨(R u84 Z2707 84),(R Z6845 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u12 Z500 12),Z4191,Z7826,(R u12 Z500 12)⟩,⟨Z1336,Z5287,Z1336,Z1336⟩,⟨(R u57 Z2089 57),(R (R Z5847 u117 117) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7016,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4434,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1546 126),(R Z5400 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2332,Z6162,Z2332,Z2332⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z194,Z3616,(R Z7444 u28 28),Z194⟩,⟨(R u84 Z999 84),(R Z4706 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1756,(R Z5634 u117 117),Z1756,Z1756⟩,⟨Z2610,Z6666,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z369 71),Z3830,(R Z7650 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R Z5038 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1954,(R Z5793 u120 120),Z1954,Z1954⟩,⟨Z2825,Z6890,Z2825,Z2825⟩⟩,⟨⟨Z599,(R Z4243 u120 120),Z599,Z599⟩,⟨Z1370,(R Z5308 u117 117),Z1370,Z1370⟩,⟨Z2136,(R (R Z5863 u117 117) u120 120),Z2136,Z2136⟩,⟨(R u121 Z3048 121),Z7052,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z800,(R Z4543 u120 120),Z800,Z800⟩,⟨Z1614,Z5436,Z1614,Z1614⟩,⟨(R u126 Z2393 126),(R Z6254 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3388,Z7220,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3425,Z7231,(R u1 Z6 1)⟩,⟨(R (R Z809 u76 76) u79 79),Z4555,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1634,(R Z5442 u127 127),Z1634,Z1634⟩,⟨Z2404,(R Z6310 u28 28),Z2404,Z2404⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3633,(R Z7451 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4714 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1779,Z5641,Z1779,Z1779⟩,⟨Z2620,Z6713,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z392 1),Z3854,Z7671,(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z5045,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1973 u118 118),(R Z5799 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2833,Z6895,Z2833,Z2833⟩⟩,⟨⟨(R u93 Z631 93),Z4269,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1376,Z5316,Z1376,Z1376⟩,⟨Z2171,(R Z5868 u127 127),Z2171,Z2171⟩,⟨Z3071,Z7073,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3455,Z7264,(R u65 Z26 65)⟩,⟨Z859,Z4594,Z859,Z859⟩,⟨Z1654,(R Z5477 u117 117),Z1654,Z1654⟩,⟨(R (R Z2451 u79 79) u127 127),Z6398,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩⟩,⟨⟨Z293,Z3692,Z7487,Z293⟩,⟨(R u84 Z1020 84),(R Z4934 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5724 u127 127),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2652,Z6755,Z2652,Z2652⟩⟩,⟨⟨(R u12 Z443 12),Z3886,(R Z7745 u28 28),(R u12 Z443 12)⟩,⟨(R u84 Z1220 84),Z5209,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2010 71),Z5817,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6926,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z679,(R Z4304 u120 120),Z679,Z679⟩,⟨(R u84 Z1425 84),Z5364,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2223 108),Z6002,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3206 126),Z7121,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R Z4639 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),Z5497,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,(R Z6494 u28 28),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z321 71),Z3738,Z7571,(R u71 Z321 71)⟩,⟨(R u54 Z1092 54),Z4959,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u100 Z1863 100),(R (R Z5751 u120 120) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2677,(R Z6796 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z486,Z4087,Z7776,Z486⟩,⟨(R u121 Z1277 121),(R Z5264 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2056 u36 36),(R Z5835 u120 120),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2951 121),Z6976,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z703,Z4350,Z703,Z703⟩,⟨(R (R u93 Z1498 93) u125 125),Z5384,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6102,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3322,Z7158,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3572,Z7409,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z944 84),(R Z4681 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1741 100),(R Z5613 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2548 121),Z6582,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3794,Z7618,(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R Z5020 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1923 u117 117),(R Z5780 u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2745 u61 61),Z6855,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4215,Z7847,(R (R Z541 u76 76) u79 79)⟩,⟨Z1341,(R Z5294 u117 117),Z1341,Z1341⟩,⟨(R u57 Z2100 57),(R Z5852 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),Z7024,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4455 u117 117),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1562,Z5406,Z1562,Z1562⟩,⟨(R Z2345 u125 125),Z6182,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,Z7199,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3433,Z7245,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4562,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1639,(R Z5461 u120 120),Z1639,Z1639⟩,⟨Z2411,Z6326,Z2411,Z2411⟩⟩,⟨⟨Z247,Z3644,Z7458,Z247⟩,⟨(R u84 Z1008 84),(R Z4722 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1789 u36 36),(R (R Z5647 u117 117) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2629,(R Z6738 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u65 Z415 65),Z3861,(R Z7690 u28 28),(R u65 Z415 65)⟩,⟨Z1196,Z5049,Z1196,Z1196⟩,⟨Z1977,(R Z5803 u117 117),Z1977,Z1977⟩,⟨Z2839,Z6900,Z2839,Z2839⟩⟩,⟨⟨(R Z647 u79 79),Z4278,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1385,Z5321,Z1385,Z1385⟩,⟨Z2200,(R (R Z5872 u120 120) u127 127),Z2200,Z2200⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7077,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,Z7273,(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R Z4607 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1658,Z5481,Z1658,Z1658⟩,⟨Z2463,Z6414,Z2463,Z2463⟩⟩,⟨⟨Z297,Z3708,(R Z7512 u28 28),Z297⟩,⟨Z1046,Z4942,Z1046,Z1046⟩,⟨(R u100 Z1850 100),(R Z5735 u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2658,Z6762,Z2658,Z2658⟩⟩,⟨⟨(R u12 Z453 12),Z3935,(R Z7749 u28 28),(R u12 Z453 12)⟩,⟨Z1235,Z5216,Z1235,Z1235⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,Z6933,Z2884,Z2884⟩⟩,⟨⟨Z685,(R Z4312 u127 127),Z685,Z685⟩,⟨Z1433,(R Z5370 u120 120),Z1433,Z1433⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7130 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R Z7357 u28 28),(R u65 Z62 65)⟩,⟨Z908,(R Z4647 u127 127),Z908,Z908⟩,⟨Z1717,Z5501,Z1717,Z1717⟩,⟨Z2500,Z6514,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z328 71),Z3753,(R Z7588 u28 28),(R u71 Z328 71)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨Z1879,(R Z5760 u127 127),Z1879,Z1879⟩,⟨(R (R Z2692 u20 20) u36 36),Z6815,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4107 u117 117),Z7798,(R Z490 u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5271,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u100 Z2067 100),(R Z5839 u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),(R Z6994 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4356 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5390,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6126,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3327,Z7170,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3579,Z7416,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z950 84),Z4686,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1749 100),(R Z5622 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u54 Z2572 54),Z6622,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z362 71),Z3805,Z7630,(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5025 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1928,(R (R Z5785 u117 117) u127 127),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6882,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u12 Z548 12),Z4224,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1361,(R Z5300 u120 120),Z1361,Z1361⟩,⟨(R u121 Z2119 121),(R Z5856 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),Z7040,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z775 12),Z4462,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1574 u29 29),Z5410,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2380 126),Z6206,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3376,(R Z7205 u28 28),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R Z7252 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4577 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1643,Z5467,Z1643,Z1643⟩,⟨Z2423,Z6350,Z2423,Z2423⟩⟩,⟨⟨Z270,Z3651,Z7466,Z270⟩,⟨(R u84 Z1012 84),(R Z4730 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u100 Z1794 100),Z5708,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2640,Z6745,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z424 65),Z3866,(R Z7696 u28 28),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5195,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1987 7),(R Z5807 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2847,Z6910,Z2847,Z2847⟩⟩,⟨⟨Z657,Z4286,Z657,Z657⟩,⟨Z1389,Z5341,Z1389,Z1389⟩,⟨(R Z2210 u44 44),Z5966,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3115,Z7088,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3496,Z7280,(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z4618 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1672 1),Z5488,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6430,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3716,(R Z7526 u28 28),(R u7 Z306 7)⟩,⟨(R u93 Z1060 93),Z4946,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u100 Z1854 100),Z5741,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2662,Z6782,Z2662,Z2662⟩⟩,⟨⟨Z459,Z4055,(R Z7754 u28 28),Z459⟩,⟨(R u57 Z1250 57),Z5238,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2023 71),Z5826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u54 Z2891 54),Z6941,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z691,Z4331,Z691,Z691⟩,⟨(R u93 Z1475 93),Z5376,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6042,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u126 Z3303 126),(R Z7136 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,Z7378,(R u65 Z66 65)⟩,⟨Z917,(R Z4663 u120 120),Z917,Z917⟩,⟨Z1732,(R Z5506 u120 120),Z1732,Z1732⟩,⟨(R u57 Z2518 57),(R Z6534 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3759,(R Z7592 u28 28),Z334⟩,⟨(R Z1124 u118 118),(R Z4988 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1897,(R Z5770 u117 117),Z1897,Z1897⟩,⟨(R u84 Z2701 84),(R Z6840 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4118 u127 127),Z7820,(R u12 Z496 12)⟩,⟨Z1317,Z5279,Z1317,Z1317⟩,⟨(R Z2080 u120 120),(R Z5843 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2963 121),Z7002,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4366 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1542 126),Z5397,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2321 u61 61),Z6142,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3337,Z7186,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3613,Z7427,(R (R Z164 u20 20) u36 36)⟩,⟨Z969,(R Z4698 u120 120),Z969,Z969⟩,⟨(R u100 Z1753 100),(R Z5629 u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2602,Z6646,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z366 71),Z3821,(R Z7645 u28 28),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R Z5032 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u54 Z1940 54),Z5790,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6887,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4239 u117 117),(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R Z5304 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z5860 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),Z7048,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z782,Z4527,Z782,Z782⟩,⟨(R u93 Z1590 93),(R (R Z5414 u117 117) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 Z2388 126),Z6230,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,(R Z7217 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3449,Z7258,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4586 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1650,Z5473,Z1650,Z1650⟩,⟨Z2429,Z6370,Z2429,Z2429⟩⟩,⟨⟨Z288,Z3670,Z7472,Z288⟩,⟨(R u84 Z1016 84),Z4927,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1805,(R Z5714 u120 120),Z1805,Z1805⟩,⟨Z2646,Z6751,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z431 65),Z3881,Z7724,(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),Z5200,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1995 7),(R (R Z5813 u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6920,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4294,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1393,Z5347,Z1393,Z1393⟩,⟨(R u108 Z2219 108),Z5986,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u126 Z3200 126),Z7100,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7290,(R u1 Z38 1)⟩,⟨Z899,Z4630,Z899,Z899⟩,⟨(R u65 Z1695 65),Z5492,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2487 108),(R Z6454 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u7 Z316 7),Z3724,Z7547,(R u7 Z316 7)⟩,⟨Z1079,Z4950,Z1079,Z1079⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5745,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2666,Z6786,Z2666,Z2666⟩⟩,⟨⟨Z476,Z4063,(R Z7762 u28 28),Z476⟩,⟨(R u121 Z1270 121),(R Z5244 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2050,(R Z5831 u127 127),Z2050,Z2050⟩,⟨(R u57 Z2941 57),Z6964,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z699,Z4339,Z699,Z699⟩,⟨(R u93 Z1490 93),Z5380,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6066,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3318,Z7153,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,(R Z7401 u28 28),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z4674,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1736 u36 36),(R Z5604 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2535 121),(R Z6550 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3764,Z7612,(R u7 Z338 7)⟩,⟨(R Z1128 u118 118),Z5016,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1919,(R Z5776 u120 120),Z1919,Z1919⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z6846 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u12 Z503 12),Z4194,Z7830,(R u12 Z503 12)⟩,⟨Z1337,(R Z5288 u117 117),Z1337,Z1337⟩,⟨(R u57 Z2091 57),(R Z5848 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7017,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z758,Z4439,Z758,Z758⟩,⟨Z1553,(R Z5402 u127 127),Z1553,Z1553⟩,⟨Z2334,Z6166,Z2334,Z2334⟩,⟨Z3352,(R Z7192 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3618,(R Z7445 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z4709 u117 117) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1757,(R Z5635 u120 120),Z1757,Z1757⟩,⟨(R Z2611 u118 118),Z6682,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z370 71),Z3833,Z7653,(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5039 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1957,Z5794,Z1957,Z1957⟩,⟨Z2826,(R Z6891 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R Z620 u29 29),(R Z4244 u120 120),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1372,(R (R Z5309 u117 117) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5864 u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z3058 121),Z7063,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z4546,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5437,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2394 126),Z6274,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3390,Z7222,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39556 ok39556)
