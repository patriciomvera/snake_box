import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s21915 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656804900950) (lf 90117) (lf 90117)) (node (lf 15101075617) (lf 8043735284817523802176) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 6125057697579801018376) (lf 1646665) (lf 1646665)) (lf 3195139)) (node (node (lf 614411) (lf 9150539909450900865052) (lf 614411) (lf 614411)) (node (lf 15637815433) (lf 119860995244116) (lf 15637815433) (lf 15637815433)) (node (lf 14832804037) (lf 7010483406417541988374) (lf 14832804037) (lf 14832804037)) (lf 3424567)) (node (node (lf 46732801187861) (lf 918844287226544180) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1130514566540247052) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 130854635831358) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375481)) (node (node (lf 981870491076804746) (lf 1026943872557383734) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 96114251527134608588390430) (lf 16443179184) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 2023669) (lf 112162400952374))) (node (node (node (lf 1335431) (lf 15301927038) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 125357211500608) (lf 1351717) (lf 1351717)) (node (lf 8043708269824413548682) (lf 101164197134344) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3178765)) (node (node (lf 7527046280383705464964) (lf 12081004596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95668988559498) (lf 1008923972731666518) (lf 95668988559498) (lf 95668988559498)) (node (lf 1108007568553951382) (lf 828752501724708890) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195205)) (node (node (lf 117108525670533) (lf 1026943872423166004) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 1130525562327777302) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321437) (lf 127558248497246) (lf 15101321437) (lf 15101321437)) (lf 100064618266635)) (node (node (lf 6936696433977169445004) (lf 1035933474257109050) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389105) (lf 16846225592) (lf 106115691389105) (lf 106115691389105)) (lf 2007253) (lf 123154362794042))) (node (node (node (lf 2483200005) (lf 8264952078723155656732) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 981894678385999944) (lf 125906229502117) (lf 125906229502117)) (node (lf 778319) (lf 792714907673067532) (lf 778319) (lf 778319)) (lf 3293463)) (node (node (lf 1695903) (lf 14362706006) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (node (lf 2040009) (lf 101165807747104) (lf 2040009) (lf 2040009)) (lf 3211601)) (node (node (lf 10805764245) (lf 125356539854902) (lf 10805764245) (lf 10805764245)) (node (lf 136902151184567) (lf 138000521756704) (lf 136902151184567) (lf 136902151184567)) (lf 9003056068993060733092) (lf 1116978478555529244)) (node (node (lf 6375858207) (lf 116556688949306) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 138004682850378) (lf 5033746499) (lf 5033746499)) (lf 16577781943) (lf 105562176995392))) (node (node (node (lf 581639) (lf 125354795024412) (lf 581639) (lf 581639)) (node (lf 12416508069) (lf 125358956970074) (lf 12416508069) (lf 12416508069)) (node (lf 14430150867) (lf 828753600833699860) (lf 14430150867) (lf 14430150867)) (lf 3227941)) (node (node (lf 1204243) (lf 864790088797077556) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 138000521560072) (lf 11879686289) (lf 11879686289)) (node (lf 14832853197) (lf 855785095410728998) (lf 14832853197) (lf 14832853197)) (lf 3277151)) (node (node (lf 828750302433935496) (lf 9150485880549023481910) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1414162721943142426) (lf 138000521805862) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15638257865) (lf 900818890580885556)) (node (node (lf 10625612834976808796176) (lf 126452293746746) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289221) (lf 675614715594063880) (lf 117111747289221) (lf 117111747289221)) (lf 2105589) (lf 13691314302)))) (node (node (node (node (lf 155659) (lf 119855828156506) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 954868682575216704) (lf 2885984291) (lf 2885984291)) (node (lf 4899512329) (lf 828753600028393480) (lf 4899512329) (lf 4899512329)) (lf 3260675)) (node (node (lf 1663115) (lf 8265123215508996046876) (lf 1663115) (lf 1663115)) (node (lf 1044931881714614408) (lf 1008922873220038740) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 9003002017000365523092) (lf 828753600967917590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440955)) (node (node (lf 10537312403) (lf 125358017249332) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 1130494775867523092) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195679) (lf 909831590682116158) (lf 123710025195679) (lf 123710025195679)) (lf 3473785)) (node (node (lf 18143888236557) (lf 15302311990) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 16845766726) (lf 864796144030826654) (lf 864796144030826654)) (lf 2023651) (lf 125356540485686))) (node (node (node (lf 1597579) (lf 16644104312) (lf 1597579) (lf 1597579)) (node (lf 11611185315) (lf 1116998269160849472) (lf 11611185315) (lf 11611185315)) (node (lf 981897982089117834) (lf 130854232850440) (lf 981897982089117834) (lf 981897982089117834)) (lf 3293453)) (node (node (lf 1187979) (lf 1008906383632629814) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 1035945570495938646) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761493) (lf 101165405093914) (lf 1761493) (lf 1761493)) (lf 3211591)) (node (node (lf 1237015) (lf 15302295604) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 1130494776270176282) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 127556100079678) (lf 1859683) (lf 1859683)) (lf 136348502523915)) (node (node (lf 8117414155484147122316) (lf 13422362682) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 1130514569895690302) (lf 106115557105825) (lf 106115557105825)) (lf 8121147495) (lf 9060728890))) (node (node (node (lf 13221568645) (lf 810733703289798684) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 126457259802696) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 7010438364923710062604) (lf 16040714443) (lf 16040714443)) (lf 3244315)) (node (node (lf 1140957193) (lf 1867948) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 1867902) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275530) (lf 855771894828744736) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424597)) (node (node (lf 10805764233) (lf 100064014319670) (lf 10805764233) (lf 10805764233)) (node (lf 12953526453) (lf 1130525562998865952) (lf 12953526453) (lf 12953526453)) (lf 56631493189671) (lf 109962706608200)) (node (node (lf 14966595743) (lf 1117010363385823290) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 828739306377019400) (lf 15235375299) (lf 15235375299)) (lf 25233924214) (lf 981894678989979720))) (node (node (node (lf 1122313) (lf 918839887569354780) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 15034056800) (lf 11879637129) (lf 11879637129)) (node (lf 14698602707) (lf 96766955929620) (lf 14698602707) (lf 14698602707)) (lf 3227943)) (node (node (lf 5570224147) (lf 12080070708) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 134699301781512) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 999900283486847014) (lf 15101304989) (lf 15101304989)) (lf 3408225)) (node (node (lf 50029859659795) (lf 13691699254) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685058221) (lf 1130511269750145062) (lf 12685058221) (lf 12685058221)) (lf 1117020816129425608) (lf 963869285364187188)) (node (node (lf 10625756967207516209168) (lf 918844288031850560) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7822338331541218279556) (lf 6125012661583527231496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007229) (lf 1008922873824018516)))) (node (node (node (node (lf 548899) (lf 15033491552) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 1026940574693539904) (lf 11208532131) (lf 11208532131)) (node (lf 127556839309448) (lf 828755799051681800) (lf 127556839309448) (lf 127556839309448)) (lf 3514795)) (node (node (lf 1206973497100812292) (lf 1008892086894460956) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1400875) (lf 136353669906516) (lf 1400875) (lf 1400875)) (node (lf 65427317907479) (lf 101165136658454) (lf 65427317907479) (lf 65427317907479)) (lf 3277119)) (node (node (lf 117108525670547) (lf 9150539922645040398388) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 1130488178931875862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8265145767599913156766) (lf 107764488126532) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3219847)) (node (node (lf 1279039888305635340) (lf 12214845494) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144030826654) (lf 16846225584) (lf 864796144030826654) (lf 864796144030826654)) (lf 2056403) (lf 109960223064122))) (node (node (node (lf 7158066364012550996100) (lf 136348502573176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 1117004871196672072) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793800333) (lf 1071961174046130184) (lf 121509793800333) (lf 121509793800333)) (lf 3244303)) (node (node (lf 1695889) (lf 954873083708735560) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 9150593986731289870426) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101239497) (lf 738678304516898848) (lf 15101239497) (lf 15101239497)) (lf 3342663)) (node (node (lf 10256777044239291965446) (lf 12080627764) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076626847213796245654) (lf 1130507970409906202) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369789603) (lf 127558247759942) (lf 15369789603) (lf 15369789603)) (lf 900805696441352220)) (node (node (lf 2214846487) (lf 119860458373178) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 138001863196740) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8523800663) (lf 963875882433953856))) (node (node (node (lf 11074183301) (lf 8264961085922410414108) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 125358554316884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 647241) (lf 1071944681639903244) (lf 647241) (lf 647241)) (lf 3490077)) (node (node (lf 139273) (lf 1409150) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 1130480481410842632) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066907) (lf 127554086813728) (lf 122610245066907) (lf 122610245066907)) (lf 3359063)) (node (node (lf 1515671) (lf 8043645207327418089526) (lf 1515671) (lf 1515671)) (node (lf 1581241) (lf 134701986906148) (lf 1581241) (lf 1581241)) (lf 1071984270166999206) (lf 117659288002646)) (node (node (lf 12819095703) (lf 1117012562409111610) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 828743704423596040) (lf 125907571876035) (lf 125907571876035)) (lf 16712130793) (lf 13422878792))) (node (node (node (lf 1188989884648439812) (lf 9150449837458353291292) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 15637733513) (lf 15302492286) (lf 15637733513) (lf 15637733513)) (node (lf 14698569875) (lf 130854232948756) (lf 14698569875) (lf 14698569875)) (lf 3195179)) (node (node (lf 10403111059) (lf 918839889179967540) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 134705744773128) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 1071961176059396134) (lf 1826911) (lf 1826911)) (lf 3457383)) (node (node (lf 85232590831888008332066826) (lf 8043744286519220420662) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 138004682555430) (lf 35738356244535) (lf 35738356244535)) (lf 16040706222) (lf 1008905281906409524)) (node (node (lf 123708011454623) (lf 109964048269376) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172896167501956) (lf 6051252706886319079432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 210015244697662) (lf 1117009264881107028)))) (node (node (node (node (lf 1335429) (lf 123154363039840) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 1026943873228472384) (lf 11476983971) (lf 11476983971)) (node (lf 12175256455500754599946) (lf 96766150623240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3211529)) (node (node (lf 112711552835717) (lf 136349911810076) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 1026940576169934934) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104419007622332438) (lf 882787995034877974) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3506497)) (node (node (lf 12147925125) (lf 9150548929844295155764) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 138000521674774) (lf 1499191) (lf 1499191)) (node (lf 1004422578034032798) (lf 122058139484230) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408255)) (node (node (lf 103914386186389) (lf 963875879145439290) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 16845832262) (lf 175926223028256) (lf 175926223028256)) (lf 1728691) (lf 117656804573242))) (node (node (node (lf 4630585349) (lf 810733698726395932) (lf 4630585349) (lf 4630585349)) (node (lf 12148056197) (lf 8043744296414825070664) (lf 12148056197) (lf 12148056197)) (node (lf 120960037978252) (lf 999873890375745544) (lf 120960037978252) (lf 120960037978252)) (lf 3162391)) (node (node (lf 1302663) (lf 15302492332) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 14630764634) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1745097) (lf 828755800662294560) (lf 1745097) (lf 1745097)) (lf 3195211)) (node (node (lf 14429905047) (lf 954863182198292534) (lf 14429905047) (lf 14429905047)) (node (lf 12416639157) (lf 138004279803930) (lf 12416639157) (lf 12416639157)) (lf 128108474425541) (lf 963856091224653852)) (node (node (lf 4228112411) (lf 1008922871206674490) (lf 4228112411) (lf 4228112411)) (node (lf 9445602263833815416992) (lf 138003608223814) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16712130791) (lf 12885426187))) (node (node (node (lf 1105927) (lf 864776894657544220) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 981902380201885782) (lf 15503581351) (lf 15503581351)) (node (lf 5839167571) (lf 675621312663830548) (lf 5839167571) (lf 5839167571)) (lf 3244321)) (node (node (lf 11879456909) (lf 8043600170231632674868) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1130491476527284232) (lf 11879702701) (lf 11879702701)) (node (lf 9224371956933029609626) (lf 101166076182564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359067)) (node (node (lf 1515669) (lf 9150449851752004452406) (lf 1515669) (lf 1515669)) (node (lf 34638576050203) (lf 1130525563267301412) (lf 34638576050203) (lf 34638576050203)) (lf 136904835916005) (lf 1409163)) (node (node (lf 1318945) (lf 126459138850874) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 6051207670890045292552) (lf 117111747322053) (lf 117111747322053)) (lf 2056411) (lf 117661435486294))) (node (node (node (lf 1646729) (lf 9150485866255372320796) (lf 1646729) (lf 1646729)) (node (lf 15637880997) (lf 136353133084792) (lf 15637880997) (lf 15637880997)) (node (lf 186922681647172) (lf 828747003898052630) (lf 186922681647172) (lf 186922681647172)) (lf 3424565)) (node (node (lf 1220629) (lf 8486367063997741006900) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 1130496974353940492) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034719) (lf 1071961176327831594) (lf 53332690034719) (lf 53332690034719)) (lf 3391859)) (node (node (lf 120407194820755) (lf 8265123229802647207990) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956063) (lf 138000118366250) (lf 69823350956063) (lf 69823350956063)) (lf 974899) (lf 1116991672695062580)) (node (node (lf 106113677893777) (lf 1008918479602712640) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687883331) (lf 7010483398720960593928) (lf 56630687883331) (lf 56630687883331)) (lf 17248821441) (lf 1008923973335646294))))) (node (node (node (node (node (lf 155653) (lf 1008926172358901850) (lf 155653) (lf 155653)) (node (lf 8265006124671624773776) (lf 8265096213702441074752) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4899528773) (lf 828752500516749320) (lf 4899528773) (lf 4899528773)) (lf 3219847)) (node (node (lf 1155211) (lf 954848891365916700) (lf 1155211) (lf 1155211)) (node (lf 15637880969) (lf 9150566961834990714964) (lf 15637880969) (lf 15637880969)) (node (lf 14832803989) (lf 720658408449245206) (lf 14832803989) (lf 14832803989)) (lf 3522871)) (node (node (lf 46732801122309) (lf 7896107282434980642868) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 1130525561656688652) (lf 29140480991253) (lf 29140480991253)) (node (lf 105785658228184424395685918) (lf 15973351494) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408249)) (node (node (lf 981871590588432522) (lf 8486511180285328752694) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96114251522628260181950494) (lf 16845832368) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2056437) (lf 954863185621057590))) (node (node (node (lf 1597575) (lf 15435874315) (lf 1597575) (lf 1597575)) (node (lf 1315079680977813508) (lf 1035933475868033088) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 927853687049044106) (lf 909828288926007304) (lf 927853687049044106) (lf 927853687049044106)) (lf 3195149)) (node (node (lf 253969) (lf 1116991675178090548) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 1035953272982913110) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101255893) (lf 828753601236353050) (lf 15101255893) (lf 15101255893)) (lf 3227973)) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 138004682424342) (lf 105015777091751) (lf 105015777091751)) (node (lf 17248821471) (lf 130856783380574) (lf 17248821471) (lf 17248821471)) (lf 13691314187)) (node (node (lf 8117288054694580748428) (lf 12885426234) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691389089) (lf 16443621560) (lf 106115691389089) (lf 106115691389089)) (lf 2007221) (lf 15301296139))) (node (node (node (lf 4630683653) (lf 1026919681556381724) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 9150593976835685220424) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 828743704692031500) (lf 5302214727) (lf 5302214727)) (lf 3326231)) (node (node (lf 1695919) (lf 1008926174841929818) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 15033417824) (lf 4228243495) (lf 4228243495)) (node (lf 1117015867253227720) (lf 909828290536620064) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3244369)) (node (node (lf 10134659209) (lf 1035927976698921014) (lf 10134659209) (lf 10134659209)) (node (lf 1515703) (lf 1130507970812559392) (lf 1515703) (lf 1515703)) (lf 1099004218327990436) (lf 85770967695388)) (node (node (lf 10805829787) (lf 981902372551442490) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 138004683014238) (lf 13624713411) (lf 13624713411)) (lf 16577650871) (lf 112163608911944))) (node (node (node (lf 1122439) (lf 10469457948) (lf 1122439) (lf 1122439)) (node (lf 11208532105) (lf 14631403610) (lf 11208532105) (lf 11208532105)) (node (lf 14698586323) (lf 747678906701889556) (lf 14698586323) (lf 14698586323)) (lf 3309861)) (node (node (lf 1543675923) (lf 112162266103860) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 134702523547656) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853149) (lf 882806693175001126) (lf 14832853149) (lf 14832853149)) (lf 3318163)) (node (node (lf 1269787) (lf 900819989488533558) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 134702523793446) (lf 12953559221) (lf 12953559221)) (lf 16712016101) (lf 900818886352863243)) (node (node (lf 10625756950164884652048) (lf 16643981370) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311429) (lf 1044917586049024008) (lf 125907840311429) (lf 125907840311429)) (lf 2105565) (lf 963886877550231636)))) (node (node (node (node (lf 548875) (lf 119855223881739) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 117660629778496) (lf 2886000675) (lf 2886000675)) (node (lf 1477220814650114056) (lf 7231871349203642138632) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 3318163)) (node (node (lf 1155085) (lf 119857237147676) (lf 1155085) (lf 1155085)) (node (lf 1044936279761125512) (lf 15302557780) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1761367) (lf 8191102048734865047574) (lf 1761367) (lf 1761367)) (lf 3506491)) (node (node (lf 12147925139) (lf 13691682868) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 1130496974890811412) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245099727) (lf 999903583229689918) (lf 122610245099727) (lf 122610245099727)) (lf 3506553)) (node (node (lf 15944730714125) (lf 125356540411958) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550638) (lf 138002266718282) (lf 105565935550638) (lf 105565935550638)) (lf 2023635) (lf 12214919222))) (node (node (node (lf 1335443) (lf 16643981323) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 954875284611039304) (lf 12148056227) (lf 12148056227)) (node (lf 121509793849541) (lf 7231979435594699227144) (lf 121509793849541) (lf 121509793849541)) (lf 3326221)) (node (node (lf 1187975) (lf 12215222326) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 136353804124246) (lf 103915460059277) (lf 103915460059277)) (node (lf 1843415) (lf 909828290133966874) (lf 1843415) (lf 1843415)) (lf 3227975)) (node (node (lf 10256632915856606773254) (lf 1117018063994028084) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 1130496975293464602) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913024035) (lf 1071978769856315454) (lf 6913024035) (lf 6913024035)) (lf 94568469200907)) (node (node (lf 8117414157133615890572) (lf 1117002666804314170) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 1130525565012131902) (lf 106115288670369) (lf 106115288670369)) (lf 8121147479) (lf 900825487650652224))) (node (node (node (lf 10000375941) (lf 819740897981153308) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 136352864600136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040845519) (lf 1071939184081682444) (lf 16040845519) (lf 16040845519)) (lf 3375389)) (node (node (lf 2214731789) (lf 136354744074360) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275482) (lf 1071961175656742944) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3473749)) (node (node (lf 12416458903) (lf 7379562420672666271798) (lf 12416458903) (lf 12416458903)) (node (lf 1515701) (lf 138004682506272) (lf 1515701) (lf 1515701)) (lf 1612353544697692230) (lf 109962706092043)) (node (node (lf 10671579287) (lf 117656200593466) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 630578719320277000) (lf 1613893) (lf 1613893)) (lf 25233924214) (lf 981894675969933323))) (node (node (node (lf 1188959098322862084) (lf 8043645193033766928412) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815463) (lf 1117015866581385312) (lf 15637815463) (lf 15637815463)) (node (lf 14430134467) (lf 882806691967041556) (lf 14430134467) (lf 14430134467)) (lf 3260711)) (node (node (lf 10134659219) (lf 1116991671687921716) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 137997836664840) (lf 3691421747) (lf 3691421747)) (node (lf 14832804045) (lf 127555698212902) (lf 14832804045) (lf 14832804045)) (lf 3440993)) (node (node (lf 50031738740763) (lf 8265096208204882935862) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 137999849930790) (lf 12685058205) (lf 12685058205)) (lf 16040902862) (lf 963869282075574283)) (node (node (lf 10805829789) (lf 7822320312737077985344) (lf 10805829789) (lf 10805829789)) (node (lf 8412634141899923931268) (lf 828747002958528520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1810621) (lf 125358553751636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033171979) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 119859653066816) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 765686708141637640) (lf 1663051) (lf 1663051)) (lf 3547567)) (node (node (lf 112711552868493) (lf 1035953269090598940) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994520702000933650442) (lf 14228111444) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 65426780905495) (lf 999900282413105174) (lf 65426780905495) (lf 65426780905495)) (lf 3350935)) (node (node (lf 117110136283283) (lf 8265105214304626065460) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 1130491477466808342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008928926708973726) (lf 127556503666756) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3416479)) (node (node (lf 1279038238836817932) (lf 1116992771602710582) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015575691422) (lf 16846274736) (lf 105015575691422) (lf 105015575691422)) (lf 2056371) (lf 109955995090955))) (node (node (node (lf 872488965) (lf 11544002588) (lf 872488965) (lf 872488965)) (node (lf 12148121765) (lf 8043735289215570313288) (lf 12148121765) (lf 12148121765)) (node (lf 120960038027460) (lf 882780298453483528) (lf 120960038027460) (lf 120960038027460)) (lf 3260687)) (node (node (lf 1302667) (lf 125357748748360) (lf 1302667) (lf 1302667)) (node (lf 846773498580123812) (lf 1008926171754922074) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16711950549) (lf 828753601639006240) (lf 16711950549) (lf 16711950549)) (lf 3457353)) (node (node (lf 84023517546408279781031942) (lf 1116991672091082804) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 137999044624410) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15504007363) (lf 112160656121884)) (node (node (lf 4228128799) (lf 15302492218) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 1130525565414785092) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8523800631) (lf 1008911878707740736))) (node (node (node (lf 13221666949) (lf 100066027552796) (lf 13221666949) (lf 13221666949)) (node (lf 12282290339) (lf 14228750420) (lf 12282290339) (lf 12282290339)) (node (lf 794697) (lf 828753600296828940) (lf 794697) (lf 794697)) (lf 3522845)) (node (node (lf 270353) (lf 819754092120686644) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 1130484879457419272) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 130852621697056) (lf 122610245001371) (lf 122610245001371)) (lf 3408215)) (node (node (lf 10805747849) (lf 1026926280371077174) (lf 10805747849) (lf 10805747849)) (node (lf 16711688377) (lf 138000521789476) (lf 16711688377) (lf 16711688377)) (lf 1108013067185963174) (lf 123156845821963)) (node (node (lf 14966579351) (lf 119855223881786) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 7231790284410349322248) (lf 117111747289283) (lf 117111747289283)) (lf 17249018089) (lf 1117002667811340360))) (node (node (node (lf 1188989885118226438) (lf 864776898818342940) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416589989) (lf 15436709990) (lf 12416589989) (lf 12416589989)) (node (lf 8043744303020015894674) (lf 882786895523250196) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3244331)) (node (node (lf 12013756563) (lf 8043645206227906461748) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 138004682309640) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034775) (lf 882796791127900198) (lf 53332690034775) (lf 53332690034775)) (lf 3285391)) (node (node (lf 85232590957989897410068490) (lf 8265105215404137693238) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 138000521838634) (lf 69823350956091) (lf 69823350956091)) (lf 131407076245678) (lf 125356406267956)) (node (node (lf 10805813393) (lf 9150485886046581620800) (lf 10805813393) (lf 10805813393)) (node (lf 47833655337027) (lf 6125039683181291503624) (lf 47833655337027) (lf 47833655337027)) (lf 1720444884563509310) (lf 116557293273172)))) (node (node (node (node (lf 1597573) (lf 1867787) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 8486511185782886891584) (lf 12013887651) (lf 12013887651)) (node (lf 113813212455107) (lf 909823890879496200) (lf 113813212455107) (lf 113813212455107)) (lf 3227913)) (node (node (lf 112711552966797) (lf 10470015004) (lf 112711552966797) (lf 112711552966797)) (node (lf 783720904639398026) (lf 119861129461846) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14967038163) (lf 127553415725078) (lf 14967038163) (lf 14967038163)) (lf 3522881)) (node (node (lf 14295408773) (lf 119858847760436) (lf 14295408773) (lf 14295408773)) (node (lf 34638307581975) (lf 1130507970141470742) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 15570763846) (lf 1843297) (lf 1843297)) (lf 3441023)) (node (node (lf 121506572230805) (lf 981890277923356730) (lf 121506572230805) (lf 121506572230805)) (node (lf 21475368992) (lf 138002266783818) (lf 21475368992) (lf 21475368992)) (lf 9224480056518695862450) (lf 117653516009483))) (node (node (node (lf 1409392645) (lf 7084360458003596869660) (lf 1409392645) (lf 1409392645)) (node (lf 15369412773) (lf 8265105225299742343240) (lf 15369412773) (lf 15369412773)) (node (lf 1695823) (lf 127552476200968) (lf 1695823) (lf 1695823)) (lf 3211543)) (node (node (lf 1433735) (lf 1671340) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 15302656096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 2040021) (lf 96767761236000) (lf 2040021) (lf 2040021)) (lf 3244363)) (node (node (lf 118209782145171) (lf 963870381587251254) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 138004682457114) (lf 12416639157) (lf 12416639157)) (lf 128108474179749) (lf 125354795687964)) (node (node (lf 6375596059) (lf 125358553333818) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 16443572294) (lf 1597507) (lf 1597507)) (lf 16712130775) (lf 12886040640))) (node (node (node (lf 73735) (lf 112160655491100) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 125358688534614) (lf 15503646887) (lf 15503646887)) (node (lf 6107603027) (lf 828747003763834900) (lf 6107603027) (lf 6107603027)) (lf 3277089)) (node (node (lf 11879456905) (lf 8264961099116549947444) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 1130493675550572552) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224362949183415074970) (lf 130854233079844) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391835)) (node (node (lf 1319049) (lf 8265042165009354391606) (lf 1319049) (lf 1319049)) (node (lf 1414164371814629418) (lf 138004682539044) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 128108608659657) (lf 136350985674872)) (node (node (lf 53328528777233) (lf 1867834) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840344261) (lf 792716006916276232) (lf 125907840344261) (lf 125907840344261)) (lf 2105595) (lf 123158993625184))) (node (node (node (lf 106507) (lf 13691486236) (lf 106507) (lf 106507)) (node (lf 15637717129) (lf 117661971955796) (lf 15637717129) (lf 15637717129)) (node (lf 186922681647124) (lf 7010456384819777716246) (lf 186922681647124) (lf 186922681647124)) (lf 3506485)) (node (node (lf 46731190509587) (lf 105565196386356) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388643) (lf 138000521592844) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 12349472838) (lf 69825498701911) (lf 69825498701911)) (lf 3424627)) (node (node (lf 711654513434574986) (lf 1026940574022451254) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576148527) (lf 1130514568553513002) (lf 34638576148527) (lf 34638576148527)) (lf 811059) (lf 98965107228724)) (node (node (lf 123708011454621) (lf 125358017347648) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687948871) (lf 720650711867850760) (lf 56630687948871) (lf 56630687948871)) (lf 141303889002688) (lf 1008923970718318603))))) (node (node (node (node (node (lf 286725) (lf 1008926169741606923) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 7010501413119470108680) (lf 40136939708425) (lf 40136939708425)) (lf 3227907)) (node (node (lf 1269899) (lf 1026938373254332444) (lf 1269899) (lf 1269899)) (node (lf 828759099600830600) (lf 123159530176596) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295802005) (lf 7453205264187376533526) (lf 14295802005) (lf 14295802005)) (lf 3359035)) (node (node (lf 10182836931262867980292) (lf 109963242962996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 169328347856932) (lf 138004682342412) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025195735) (lf 882809992917844030) (lf 123710025195735) (lf 123710025195735)) (lf 3424633)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (node (lf 106115691372719) (lf 138001461411902) (lf 106115691372719) (lf 106115691372719)) (lf 2007219) (lf 963870384875814966))) (node (node (node (lf 1204363) (lf 1117019160485757030) (lf 1204363) (lf 1204363)) (node (lf 160531180961796) (lf 136352327729216) (lf 160531180961796) (lf 160531180961796)) (node (lf 981897982156300426) (lf 999900281473581064) (lf 981897982156300426) (lf 981897982156300426)) (lf 3244301)) (node (node (lf 385055) (lf 112162401255478) (lf 385055) (lf 385055)) (node (lf 103915728511147) (lf 15302574166) (lf 103915728511147) (lf 103915728511147)) (node (lf 14430150857) (lf 828755800259641370) (lf 14430150857) (lf 14430150857)) (lf 3342661)) (node (node (lf 117110136283269) (lf 9150593965840568942644) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 1130491477735243802) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321377) (lf 15973810360) (lf 15101321377) (lf 15101321377)) (lf 117656804573195)) (node (node (lf 8117414157133615939732) (lf 1116998268757737530) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691323553) (lf 16846274744) (lf 106115691323553) (lf 106115691323553)) (lf 2023543) (lf 475147))) (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 1008916276150272072) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989319) (lf 1044916486805815308) (lf 6375989319) (lf 6375989319)) (lf 3162395)) (node (node (lf 7600842271574581133446) (lf 14631141466) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1117015861346893920) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 127555698163744) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 12416376981) (lf 12214288438) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 137999447277600) (lf 16711622839) (lf 16711622839)) (lf 1099005867796758692) (lf 100067101958198)) (node (node (lf 10805829783) (lf 1008923970718318650) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 16846274792) (lf 14161584323) (lf 14161584323)) (lf 1117028512710705334) (lf 954873081225707592))) (node (node (node (lf 1237127) (lf 1116978477548388380) (lf 1237127) (lf 1237127)) (node (lf 15637733541) (lf 119860458668122) (lf 15637733541) (lf 15637733541)) (node (lf 14295916739) (lf 8191102047635353419796) (lf 14295916739) (lf 14295916739)) (lf 3326245)) (node (node (lf 1812111379) (lf 1008905279020417076) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 138001058430984) (lf 12953460881) (lf 12953460881)) (node (lf 15101305045) (lf 101166210400294) (lf 15101305045) (lf 15101305045)) (lf 3342687)) (node (node (lf 32437673631771) (lf 963882482657837110) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559213) (lf 138001058676774) (lf 12953559213) (lf 12953559213)) (lf 15638241481) (lf 954862082686615563)) (node (node (lf 10625756967207516225564) (lf 1032250) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377182341) (lf 5903651732698609958920) (lf 125908377182341) (lf 125908377182341)) (lf 2105533) (lf 963886874261880843)))) (node (node (node (node (lf 286739) (lf 125359359058016) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 963875881829974080) (lf 3422871587) (lf 3422871587)) (node (lf 15638012101) (lf 747672309632122888) (lf 15638012101) (lf 15638012101)) (lf 3326211)) (node (node (lf 9887580933094851559428) (lf 1026943870812553244) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044936280432230536) (lf 125358553677908) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 47834326425623) (lf 96767090147350) (lf 47834326425623) (lf 47834326425623)) (lf 3522875)) (node (node (lf 14295408787) (lf 1117004869854494772) (lf 14295408787) (lf 14295408787)) (node (lf 99517816152213) (lf 138000521658388) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245099679) (lf 127556101013566) (lf 122610245099679) (lf 122610245099679)) (lf 3539321)) (node (node (lf 18143888187405) (lf 1035927978309894198) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550622) (lf 138003608895582) (lf 105565935550622) (lf 105565935550622)) (lf 2023603) (lf 1116992772206690358))) (node (node (node (lf 1597587) (lf 16644137080) (lf 1597587) (lf 1597587)) (node (lf 15369281699) (lf 1035940077903855688) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 855758700689211400) (lf 112713566560397) (lf 112713566560397)) (lf 3162383)) (node (node (lf 1302673) (lf 1409082) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1026943874973302874) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761481) (lf 127553684160538) (lf 1761481) (lf 1761481)) (lf 3260743)) (node (node (lf 10256777031044682629126) (lf 125356406194228) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925158) (lf 138000521707546) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504023779) (lf 127556502732868) (lf 15504023779) (lf 15504023779)) (lf 810733704162213916)) (node (node (lf 1302559) (lf 109959619084346) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 138004280098878) (lf 141300197630113) (lf 141300197630113)) (lf 8121147447) (lf 900825487919087680))) (node (node (node (lf 11074117765) (lf 7084369465202851627036) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 13422805064) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130856783569098) (lf 828747003226963980) (lf 130856783569098) (lf 130856783569098)) (lf 3391773)) (node (node (lf 139277) (lf 15436447846) (lf 139277) (lf 139277)) (node (lf 11745452199) (lf 1117019159881777254) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 882793492593016864) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490133)) (node (node (lf 1319063) (lf 7822284278442500816950) (lf 1319063) (lf 1319063)) (node (lf 16711622837) (lf 1130494776941264932) (lf 16711622837) (lf 16711622837)) (lf 1612353544697692198) (lf 13691617419)) (node (node (lf 12819095707) (lf 1008926169741606970) (lf 12819095707) (lf 12819095707)) (node (lf 11953868501719538221060) (lf 1044912088490803208) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 25233924214) (lf 125357748445256))) (node (node (node (lf 9740205138888510980100) (lf 8265006121918684200988) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508041) (lf 1867980) (lf 12416508041) (lf 12416508041)) (node (lf 14430134419) (lf 101165002440724) (lf 14430134419) (lf 14430134419)) (lf 3309863)) (node (node (lf 10403094675) (lf 98964502691892) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1130514566271811592) (lf 3959857203) (lf 3959857203)) (node (lf 14832803997) (lf 130854233096230) (lf 14832803997) (lf 14832803997)) (lf 3490145)) (node (node (lf 50031738707987) (lf 116560447045686) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 1130514568285077542) (lf 12684992669) (lf 12684992669)) (lf 16040902830) (lf 981883680853491723)) (node (node (lf 12953329823) (lf 8043681241621995257920) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 7010456377123196321800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1153058959936684220) (lf 14228185172)))) (node (node (node (node (lf 1106053) (lf 1117015861950873696) (lf 1106053) (lf 1106053)) (node (lf 12013838499) (lf 9150566950839874437184) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 101166882029576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3383707)) (node (node (lf 95118293049477) (lf 15302098972) (lf 95118293049477) (lf 95118293049477)) (node (lf 1342097980609806346) (lf 1117009264277127252) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12618104422856248672326) (lf 127555698081814) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3408193)) (node (node (lf 12147990677) (lf 1026938374864945204) (lf 12147990677) (lf 12147990677)) (node (lf 9002857884217955877012) (lf 1130494776001740822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008928926708908190) (lf 130855038550084) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359103)) (node (node (lf 88521223397517) (lf 900825483422728250) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 138001461477438) (lf 1581121) (lf 1581121)) (lf 1859795) (lf 13690683403))) (node (node (node (lf 1409359877) (lf 1116987276057837596) (lf 1409359877) (lf 1409359877)) (node (lf 11611185285) (lf 116561655005256) (lf 11611185285) (lf 11611185285)) (node (lf 120960038027404) (lf 1044942874816839688) (lf 120960038027404) (lf 120960038027404)) (lf 3293455)) (node (node (lf 1433739) (lf 13423181896) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 15302606938) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843413) (lf 8191102054232423186464) (lf 1843413) (lf 1843413)) (lf 3490121)) (node (node (lf 12282159251) (lf 864791188308705334) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1130514567479771162) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15504007331) (lf 112160655245323)) (node (node (lf 6375612447) (lf 1671226) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 138004682801220) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 7986798679) (lf 125357211574336))) (node (node (node (lf 13221798021) (lf 9150404801462079504412) (lf 13221798021) (lf 13221798021)) (node (lf 15503515811) (lf 1117009269511618644) (lf 15503515811) (lf 15503515811)) (node (lf 1513262256589701136) (lf 127555697999884) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 3178785)) (node (node (lf 9731940489) (lf 7084369478396991160372) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1130485978969063432) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956933029675210) (lf 828753601907441700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424599)) (node (node (lf 1319061) (lf 8486367065097252634678) (lf 1319061) (lf 1319061)) (node (lf 16711688377) (lf 1130507971080994852) (lf 16711688377) (lf 16711688377)) (lf 1108016365787996326) (lf 15302230151)) (node (node (lf 14966841503) (lf 15033172026) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311491) (lf 666607516339306504) (lf 125907840311491) (lf 125907840311491)) (lf 16712016057) (lf 109960223506504))) (node (node (node (lf 1122437) (lf 918844285615931420) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 16644669560) (lf 11879620745) (lf 11879620745)) (node (lf 1744981) (lf 127553281507348) (lf 1744981) (lf 1744981)) (lf 3375413)) (node (node (lf 14161240211) (lf 8265006135112823734324) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1130484879725854732) (lf 12282405043) (lf 12282405043)) (node (lf 53332690034767) (lf 101166478835754) (lf 53332690034767) (lf 53332690034767)) (lf 3482023)) (node (node (lf 120407194837147) (lf 117659958689846) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 138001058709546) (lf 69823350956087) (lf 69823350956087)) (lf 131407076245678) (lf 125356405587979)) (node (node (lf 12953329821) (lf 900825487046672448) (lf 12953329821) (lf 12953329821)) (node (lf 47834058006599) (lf 792721504474497032) (lf 47834058006599) (lf 47834058006599)) (lf 17249018081) (lf 981902375571374166)))) (node (node (node (node (lf 1138823) (lf 1867915) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 9150593972437638709312) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 855785093397463048) (lf 120410416455883) (lf 120410416455883)) (lf 3260681)) (node (node (lf 6346382602072256233604) (lf 1116978477951549468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95669055742090) (lf 9150566962934502342742) (lf 95669055742090) (lf 95669055742090)) (node (lf 16577716439) (lf 828750302701420570) (lf 16577716439) (lf 16577716439)) (lf 3547567)) (node (node (lf 14295670933) (lf 9150566944242804670516) (lf 14295670933) (lf 14295670933)) (node (lf 11437512784544503578662) (lf 137998776188950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338081) (lf 15973417030) (lf 6510338081) (lf 6510338081)) (lf 3506559)) (node (node (lf 103914386186381) (lf 1008911876090232890) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 138003608961118) (lf 106115691421881) (lf 106115691421881)) (lf 2040053) (lf 119852807700491))) (node (node (node (lf 2483134469) (lf 7822230220953321111580) (lf 2483134469) (lf 2483134469)) (node (lf 15369281669) (lf 963880279876485192) (lf 15369281669) (lf 15369281669)) (node (lf 647243) (lf 1044946173351772168) (lf 647243) (lf 647243)) (lf 3227927)) (node (node (lf 1695879) (lf 14228488276) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 125359358984288) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 999895885037682720) (lf 1843401) (lf 1843401)) (lf 3342667)) (node (node (lf 118209782210711) (lf 981884780365168694) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526455) (lf 1130494776672829472) (lf 12953526455) (lf 12953526455)) (lf 1099005867797004484) (lf 10470088732)) (node (node (lf 4228112407) (lf 14227767354) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 16846274630) (lf 4765294659) (lf 4765294659)) (lf 16712130743) (lf 1116998268757737479))) (node (node (node (lf 188423) (lf 954848888547131420) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 14362968150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 828750302298767380) (lf 6107619411) (lf 6107619411)) (lf 3178789)) (node (node (lf 11879587985) (lf 9150404814656219037748) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 1130494775062216712) (lf 12953460911) (lf 12953460911)) (node (lf 15101305051) (lf 828755801064947750) (lf 15101305051) (lf 15101305051)) (lf 3440987)) (node (node (lf 1515681) (lf 1026930678417653814) (lf 1515681) (lf 1515681)) (node (lf 1414164371814629402) (lf 1130496976098770982) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15638257893) (lf 819754097288069172)) (node (node (lf 53330676293661) (lf 136354743648314) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 828744803935240200) (lf 125907571875973) (lf 125907571875973)) (lf 2056413) (lf 1671179))) (node (node (node (lf 221195) (lf 1117004868243882012) (lf 221195) (lf 221195)) (node (lf 12416589961) (lf 9150548947436481200212) (lf 12416589961) (lf 12416589961)) (node (lf 1531270608053633044) (lf 792721505414021142) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522869)) (node (node (lf 46732801122323) (lf 9150449850652492824628) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 1130507969470382092) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701903) (lf 15570763952) (lf 69825498701903) (lf 69825498701903)) (lf 3473779)) (node (node (lf 8043492070650799079562) (lf 119858981978166) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 1130525563669954602) (lf 69823216705591) (lf 69823216705591)) (lf 679987) (lf 100064618299446)) (node (node (lf 12953329809) (lf 13691781184) (lf 12953329809) (lf 12953329809)) (node (lf 98530627489893313900199942) (lf 1044923083607244808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3162371) (lf 125358687969366))))) (node (node (node (node (node (lf 548869) (lf 1117012563415990362) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 9150539929242110165056) (lf 2617548835) (lf 2617548835)) (node (lf 4899528713) (lf 792724803009429512) (lf 4899528713) (lf 4899528713)) (lf 3252619)) (node (node (lf 1400971) (lf 117658213859356) (lf 1400971) (lf 1400971)) (node (lf 1044936280432230564) (lf 9150593983432754987092) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 121510330671253) (lf 1071944682310991894) (lf 121510330671253) (lf 121510330671253)) (lf 3391803)) (node (node (lf 10182981046450943836164) (lf 9150485879449511854132) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 169328347856916) (lf 1130493676355878932) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025195727) (lf 104465953243198) (lf 123710025195727) (lf 123710025195727)) (lf 3449251)) (node (node (lf 18143888236565) (lf 9150593966940080570422) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 16443113542) (lf 106115691372703) (lf 106115691372703)) (lf 2056439) (lf 1008906381149601846))) (node (node (node (lf 1335435) (lf 126452897923174) (lf 1335435) (lf 1335435)) (node (lf 1315079680977813508) (lf 12885934144) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 981896882577490058) (lf 127555697967112) (lf 981896882577490058) (lf 981896882577490058)) (lf 3260685)) (node (node (lf 81605370723245044590002182) (lf 981884785868357686) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 126458199326806) (lf 97318390292621) (lf 97318390292621)) (node (lf 16711868629) (lf 96767358582810) (lf 16711868629) (lf 16711868629)) (lf 3162439)) (node (node (lf 7822230220957683957892) (lf 1008905281033994292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 1130493676758532122) (lf 135802505339063) (lf 135802505339063)) (node (lf 1153045214564941984) (lf 882809985267433534) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 123154362793995)) (node (node (lf 8117414157133615939724) (lf 981894675969933370) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197744817) (lf 138001460543550) (lf 141300197744817) (lf 141300197744817)) (lf 8523817079) (lf 136348502523962))) (node (node (node (lf 9463472261) (lf 9150395794262824747036) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 15302459464) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972619) (lf 828744804203675660) (lf 14966972619) (lf 14966972619)) (lf 3195163)) (node (node (lf 1187857) (lf 1035951071141085280) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 16644866168) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 130854233047072) (lf 52232909840411) (lf 52232909840411)) (lf 3391829)) (node (node (lf 1237141) (lf 1116992771199549494) (lf 1237141) (lf 1237141)) (node (lf 12953526453) (lf 1130514567882424352) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 11543199755)) (node (node (lf 12819112095) (lf 125358687567930) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 792710509358055432) (lf 15235326147) (lf 15235326147)) (lf 2039929) (lf 963880280480464968))) (node (node (node (lf 1368199) (lf 85770363158556) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 125359359623264) (lf 12416589991) (lf 12416589991)) (node (lf 14295916691) (lf 101166882127892) (lf 14295916691) (lf 14295916691)) (lf 3162407)) (node (node (lf 1812127763) (lf 125356405637172) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 1130507969201946632) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305037) (lf 909828290939273254) (lf 15101305037) (lf 15101305037)) (lf 3375457)) (node (node (lf 50031738724379) (lf 981896881167351862) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 1130507971215212582) (lf 12953559197) (lf 12953559197)) (lf 16712016073) (lf 954862086377865268)) (node (node (lf 10625756967207516225552) (lf 136347898544186) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172896167502018) (lf 6051225685288554807304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007261) (lf 981901273039798283)))) (node (node (node (node (lf 548883) (lf 1035951068658057312) (lf 548883) (lf 548883)) (node (lf 6644097059) (lf 8265123235300205346880) (lf 6644097059) (lf 6644097059)) (node (lf 13490495625) (lf 1044926382142177288) (lf 13490495625) (lf 13490495625)) (lf 3449251)) (node (node (lf 9887580933094851559428) (lf 123155772080156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1044936280432214152) (lf 126458065109076) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 52232641372183) (lf 855785094336987158) (lf 52232641372183) (lf 52232641372183)) (lf 3244351)) (node (node (lf 99516339626131) (lf 112162266660916) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 138004682407956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008928926708973774) (lf 130854635896894) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3187075)) (node (node (lf 1279039888305635348) (lf 136351656640566) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935485086) (lf 16443572400) (lf 105565935485086) (lf 105565935485086)) (lf 2056419) (lf 100064618856502))) (node (node (node (lf 1597603) (lf 1032203) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 13691846728) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849485) (lf 1044939576281907208) (lf 121509793849485) (lf 121509793849485)) (lf 3211535)) (node (node (lf 1433745) (lf 12886310976) (lf 1433745) (lf 1433745)) (node (lf 103915728511117) (lf 123159932829786) (lf 103915728511117) (lf 103915728511117)) (node (lf 2040023) (lf 828752502127362080) (lf 2040023) (lf 2040023)) (lf 3293511)) (node (node (lf 10256777044238822162438) (lf 136351522422836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 138001058578458) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789635) (lf 130855440302150) (lf 15369789635) (lf 15369789635)) (lf 819740903148535836)) (node (node (lf 2214846491) (lf 116561923440698) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 138004682752062) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8523800679) (lf 954868683179196480))) (node (node (node (lf 13221601413) (lf 7822239228152575868956) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 1117002667207360584) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510207049) (lf 828750301761896460) (lf 6510207049) (lf 6510207049)) (lf 3440925)) (node (node (lf 2214731785) (lf 16644407416) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 16644030584) (lf 12819226795) (lf 12819226795)) (node (lf 122610379350171) (lf 999887084515278880) (lf 122610379350171) (lf 122610379350171)) (lf 3539285)) (node (node (lf 1237129) (lf 7896071254737473241142) (lf 1237129) (lf 1237129)) (node (lf 16711622837) (lf 1130496975964553252) (lf 16711622837) (lf 16711622837)) (lf 1108016365787996386) (lf 116559776374868)) (node (node (lf 14966579355) (lf 14630469690) (lf 14966579355) (lf 14966579355)) (node (lf 1459205866317692932) (lf 792714907404632072) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 3080313) (lf 1035937874518523976))) (node (node (node (lf 9740205138888510980100) (lf 105563585773596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880999) (lf 136354744336504) (lf 15637880999) (lf 15637880999)) (node (lf 14698569923) (lf 127555698065428) (lf 14698569923) (lf 14698569923)) (lf 3162411)) (node (node (lf 14161191059) (lf 7379562419573154644020) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 1130525561388253192) (lf 3557187619) (lf 3557187619)) (node (lf 14832738461) (lf 8191210143922015158310) (lf 14832738461) (lf 14832738461)) (lf 3514795)) (node (node (lf 85231410240267290920763402) (lf 954863185017077814) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1130525563401519142) (lf 1564735) (lf 1564735)) (lf 131407076245678) (lf 981883684142137396)) (node (node (lf 15100813471) (lf 8486403099391829803072) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 693629114103578632) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 210015244697694) (lf 14227767307)))) (node (node (node (node (lf 1204357) (lf 1117015860944044043) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 981890280339488832) (lf 15235063971) (lf 15235063971)) (node (lf 1486230763019452426) (lf 882802293115224072) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3178761)) (node (node (lf 112710479093893) (lf 125354795581468) (lf 112710479093893) (lf 112710479093893)) (node (lf 1342104577880973322) (lf 8265123247394833252438) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12618104422856248672278) (lf 130854232965142) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3440961)) (node (node (lf 14295474325) (lf 117659824472116) (lf 14295474325) (lf 14295474325)) (node (lf 9002857885867424645268) (lf 1130496975025029142) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008928926440472734) (lf 111063023042630) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3383707)) (node (node (lf 86322065875085) (lf 954868679756480570) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475369022) (lf 16443179078) (lf 21475369022) (lf 21475369022)) (lf 1859763) (lf 116553870163979))) (node (node (node (lf 2483101701) (lf 6715425576528734748700) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 9150539933640156676168) (lf 15369347237) (lf 15369347237)) (node (lf 990904631520952460) (lf 909801896486158344) (lf 990904631520952460) (lf 990904631520952460)) (lf 3195157)) (node (node (lf 1695883) (lf 119860459044954) (lf 1695883) (lf 1695883)) (node (lf 846773498580123788) (lf 136354072559706) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16711852233) (lf 1071947981517013024) (lf 16711852233) (lf 16711852233)) (lf 3162443)) (node (node (lf 12282224791) (lf 900819985864540214) (lf 12282224791) (lf 12282224791)) (node (lf 106115288719541) (lf 1130525562596212762) (lf 106115288719541) (lf 106115288719541)) (lf 1035953273856082082) (lf 954848891969896476)) (node (node (lf 2080595991) (lf 136353133035578) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933327044768) (lf 138002265882694) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 7986667575) (lf 12886007872))) (node (node (node (lf 7231862348606289805445) (lf 819740902544556060) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282355879) (lf 116561923784788) (lf 12282355879) (lf 12282355879)) (node (lf 1728595) (lf 130854232883212) (lf 1728595) (lf 1728595)) (lf 3211553)) (node (node (lf 10805715085) (lf 7822239241346715402292) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1130488177992351752) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956933029675162) (lf 855785095276511268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490135)) (node (node (lf 1220745) (lf 105565330604086) (lf 1220745) (lf 1220745)) (node (lf 2039993) (lf 1130514568150859812) (lf 2039993) (lf 2039993)) (lf 1108016365720846502) (lf 1409035)) (node (node (lf 8191210140627843104918) (lf 1117015860944044090) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182403) (lf 1044916486537379848) (lf 125908377182403) (lf 125908377182403)) (lf 9445854497302812360888) (lf 116561923858516))) (node (node (node (lf 1187977) (lf 109961632350236) (lf 1187977) (lf 1187977)) (node (lf 15637815461) (lf 1671294) (lf 15637815461) (lf 15637815461)) (node (lf 46734814781461) (lf 5903651740395191353366) (lf 46734814781461) (lf 46734814781461)) (lf 3391797)) (node (node (lf 7748434236364146507923) (lf 1026926280236859444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170915) (lf 1130494775330652172) (lf 12148170915) (lf 12148170915)) (node (lf 69825498701915) (lf 130854233129002) (lf 69825498701915) (lf 69825498701915)) (lf 3359091)) (node (node (lf 120407060603027) (lf 963870384271835190) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956079) (lf 1130507971483648042) (lf 69823350956079) (lf 69823350956079)) (lf 974931) (lf 125356406300724)) (node (node (lf 15100813469) (lf 954875284074168384) (lf 15100813469) (lf 15100813469)) (node (lf 56630687899719) (lf 828750301493461000) (lf 56630687899719) (lf 56630687899719)) (lf 17249018049) (lf 981902372551442443)))) (node (node (node (node (lf 1204359) (lf 136354743771256) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 15302393920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 882806691161735176) (lf 120410282221763) (lf 120410282221763)) (lf 3293449)) (node (node (lf 7526974222789667537028) (lf 900818893063913524) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 94569476931722) (lf 1026943874704867414) (lf 94569476931722) (lf 94569476931722)) (node (lf 14967038103) (lf 7010483408616565243930) (lf 14967038103) (lf 14967038103)) (lf 3178821)) (node (node (lf 99516339626117) (lf 981883683269722164) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544503578646) (lf 1130514567211335702) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818464) (lf 130855441203274) (lf 193520556818464) (lf 193520556818464)) (lf 3539327)) (node (node (lf 121506572230797) (lf 125357210992698) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421873) (lf 16443572408) (lf 106115691421873) (lf 106115691421873)) (lf 2007269) (lf 119856096297018))) (node (node (node (lf 4630618117) (lf 8043591149838238384156) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 8265123239698251857992) (lf 99517413499013) (lf 99517413499013)) (node (lf 647239) (lf 1044957168468213768) (lf 647239) (lf 647239)) (lf 3277079)) (node (node (lf 1433759) (lf 1117009267364134996) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 1035951068054077536) (lf 3154468903) (lf 3154468903)) (node (lf 2040033) (lf 855785095008075808) (lf 2040033) (lf 2040033)) (lf 3178833)) (node (node (lf 7896026205551422750854) (lf 1008906378532044854) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 1130496975696117792) (lf 12953526455) (lf 12953526455)) (lf 1099005867797004452) (lf 10469212171)) (node (node (lf 6375596055) (lf 1117009263874179130) (lf 6375596055) (lf 6375596055)) (node (lf 6644342851) (lf 1130525565817438282) (lf 6644342851) (lf 6644342851)) (lf 16577781975) (lf 1116998269764829248))) (node (node (node (lf 319495) (lf 981870486714007580) (lf 319495) (lf 319495)) (node (lf 11879637157) (lf 1008926176989413466) (lf 11879637157) (lf 11879637157)) (node (lf 5839151123) (lf 738671707447132180) (lf 5839151123) (lf 5839151123)) (lf 3195173)) (node (node (lf 792721505079361672) (lf 819754096684089396) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953460909) (lf 134701986676744) (lf 12953460909) (lf 12953460909)) (node (lf 14832853205) (lf 101166882275366) (lf 14832853205) (lf 14832853205)) (lf 3539291)) (node (node (lf 1515657) (lf 109963377180726) (lf 1515657) (lf 1515657)) (node (lf 1414164371814563866) (lf 134701986922534) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 16712016103) (lf 864790088797028363)) (node (node (lf 53330676293649) (lf 15301853242) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377247941) (lf 7231799291609604079624) (lf 125908377247941) (lf 125908377247941)) (lf 2056381) (lf 136353133158520))) (node (node (node (lf 352267) (lf 112160656048156) (lf 352267) (lf 352267)) (node (lf 15637881009) (lf 1026940576035717204) (lf 15637881009) (lf 15637881009)) (node (lf 186922681532436) (lf 828750302432985110) (lf 186922681532436) (lf 186922681532436)) (lf 3359031)) (node (node (lf 46731190509573) (lf 864790092957876276) (lf 46731190509573) (lf 46731190509573)) (node (lf 819754100241744018) (lf 137998105100300) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825364451415) (lf 15973417136) (lf 69825364451415) (lf 69825364451415)) (lf 3252619)) (node (node (lf 981871590655615114) (lf 981884782781349942) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96111964126363120197550110) (lf 138004682588202) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1666396739890462770) (lf 900819990092513334)) (node (node (lf 15100813457) (lf 1117004870659801152) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 1071944681371467784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3187075) (lf 1117010364392734806))))))
set_option maxRecDepth 524288 in
private def p21915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2344718c37d1155289e718837106fa289a718c99106e6255a717ce171c4b09fc5d64e178306160c2c98587065e385c16f88d11c4a22aa70bc5930b0e0cbc2c18e1712ae289c712c37d1729385e2c98587065e160c5ca837306e226422c1c5930b0e279445682df05b2268c70b8e2d0306160c1978e248b07160c2c7827304fe14fc4ed4e2d965e38ae13f8b389c2f0e3c0e68e169c530dd44a24e279b260c12712c94506ea2e52711c5470ad5388670881cd1bf62e0a70fc5b109f617ca70ec2ed0609386e7088e19839a0e4a70bcdf5165d385601c806e9c2708841a98347159e24c4182867d0d3a1c3469e41838396060a708c2d705c5383e178837d06b918de31b87110c31143e2878ad69c1b112c2b84e0b8a8e15b2704c3c100250c960e883250725381e0768dc2964b03042b84b13964a2c440d78b129b970a540538dcb0ce13816019806a9bb3029c6ec8db09c071bfc3344e018cb237fe37f861a9bfb01740538ddb02651a1638b86849bf70e3c19e83929bf303041c94df586a237d26fbcd930b952c960d881b7164936566ca85ca9beb0d0c1c54df38b26161c0e383a306620e4a38ac7110c45185630a87150be537c6026809c9bb337643344def83f60ee26f6c1af0312029c0478daf8c5a1c3c31046078c62029a2ffc0a70c5a18c42ff86070c2e1aac6d7806e9bd71bfc35542a985520a726f4c05f00c22daa6f3c24d1bcb08141504de381a62d020c1c0850305378603580030255377e6ed80a69b7736ec0534ddd8dfe18f26edc63d1bb31bfc3184dbb8c6635640954db7836e06ec5904daf800e0ffa6d3c07d00fe2caa579c70f0c71180e053853d9b4e185a171c5df0a7a180c0418dbb05c60b4c57982b31b5708641504af385c62e94191c3a106460e2a171cdaf1b762d6c5b8820700be180c04182e30a7a2e4c16482a716fe01fc15f8af31b6e0e4c1c783190742092c33486ff1b5618c4062843b014d36de29e8603054e2dfc15f807f00be07545e18dad014e18c430386691b620c646db4af38a7a2e4c6e48b4b019e2bcc6ec81d11bb636de6db838a9bb7164c2c3827d0661376616482df071d36ee301853d055a2e4a333cdbb0ccd37560db812a9ba70b4c1984dc5832a37126d9c70f0ccd180e30180b31bb1180e582853d1ba637245a580cb00f6177c6ea8b7f057237640ea81d1039a2f0c5918b3b031201746d68db30c06029c15f825f16e1376629e8dd3059236dc1c74dd78e22191a6eacb050a7a374c6e48b4b019636cc164807b0bb20a8c1508b5b005600bc01e8dc31676062404686210bfe19146ea838f018207540e8842917862c8c5e080e7098e05c26eac53d1b6e374e2ef82b70576021c1678dd184260a82171c53d015a02bc1c782e317252bbe2ec842d177a2ed4030843f077a100c6e68bc3088e145428c851b09162bba6e7c70f0d4d373621f80610376029c31686310bfe181c35f86ab08aa13cc1fe4dcb8e2218ba6e4c1c705920e941c74dc78caa078a301c0e700ba180a6e2c5d902ff02140bf4dab8b26161c0328067066236aa1d1c1c707460e3a301c62d0c5e18c42ff86030c0e1954323863d03c605c4279812c9b8707346a14dc18c7e1bcc3354dbf825601ac6dec6391b771c3c30b4db98e2218da6dbc3a1174936d60438db49aaf02246ab453d8a7a232231ac0d303c1182e33680a70c1618d20c1c5d9030536d6167829c9b5f36cc5a581ad1b5e0e3c1d28b929b6706b42ec81af03622cec5918085030536c6105824a8a7b14f46d7c2c91725060e07881829b4f1c3c316453d9b4e0e2c2ef85db0bb2163c2c18393016603040ea81cd038e2f0c6d78bc108520f0c29e854304f209dc1dc4daf9676176426388c49b5b11145de4dab817202ec1c94da9815a02bc1c94da79b4e176c2c385830ac60d142eb4da7919e0dbc1c688d09b4b08ec6af4d438bb21a0e0428182871b169c6a1438b871a02fc1c546138c261a0a6b9c3071ae61a126d1c47b1b431b342e686118c221c2a6cbc5a71b2e363e6c787149b3f04e41984d9d879610e26cdc167031d366636682ed0c2219ec1834d978b4e17ca6cac3071b271c0c33bc7130ced364638185cc9b13168c6c4460f8e0a183c34b83969b1f185438085cc9b1b116423d4d8b8b6a0fdc24a4d8985ea0c426c3c0c30a2d361638a86150cea0c1a6c1c57d060d36062d385cc9aff077428f4d7d8d9211ea6bdc6990c221bb428f4d798b6617ca33fc7170cfd35de22e84ca8cf319e41cc860f0d2d35d638a8d738e2e19d26b8c2eb060d1b2638386c88db31b6438b864a9adf1c5c36c46818c1e1a0418f46fb8afe1b7438386fa9adb125436286d18e2e1b426b5c7070cf135a61b385ec9acf13ac1ef84329acb1c1438386ea9ac7167c29e4d6188b211e26afc5a3068e0d8c1874d5d86ca17b26adc6ad1ab31bcc31f4217816e02f40184215842a085c2cd4d57888e10a26aac44b0189354e27384349aa307242884d4f89ce10e26a6c0ab0172080a577c3fd08aa1a9c38786be8a270b2c2b9450f95da131c57742458a2603042874231848a08c40184d4b89de0db42f64d4989de17b26a3c2d10539351627385ec9a87172c2f887011a831c5c38a4d3f8b56173269ec5ad0b9934ee2328467006134e6178837106b534de10c82cd04b934d627984c988ba1322699c45314d5) (q (ReplayFast.packedGroup 6 0x2eba0f8c0d1011a07441278e4f035a02fc059805b16e22cec5d78bc31b5a01f4053862d0e1e19740f88b7f054208141098b5b006e08920f8ce4f167601f40d6805b1b5a029c31787110ce207c2099c60b049902360468132849f02340e9813283e3082c1ac82988267030405f8e4c811b164c2c38129049e186c314893f06de0cd44bf866b06360dbc0948e4f03ae0234073831b0586030405f80b300b618f41ac813304a2092c2a382050aea0a845bf4133835a176433686690dc61bfc320868f02660e0427d84ff0c3e07c44bc408d86de393c0eb8b9d171a0eac30f808d126919ae335897f9c9e030405f8571167518f62ec863d127924fe49f894892a3030405f85708c53093c314893f168605745ca46f98e261be42bf4949818202fc4d1493f849e04a406080bf1be63942314c1290b26161c1b7833513c9023603e82c3017e02cc02d835902ce2df41508e45040a2c0c12580c900660234314866c8cd70c6c16181c900fa2d140e481ad00b6034421f80a70c621bfc3348de08c7b252427b81ef127d18e62ec897f06e20dd44e9461f8bb2254450b837d1335093e12780c1017e180e2b882e286ff016c335424f849e033c72781ad00b6180c1bf8b31170a039c71b8e1b0c7206140c4870f169a2bf430b806d055a00dc5aa437f835a180c1bf80cf1bc90dfe3018e4f049e06b405f805b16522d9c71b861f0c7a2bdc37f868f1ca62d74160835906fd180e12786030c35187e7278b2900fa093c06781ad0312078432d86f30c4e00cc046461b818202fc2b88b708c07076472780cf035a02fc02d85df0bba176c18d8b31172a01f40738603030a069c59381e1076a196432d8e450dfe1bcc5bb861b0c7a18cc15f812d014e187c03683f5174d187e01b827316a9180e18d899102522d34301424f82520e5412783190716187c18d8b27169a2644301cb69006600dc57e8b55055a392a039c60300e52da67278b3101ce01f406780c10166016c2ec806d0c2e1c3c2fe8013077610a45d483c1174d264605f80b3040a082c4c84b2786320e2c18d80cf035a06145b481e30cb21bfc30d8b2696d30764727831907160c6c59880e70252075c0d6805b0bb2146c122848b025a18e43878617164f2c9c5a6c407174d2c9e0678b0980b601ca57dc48b0a36091230fc395049e0c641c581d91c9e177c2ee8b6706e20dd45b2861f0c9305640d2461f9c9e2ca4433818702b22c22127c0cf1c9e06b402d8649049e2ca471b86390e1e185c30f8b4d0cd700dc035461f819e016c035803315ee0ab45b0424f819e393c0d6866b165a093c593829f1cae2caa127c0cf1c9e06b406080bf00b6081c30f86e3167619b4127466b835a2da4067805b1c6e18e438786170cd6381457d466b80b606b471b863f0de619ac31c870f0c2e033c06080bf1cb201ac00280371cb6093e1278e5d8a8e15d272dcb7f053e2d6a72cc1ad019e395e15f8dbe8c9319242ef85dd03b2393c0d38b6980b606b45b48e370c721c3c30b863f0de619ac06781ad018202fc02d8dbf00d60afc002803716a6093c72285470aea2dfa5b4c0cf1c9e06b405f8dbf057e2cb47228b2a8c93177c2ee81d91c9e069c0c280cf025206b406080b300b61764594807d01ce38dc31c863d0e1e1bfc30b864902e2395c5b68425085a2dac5b48e15880e385272bc5930b0e131c5b781d5066a27945b34e5585822e12729ce4516c137961618dbe9bc302fc0598db10496379459f4dbf80b6187c371866d049600340028dbe8c3f016c30f86411bc139462b88b4a92ff17644bf83731279393e0b182609c9b15c45914e4b970a0c6c58c4e499bba19226e8c1d106592d4e5a98b73010e3742723ce4716750a7e109829e9c8f0d645bf46a38dfe1a8a722c083054e0a72721c2cb0ae136be6d780a69c8318bc0534e3f806a016c067818700da18dc0824e3d810e0862151c2cd07350a7e04382a3053d38ee70081e0960f163c2c3855295eb00cc01a8b0715ea0ab45864e399bfe189271bc0e7025538d622e84f3099538ce0e68e2f85920e3a714c373072d1a1e38986869c37016c06781b103c204ac6f8cddd0cb118ae349862a8c531b8c31442ad810603641568df0859b1c1434b421984320b341504e17880e384e053853d8a7a01b2308c6110d9937166b2851e9b571c6436dc7130db51c163838704944f1b5c377871c8d8f1c4c363458385da0c1a130c5831c36289c1308b84934715c45d7499185422dda130c1830bbe176c70b82611c66268c1d883b5068e070c6e282bb046e276c6d5893113220bb47094dab93b60df44c442619c6a177c2c98587066a0cbc12b8dab04c20cf41598e389c2f38d42ef85930b0e0e5471c89e5066a0cbc12b8dab1c2d289e70d8b311c5e38dc4f2c395144e38a44f24e378bb6177c2c18e1b166238bc71b89a29c7322b44688373115d268e51389a29c6738cc4564e3786a20ec271ac5df010e020c15b87589c5f0d0c5974e2b86860cb2710c05f1b62092c6f28b2a9c37160c7108b2c9c2f098415945838b26161c2c18e111c5a060c70d81cd1bf60cc412d856d05c5160e2c18e17166238bc16f8a2705b2164c2c38e3504b638ac1964e358ada2cea717ce171662160c2c9858711a20dcc1be88af11560cf4196826b1671385e2c185930b0e060c70b8267066a38bc51382df1c67) (ReplayFast.packedGroup 6 0x1402d85d90a32122c2a342a9803a17fc5e0860b16fe021c10c836f049e06e403e805b014e18b4318870f0dfe185c3558bbd0782101c043800500b617641fe806f091600cc01b8519160a2d6c06182a8942f18b4387861706fe396a2ffc44b0bfe279616a85708bff0e0c34889350bfd271618d8dbe926b10fc21e8bb68d230b0c5b045ff889606e403e805b014e18c437f86ab0cd217fc5bc869105a23972348c05b16d62de404382d11bcd17fe2ec800508961464245805b12f20f042a3c40707f90e0e2258e4284bf039c18d8dfc803b007412f8bc287030b14722425f870200744e283a3037601f41ac825f058e2e4a12fc0d1058236b402d80a70c661bcc348862d0e1e1afc30b8067177a24d42038383063217fc2a3825d0422097c5ad45ff880e17fa4e2c01d074600741c081bb00fa0d640688b7104160b046d6805b014e268e31787110ce20a4a49ac407126926465e2827f174924d627b8454870300741c083a385c62eba1c0c3a301860af4068801d0bb20e040448429078636b40dd807d00b618fe053862d0e1e185c02d8bbd1c2a2ed21d1c01d01a20e8c31ece3d16fd0e8e00e836f049e0e046d681bb00fa016c053862d0e1e18841d1453d806602421d1c08900fa00142ec8b7f054200bc109842716b62bbc01b809116090e0600e84c7178105a602d8db0803b176400e8169011211242148bb907862ecc01c840500fa016c068843f0ae20af416b8bab0372384a0b6c05b02d905a600e8bbf00fa016c068843d02d2030c15e82d505ae0b445b78bab16fa082c0dc816c82d305a42b8416b887a016c1e0816a864b016c0b5c40707fd05a600e8bbf016e2ee41e0840702d62eac0b48b7d07020c946db4381800a0e4c203801d177e0f0421e805b07020c645df843d01a201f402d86ab0d5a1bfc37986310c7e029c15f8b6f065238dc4a44169800a0e4c18c838f01a201f402d821905422dbc102821316b200dc03786170e1e17f4009816916a905ae00e8bb9080e0f0405b843d01a201f402d81b902d62df416080a70c621bfc35583819c160ffa0b5c05b04320a845b78213058614f45ac401d803a0b5c15e80c3016a131c2ec816b174e2ea421483bb13c905ae00e82d5057a030c05a84c7037601f42ec816b074610a41dd8e23037601f402d80d1088227941c08b6a8747016c5b680d10882082c0b6ce23026500762b8801d02da131c2ee85870bb616442248bb717522c2c2508949126a123c27b89c50a4e37245c5416d968a05ac16084c70376007403e805b01a20e8a0b5c4c7037601f42ec816b02da0224224802308510e8e22080a70c5e1c44338862d0e1e185c5db840707460a4a1d5c00300d90e8e02d83aa82db131c0dd807d02d62be44c88b7882d711044bc8bb6803b05ac0b3816d169a00741d182d7169e2eaa1d1cb21000a2d3c5d58393071e0c641ca8e1b16920e8c5ce401d803a01f42ec863d0112112421483bb142e0af416b89a3174d285e5a2863d803a131c5a6816d02ce00144a48ba905ae0e4c1c78319072a386c5a383a31735007626385d906b2285c010801d004602ec05e82a10c792d360b6816b169a2d3c5d582d7064b0c945ce4b5580fa10f45aa8b7d057e37625aac087053a0b7c5c64b4f80fa0d645be808704320b4457c82a116de2efc102821305862d6401b805b01a210f4053862f0e2218047048bb8969b019450b8b4f174e0b5c5a64b4f898e019450b85d916160224224842907762d3415e89e4969b131c5858b45889215c2585cba905ae2c2a593c2d70ae12c2e1928b9a942f131c1ac8a1716f22edc57cc08705a20a8401785d9089210a250bc35902d6264622284c700fa00142ee85d9132225e602d8b7b010e086416880d112f126460448449084a10a401783bb078610e44c889e580fa268e06884071b99264615e80c5054203645b949798542101c5b6821305862d5c29ec0a7006e14f2002c0d1000918a65e1848f164518161ac8172811b001c0364005800a18a4302808c92932c842638b1e8c0b099c5cc42978dfe18120e2c66b175d00164a882e3129210fc4a88e4f011a38f46d381ad00b619ac053862f0e22191c3388261000a07144bf8297132205bc4bc8b7e9323023471e8e4f1c8d25fe6d38e4702e6039c59142979c9e023471e8da7087e06b402d89510cd6029c130862f0e2219c40b38b7f1c9e023471e8da7052d00160468e3d12a22dfc0028e4f011a38f46d3843f035a016c4a8866b014e18bc38886710c8e0d644bc816e855b2cfc0c38b0a800b0014727808d1c7a369c21f81ad00b6254433580a70c5e1c443388647055a0d640b98979801a0a4a156c1851c9e023471e8da7087e06b402d89510cd6029c316870f0c2e18a459f840703122be41568b4f04bf00dc03640059c9e023471e8da7087e06b402d89510cd6029c31787110ce218a40b3825f12f2001401b8293169d25e6727808d1c7a369c21f81ad00b625443358e16927f016c096425f84be023249ac59109e2161c25085d913a6272c263848f163d1a3e1b881e08cd70b045bf463d88522dea14ccdff0d850046160835900220a62314cb91011a09bc5c145ff80b617fa30dc48f1bf9182e5de8443178115d631680a687570014037408d818202fc2b8808c8703082c09941f186b22732046c08d03a207c4127cb710586))) (q (ReplayFast.packedGroup 6 0x2a6c5c6848f1631004622480c3000e01f402d814100de38f4008416583720e8a037c0071726001c225806f03762e32037c44b000e2e34003806f02ca0afc5b0416580de0014061816507260c64224807d00b6029c31886ff0cd205ac0b48b6c82d701f402d80a70c621bfc355862880df030c22480b7080e001c5b982a1040a030c003807d00b62e2c5a983c1006e01bc30b870f0d4e17f41fe8013091e039458c814716190596224800702ca2e140a2c007003a01f402d869112f2029c1e081450c5d059622480c3000e01f402d81419caa05ac053401196e6001e0028007002210ec2ec843f087a050428a8aef176d004600382c700ce007403e80050bb200440e281b91616372406e825f018a020c044879f174e2bf45d48165052507160e28007058e0dbc0088afa838b004400385470022001c71e807d00b6101c0f882ad038a029c1d186310dfe1aac31787110c8e007403e800500b617645e1851909160ff450b800f0c0907c60038e3d00fa016c19181c5014e0e8c0088007058e38f4033801d02c600142ec81f101ba0314723879e83e313c40f8432380220ab631f800682db37c40f3401180220b8c00880070646112c5ce85910022001c00282c707260ca42c3844b094237242ed85dd0a4e00742ec8ab9155e13ec54d414b8bb2274c4e684fb138500460a58bbd000e00440dc816c8023052c1d180071c7a052c0e2801082db099c5ca401180fa016c053862f0e22191c316870f0c2e101c00e80110c7a001a0a5c0071c7a00742ec844b04be05b45d3814b16f1097e0dc81bb175505b603e805b04be029c0b682ad05822e52156c0071c7a05b45ba425f8892001c163816b9c1605aa0b6c267000d05ae31886ff0d5618bc388864702d60c940b68ba8800f0014003825f087610fc357814084bf097c00382c90c05097e12f82e3000d097e00382c9000a0e3c1d0825f17310aa615f8db084bf001c22482c9000a0e3c1d08e0b17360f040b5801d00fa0ab20a5c359139d001e0a58007055219aa127c7110d71052e127843b087e052a127c0070756390c127825e8777021c16280c484bf176400285190916390c03e81b900b6029c31886ff0d560eec12f8b6a882b022421243bb80b6101c1dd43ab800e112c12783ab080e17fa1d5c44b00fa06e402d80a70c5e1c44323862d0e1e185c00e801100fa06e402d8a17014d05062208bb8800f001c0a0814b9c862ef2008c359075605ca003c141174e050400e805b177a06e421d807d08922edc5b582c3014e18b4317870f0e22188433886b9082a001c0088b790702024457f41418282390c1d181411c86093c203843f003a01f40b1800500b617642c985870372029c31786310e221bfc32386ab0776122c31580dd0d5202242148023005a0314162897f027e052c19646a9887e0074354862f0e221ae403e841517811aa61e08bc08c57390c0f8c5db0bba149c00e85d917862d2c50b851d03e10eee1fe83bb07821b045e0414182820e8c061843f003a01f42248ba907820ab4314ce0b02d50ab635481458e221ae420a4141880e10fc03e805b037218ac12780a70c5a18bc38787110c2e191c358848b0c5205140a0806d006a2c3a0a2c0bd003a058c002805b0bbe17742c98587055a04fc196814500da069401b8af48d6318c437f86ab0c5a1c3c30b8407087e023602d808c8c5706e421f807d00b62cf43158b1d014e0b0c5b7848f029a2c52315c4490372101c21f807d00b62d0c05382c1058625e45ae83c107020ff457b86b10c5614f25a1c05b0c5e18c438886ff0c8e1aac0b683fc967b11240dc843f003a01f402d85dd0bb2176c2938b1d014e0b041618b6f16ba2cf41c0851d086a297a58ec449018610fc31786310e221bfc32386ab02da382c1924b13817a164c2c382ad027e054419642ad8372030c05b807d0056038407582a102e605c41ac82ac82db06e400e807d001e0f040b9835912f100760b682e300391abe2ec85190b26161c164838f07260e8424f83308c47029c6ed812c82db188c593801d803a05b45d3466d814e18b4318870f0dfe185c355808d811a0ff200ec62302da00744f283a2803b176400e80050c461464245816d07460936203843f00b615c415e82d705a22ddc5b3820b049a0ff41dd83c10d822ea2126c6af0dc619b4711824c9617058c0d78b1316862c16194839295f715c41d146c18bb219be04484288cd7390c1d1462382da0074154c44b07450a4e01983c1011e189431186ff0e221aac36082a882db03440b6421996fe0e04582416d803a086416083590cd6111c0b685470112176400e844708520f0c5d8807d16d6082c01c805b081201bc30b870f0cde0a4a0b6c43f02d92bbe04485d908520f0c0118425058e031406c8d4e84bf097c24f8b1c8cd705b421f8bb7087a05b22a3c9e5177905b62a3801d0bfe2ef44f2816c8c7f0b1c2b8416d803a17fc10c82c100fa06e45b5820b02da2ef212fc1b900fa097a2ffc44b1779151e10c82c100fa06e402d80a70c621bfc355862f0e2219c4316870f0d7e007400882a980b6176420383fd15f6115210cc1b9003a01f415482190a8e2be421f8bbc8a8f10fc5bc42198bb2111c044842907860dbc02d854704322be4127863e8a8f1764223808908520eec02d8b790a8e1aac37f8631014e0af45a2866a8a8f) (q (ReplayFast.packedGroup 6 0x19ca195c32b0b1a0cca099c05f026518260658dec8c0b039471f414b8362052a301c1b1127d14f603d853c80e3016c038406d80b601b20b7c07d02dd092e02f824a812301ec048429580fe0a520b8c07d02e10ffe03083fe882f020420b43fd80c20ff2128c05f04a104b602e812c825f0174097413180ba04c2095c05d0255023e03d808e8833020420c46018e0e1b522ffc7130c9917f637f86608aeb1c3c2ba43af8e1e0eba2ebc70f0d6d164634e869a8aff1a7434645478d3a19f22a2c69d0ca5150e37786ec8a831bbc36b453f8dde1b3228cc6ef0d69143e37786508a031bd437844db8dea1aca211c7170845136634986e489af1a4c35244d58dc6198a244c6f30cb50ede38883b688531c4435044278e22197a212c6fd0afd108e37b857e8027183400944218c12004a1dbc60100250ebe2fe801280d7033c02d806a8553017c15443ab81ce01746ea41a3835e068a1d1c0890841028604180a08743167c29f43138b460c4a18ac5a306290e0e044842287030224213425d80ce0972150c08705410a6e043829a866b176426b43258bb21362191c5d909b50c5e2ec84d4827f019409f409f8106027a04ec08301390c462cf8544861f167c2a042d18b3e150a165c5a109110b162d18310855b168c18b429f8b460c3a14ec59d0bad05f6042817c82f702140bd4181810a06020b5c41302d50a5e0338d36800b00145764293800a2baa136c00515a5099e0028ad684bf0014573406b9c7601aa0d1c07d01ca061c0b741a1834617ac0d0424d86d20aca10cc1b9040a37c40f042058372017c18d8e3683e3145428b846909b5060e1db85e5075d05ae0b5801105920a040c182e2838b1a4c35e416b828a37d400841698c42059638786448297038c0954145800a2b92008ce4f002205140a5826d1705052e01e8145802209a4002826715c9029e09a80f680df055c0d2401180de00445964073810e351a037c06f00222e12037c0111726001403982d1014e01bc0c18aed05062e6a053c07305a22c92037c5df002201cc04382d1053a0a8410982bb014e035c01080c50896060c0028ae100de2e32053c0111716004403982d1164a177c04382d1053a0a8410982bb00420014053844b018a035457040a78bb6177c1da80a680df131c141806e814f17742ec85db16822e3426385270a3a283c4e68373156501ce0088b8b00e600445b04073802200f40ad807280df177c2c985870bb60cb41d8806e80e70044348805f037201f45b983590416268c21e8de3014d00f60028ae0802300440608e4313210046716801100e62eba008c1b900fa01cc00881451782021c16282a11bd20814148807d1646086472d8bbd01ce00f20a2c0730c1637a40088381053e053c0a2407380220e0400285dd0b26161c2c884350296112c0398b3716662cc456b8b29029e0cd458884a10636123c4b240738022052c22585dd070210d400285d90b0e16440398ae717522eac5d3814f098e2c6c250848f14b1052e162857080e701f4039801107020a7c6f48383126a05140a7814b16da2c7c5db8b01177e0b0c18d80e7091e03346fe414b8706161c2c983351bd201f41c08087058a0a84102829d053e052c0738165098e0b7c037416597722d64581803d878200f4066809100260a5c312414b8bba10d42ec8949136229941be8966828b001456e8adb15a20b0c01e80cd1b5e0242008c01100e605941304073828a2cc41c18072828b0e0c12f4011800a0a4c0a2801104c2164c2c3816b066a0d644a28b7106362c8a0a2cb7f002309840b581f10b26161c19a81691b4e0e0c008824d0706390c1ac815b0b22161c250843b1bd217742ed85270296252415680e716da2edc5df81c50289052e2ec893d02962dbc18d8b20855b10ec263894916de2d24073831b01a636ea008c5930b0e0cd400285d915ba2b54573850f002107c62c98587066a2ddc5bd8b5d162e0c6c58b85d90b0e16441c18b7909422df424784c712e105ae0b5899082e70b74062416b829a390c0b4817302d507160698b4682e7053c00280d315b105a60b482c1057e2d9a0b4c16916ed05ae6f4844b0876369c00280a702d607140b981f115ae09f459741f1889600140f8829395ce09361408bac83e30c64002806f0a1e09f45cd84c7173905ce21d8de9014e18c437f8669016e0b2c0b98e21165105ce21d8de9014e18c437f86690896164c2c38173065a36c45b38b6d16de131c0374173887637a405386310dfe19a431787110c8e112c0028e2506b205cc13e824b15b905ce006820b02e62db42638b6e838b176c2ef83b3059609fc0c1cb070ad905ae31986f30dc218bc388864708762ddc5bd8b2b16fa2cfc263851d0a02122c5894005800a09820b4c2c316b9051618d861a8283373c30b4073837a07045908183166d0016068800480df18e430f401d89161462003c05b00d50016002843b087e2ef42a38b27000d00461ac831b1279001e21f8bbd087615c41688b790ad600742ec858f0b0e2e9c2a9835908a215844d34005800a001c5c44005800e2e4c0088b270022279400285d900de06e412f851909160932037c407000e01f402d806f1caa01ca037c007170a2dcc57c81448023001c5c9806f01860014225801104be2c146db4011889601bc0618007003a00142ec85870b2200441c983290942) (ReplayFast.packedGroup 6 0x109c1124b6d9736018c5e8820f80c609fc5e7420d841e083421146ad8ffe2b641c6880080131ab46f58d590c0e00240964add8b462db228cc5190e1527163a081dd0f7d182603e86088cfb0b0c4e245558cee0c2a2a8c5550b121542305c023002a182a0ccc0b90331198e218867c814b167c24580a50cc6185c30c8af3084e04b4001800d01c6089462f466386fe2b7462f40a582ba007c01080a5037a06c46648cb1199e127424d86630b360c641c5834905fd2b6618d82c315b12eb604d8438975701940318160974f37142e74b89878210625bec0b9003e1a0a1cec39d07212c9659285ce8e47018c03d80810e462f242168c2283772df42ea8ba7097610040318023002a2e2461081bb17052e26200806300460054203840317112ea65c18c20974f2df45d2c5670ac61f325cec063184d2e6e0318bd6972b01940318be2971b018c5fe4b7d971a2df405e80b9095e145a5c6cb8d017a02ec05c835716ee0e4426087d5172a1eac1ba84af0a2e342a5ccc1d902c12e361a985f7171a0a745bd8d20972b13043bf4b93807201b41e784290c312e362b18b8c972311646c54b8d901a159c22987cc97171f140808730971306ec60f4b85970a101c2048c72970b018c5ea840317a52e0e20384091a212dfe30b8dcf07f90d062de834116912df60318d31080e30fa124c37f0c2e09242ba462f85d618ba353c3bd0d4d2dee05e80b90b76145a5bcc37519dd2dde05d80b900ce019419585bd16920e3a5bac3751af22dce1cb8b718b221c7a56ac36d15a92dbe33b83068c6f041c31b800696db0dac6a44b6b89c617b25b4c24116cf25e414f4b6180ce019417a8330936314b42a941bb8ac60fb2046c61d0d5a101c0464169819a06ec0c584c7011e05a44d8460d88aa183436149b181ca062c0b844d189a21a0a30dc1b701ce061c30d46cd8d9a173a0ccc19913611a5e36486968db3132c36c819096bb16a42e44b5b8b86166a5acc5f91ab92c6609c85c316a915de2bb857916312d5e274852695af0cec56b4b5588d212825a9c2e305ae15b24bfc3531691156e296855a80ab0e846b1805512fd0f7617c811306290ade1b6809b056d0f461e883dd00612d3e1ba8398969b345461484051a392d2e2dc8b498bee0a725a2cb450eb12d1e041808704820ae25a2c083010e0b7c11982b4968708cc1564b41810602140fa81a0967f1b4424b455b8ab6358a59ec363053d2cde044808308692cce210814a966308041dc4b2d89de10d2594cc5d18b606246214b258e0619dc2c14b1f86ce020c0428b1e96470df41c64b218e0619dc70e4b1f89d207ec0d34b1d88b611ea58dc67b0a7e363258cc47b060e2c5e2a386ce962b020c04382b88d030da411982b8863f16b418f46138d021c6a18fc31f0b9a184c3864b1389ee132a588c46906452c3e041808509d207dc0d34a5986ca2962586c5eb07712c2e02780a08437086c10e859a960f1b6c374851e960b149428b4b03858607043034b0182320ab257fc5af0be12bf606e8afb8392031257bccc119f6341c0e382c9074a0e2257ac6cd1a7905060a083fc838b36ac2654013838a004a577c033011d2bb62fa85ec95d706dc073816e95cf164436f4ae5810e0b3c0624ae181e61a0a56ec035000d188e02e862295b7072c078813e95b306c46ef813095af0bd41b582c495ab13bc04d81aa95a70b241c945138896144a1a7c34f0589299622c8a6495a313ec559ce1f1537147c2a1871c94cb387c23d86c90e35296616f83b8942f045416249e584660a7a4e9c11d06920b124e7c5f70bd927362348334936303b40bd49a7889615ca4d1c09b05750fc62b183a087cf0f9c00d83f09323013c216897f87860fa24bcc59705a125c627b851e92cb116436384789293118c165494586e60d7a49fc241062924f61a482ac926b04e43cfc5c309411c5e2e1832e8e2713ec28f471186c608ec156470f85ea0c4a383c36305891bfe1ef82d08dfb1a246b585828def170c09c832e8deb13c419a46f383f60eca378c53100611bbe22d8d7d0db91bb61ed84388dcb0b3c1c746e38a6214bc01846e19b3a11e236bc59f0bd91b562d585cd0d9b0b341cc41938202064a35ec2ed06c10ec616f83b08d7301f403d86b783ba064235ac7050b991ace22d84cc8d630b3c70c454d89c20c8a212c54d0a021092357c04f013d1aae20a866f0786353a354c4e903551a9e01c840507fe05060a0806c8d4b011c04f46a18a1611a418b469d839603c40bd469b81e605ea349c1bd063604aa348c0cd007e0242346c17b02fe03d418b467d855e17b2339c4ed0bd919060d284ef01410b9e16482e689ab0dac14f4205863608146e0824a8447088c26a86408ce30c6c07182a91b8204aa335c3c507d10ea61d683a90bd919a61cf82e68ccf09fc61e4663840e0dfc333824a8cc3162414e465f85ea0a7a32dc0330812194e03686519c72023a318c0c90c61193627585ec8667075431e429584120a5419982248c8f0ef41fe464581d604fa31fc1e3011e1c5432b463d85ae355231ccb0905321152319ce0103c50d6e176835a8c6300cc003462f860a19dc34a839688433564210462d856217b2315c5751b8d18a616b85728c3f0614093461b825a39240b8460d9bfe01b2305c53b07d917f66ff8b08878f36f400343c5878e0f142cd43338bfa)))) (q (q (ReplayFast.packedGroup 6 0x80c1d284a90656307418d87848753018c1138401014a01945ee80e3000e100c60f8c1509ca18ec6dc8169173a2b8c0a28023002a0fa41f58475090214ec1d48c030082041c0c284b51a9918de1138063000e100c3918c1e892305a4113806300ce0194612852508a606ec40a86370f0e0cac1b784908c6f06ec40a806300ca2f740338c0906361242272c169044e018c00380a500ca2f74071806718121a4c01e8c250a4a114c0dd88150923365c40c437f808209dc6014227880e001a01ec1bf091e04b2003c03d09222e0c2488d1b014a00f401a80d1044e124401e80a500ca3244071800701a20dfc2928d19037e1104321836f03b22bcc095831915ed0dfe2488cfb092200f405280651922038c2008035000e03442728d19037e110432180b901560e94101818506fe04b4245866908ea18da334c023002a0fb42b184c286ff00f42488401014a00d40328c9101a2038c31d8d591b721874083837f08ea182c66c464380ca32440338ce500b20cac68382c306361c846dd44e58922001c0328c9100ce339427881bb08a62054272836f06360cac3c344e599f6076468383a50d9a1eca248c15d000d10162048d2c800f001c6608cbb04fe33421d1c1bd0cf9001e03284050746001c0d88c8c800f00f405280cf006a114c00343a3880a00f406780a5006a0194229849107463242248c453007a101405280cf006a0e8c032827f1935101600f8185017202940bd8404889f008c00a84e109020fa2202c187195232b413f8ca6874706c4003439d86e6365a0b4c0a501f22eaa01ec06300ca2f840528c2102d205745fd81b101c604b46ee865901a6114c0f18185031a2f2c03180ab002a027401e8c13054e306201ec0d300c601945f081b101c604b46ee865900ce303405c801f00fe0afc311844f007a078a149c18d0196023a136c023002a1394136416980c6124461080a5080202f405c80ab0046007c00a84b502ba0e74149852109ba139c2748c3902fa0fa41d1809f17de30cc61b8bcb008605a21cec0a500c63084248815d17f6034c0328be10362146c0718067181a016420281e30cb237740a5869306320e72202c49100c601945f081b100ce303461080a5015600540c2818d1796027460c82a718260d0c338839d880a30b2149c0a500c63084248851b17f6034c1ce8ae9052617b21cec06300ca2f840d880e300ce303405d80b900b2190c0f186591bba052c3498319073a30b2321c0b900c6007c0c2803d830e00f231fc18d0c7d14662ca82ca8923018c610835700c630840328be102ba2fec321851d0922205428c83cb0c6609fc60c464380c6122c05280f9080202f405c8c390376114c28884c3102a118c26f85ab05960f2c28cc5c90a32102a230c4eb08c20b2a319c0630a0730ec2018c34898f100c60b420f84fe2fd2052c20f014a018c2638c2109b3100c60f44c7814a05645c2442b803e005425a8126841f102410740078c66001a113c617000d083e05284071a22056463941998a5a358a052c0a502b2066420380a500c6083c5eb4199814a066463a827f18d106660ac80a580c602942428bd1080e31b2052c0a5044e1114200842b00c613c40338065080e2e745e88c0917ba1c8c0aa848f17ee034c28e81990a4e174c02c84ab0d590666031814502aa2fdc0328bdd091e06fc39180671812111409980590ff2131c2f68199095e2fac56c881501ce04b41c6864309b2140a263c06300ca2f740338c0900b2174c40a8ad9071a2062113c0a518da0554660851d00c630841138cc0885710040528023002a12041f484e709c210ac5be8669080e31b468b8ca9098e0554401851d198119a60318023002a12041f484e116fa10ac2738bd118462fac2638155100614745fb461f8b32163425046118c2211e2202c0bb017217e41c8426d89ce0fa201ec17b17dd00160318005007909262d6816b9bee35c2099c023002a16842cf83ec814b10140528063026605646124133814a0924202826d017602ac033806500c61494290852302b212d40a28c0917ba2b8c5fb85ed03322fac0738133057e0b0c6088c1d182a0a9433441338806018c60f84010e46019c6048c270c16300c10380d300ca2f740d8843f0c460fdc0994005817a019c03180230d8205ac002426d84da101612480a508a61014292872702b212d45c18227802a1004067806700ca007c2038c911a3633940d8860b19b200dc103837f0c3218742138489044e078c180861e8fb737dc2c1472782b2101c6604451880e3332202c40702b23462124c453037620541248451101e0fdc2d487f90b921c0c36387db080a12a439347db814a056422981bb102a114440785a90b921c0c3638249014a018c2018c1f090a1c9e23f87e888a30294229824908a215744064451880e018c0ac8c26849309b4052824902b22e0a136c0a500c60564610424988a6029424281bb0046005420083ed0e4e019c032806300b20564261815518423394648848b198203440d88d1b0c1633641bf86170aba2bcc407813108a20922052c453175e1f6c2298b6d18da2ebc5c280a507be2032052c06317aa31d42ea80d1170a019462c806718c609b42008023002a130c30583ed0a7202925d7cb6d00c62f5463a80d1170a019c6318401096a182c5d78c5e96db101c5b64baf806e081c1bf8b9b8c32) (q (ReplayFast.packedGroup 6 0x34646a9449b86e624da10ac49b093a0852087c10f0061355e17b82f90061355617d8d549a23019c05d8d109aab0bf40184d53934a0df44ac4819848a206428b4d4f87ba0c5417b8030903305d40f581a49013206440484f3100135262e18d9e9a8f026c5964d37822a0ab249ac935098524ee1b983751275000603080009a63265c1be894c9a330dd41b98946827b04f43cf4aed89d22bb268bc4e3062d1e863d084fb0f312c865908d809a23019405c838f0655333e2388334955316a45544ccd86da026c11b82b88d571aac6a94c99886a1aae355841b1aad2f7e5ef84071931332656d81a49963323414f4c9b8b62326c2f74cad96e217c20e2c5b109fe11740e285ee9953116c22e8a7c8c2b13c430a45358b7e166c1fac53307e9095629a8254994f0f4c1654c9b944e125a59fcb3f0e013236115823900612f3e2d68bce98e7058c0d24a9b953617ca5a5c35316951446223851098d313cc28f4c63888e105262fc23b061d316e27d8af898b30d5c14e497f8ac625fa324c15d0c9130fe223838284ab09542a94c3d875e1a7e34f83ce98730cfc37b4c378b5a36840f340d7834a06a406b80a09867006401783e89627116c5894c25847a0c42595c2e91655308e1ea82d0983f07d40c14c1d8b6617c204bc4ef012e0f8c21c4c1b8b4e16b42d4898c983314c411682d0982f154c2a782590ae109ce1d982730769304e0e381a4982302c42884c0f810a020c0d44c0387860e0a5e1c5c117852dce5b985f097f703e46ca4bf789f60fca5a5c55f16952fd61e1838097df13dc57c4bb5976a0c2a5f1c3751c3d2f6e134855097af07745734bd58a6208b41d04bd38c1e172a54ec45915392f3e17586f91b212c160ee8b04979b13ec2f746f186220e841f186f0979707741cd4af78a8214fc2d8845909f62bda5e4c5c106612cd622c8b351ae12ede5db8d3c978f07641cd4bc5868a0a725e1c25b1c552f061758304977f0404306c5770c192c161ba8b048aab04042bb8554977b360c23e4bb9846e0aca5dbc2eb1c4d2b361b28acc8aab15542e64bb59b26173a5d9c51f176335942e449cf86ca273a5d7c0070fa92eb600387d28f57001c3d54b9d83ba2e561ba8af48fa3001c3e84b47817e03045a34b8d839a0e3a5c2c1630d792df604d86e10b9d2db6175830895db1674576446b88d600c25b4c5b306ea17c21e4c3c90cdd1b8627787030d8e1b8210ec5831b263602109c21d04260e825a3c2a1005e19ba407caf9101e1c6a59dc3db0ab5072e0e580f102f918362e687030cee1b1c3064b35962e11ea595ce270b9d2c1633c8d709607158c3f441998ab206623c3c2df0f0d2be62d785ee83db07b41aa83b28aab15543814af788f2100c24a4ae986de365a573c39b059a172a50bc459142d2b662c085ec905311644144ad7804202ec15049cf8b3a273a559c4fb06e607745594acd85be0aea50bc1011051274e2ae83a0905316ac6d146978d2e363240ac3e304860b42407c7051b01203611b82d090070cfc19547f9800e1d823f4c23706211ece11b83a08f0f08dc15d4727800e1f12392c1dd031d1c8e17082ba8c1b360c23d40cb81a21832052c0cb01490236068808c8e43017c581420585860812248c08309211c46066808e8d5b0724582465b819a196a352c1cf0c2119f61b58a16852700ec149467189de2eb2336c36313a519a61ba8d788ccf0d1c388414b80ba052a29ec0c90a79195603e8081166a01fc5958af91675190e2ec8181005a05fc060866f039a0042263c1cf098d18fe1b48b468c7b045456b463780fa01fc35e456d83f62d5a000c66d0002002c0a0456b866214ee2cb855289cb166419844d18b6a16ac2d88acc880b101c20244c781ea1342248c06301aa18f2098cdc10261120606a86a48833118c19a43f58a6a00c21f9c5a7026509b61b48b68849f084412e42278ad6030c2b64091809e0272003c007044e02445ca806500c609fc5ed420f89d60b2a0f3c45b08f104ce6c785ee814b00ec31f40078122089c0338063000e303c13f8c06800f0244113815d00c6001c1078b8c800f14ec0528007097e12ac28d843f01c618dc1f9848f091a04cc05280070122089c27280d3036210fc071805904da02041fa84911b76093c0f381e3063610640c3839715ce132a136c0630cce306a099c007014a038c24084e5087e14ec25584bf080212d431b848d092609b409983cb0586024426388290b921c0c38686c70b220e5c23c874f16b21eba31bc0d30362146c02c87250ffe04b46ee8ad90cb2079c305c60f0b9d14ee229881089cb1394240842d0c1618dc052803b044e02440ae80cd04fe2e340d8853a8c6f089c048806304fe2f32305c227012205740318bf5090210b411380630c162f1a308c4d302f9182e0d880a50076032c29dc4530c7d139605e80230705131e05d80b91bf600421fac63b07ea3902240c007044e018c24084c68923196432a8ddd0aea0fd61fa812c8903089c048827f0c6511ce2cf8b588753173c22d861086ff11cc2cd416986861e32048c0a500c6089c5ce8c1506fe0ea431b8063044e1004052806517ba038c0038403183e12442478c1509ca18ec6dc871502d22e740338c0900b212043058c03040e0edc1e08c23085a2f2406680908903018c0328bdd01c6019c60480b9015611d40838185096a) (ReplayFast.packedGroup 6 0x204439987f101d22dd43c640e988b21ca42d280590632170441283f90a9217bc64d87190e3a1b1c37c85431b1a03a4177851f02062cca399c1bf0b7606ec3e94573837e16ec0dd85728b7706fc40887330ae616ec27e45738ae61ffa399c733037e20442458bfa8e67204424584fd800e113e2608bfe838320443df81bb0b76113a0dfc133037e07044088baf089f1ec427d87c0837f06fc0e08811000e1fd43e184ad0f9106fe22781bf09be138c2708733177e1f5a0dfc5a5089e17343818687000e070427881330b160cd40b181bf09fa1ebc3cc84ad0f211ebe1b883d889fb070422781330b1613c419a8163037e16942e6870d0b220e5c40884fb06e21ea20dfc8110b4a17343818687000e06fc27d8db10f1d06fe27e85c3037e0f643cc44fd89fa1e120dfc5c3037e1e861b987988efb0dcc3d0444f83821fe43bd881109f612b43b441c1826607043db85a50b9a1c342c8839700ce01941b783430655070622781c10f1e365c1b9877c8383113c3d785a50b9a07043808d410e061b1c00380630cd21f5425c87f31ac20f2c2b0841088bf038c22f84968f5f171c0e0848b0b891eae2b28788889f070409985a50f56113c25c87ae889f1eac2e687030d8e018c6b083cb082215943da41c1826607042278b3f175f12b43d54b3f838204cc22785a50b9a1c046a0800709fa19a43e1c4ad0fa9113e2d285cd0e0235043d887850cd220020e0c3f3037f170c4004133838206fc3e1844f0b4a2ebc59f81330b9a1c0c3638351017a02e428b806700ca324c674831b1b2e334a59fcbaf0b4a0cfc3f0836f1b2e20046d08b3e826704cc3c74baf89720fcc5d74de38d0e0f626f0c0b900ca018c00f833f02f607d408b8160826716940994cd3967e20023f0c06700ca200a3a1c1671c691c460808d7081d303a4071847a87b30bb41ae41bf8e2206fc3e18811089e07043fa83d91002001c5ff87a105da13142d2806500c617346ca870301f2038c6be88090d0e18ec39c8dd703ea05c40b08e0f067e1e121ecc81109f6113c0e087f50f8616242c580071a7e2ffc38186770d8e1ea470e8583044203e43f0874309c60f643f98d6107960b4441047e1820212e43f9471186a21c421ecc2cb07b21f82388c711089e204469f87030d8e07040038bff09f61f0c5bdc4b9167f019403187f31b1a03e4080816103ea1d0a388c1c1089e1f0c59f878510020cfc3884b3f90020bac18f837d0f41202608084b90fc51dce2b287728f8720440e087690ef613ec1f9844e8c932cfc69f463380ca0c6c649444f8382204422787790ed206ec27d877a896f019403180f9020205840fa8740889f070425b844f0ffe1fc440885a510622fec31988070bde019403187190e3a1b1c36d85431b1a2c4c28f80f90202058c0ec87410fbe05841b384ef0c9118ce40884b7089e20c40e08bfb0ffe1fc42d285ef00ca018c38c871d0d0e1b1c2a18d8d0a3e03e408081d902c21d0419f836709c606943c687a70ba3058c707444f838206ec5bd85f70ba213043fa85810b1620445ff87c3089e101431947f59022202427d84f70fe912de0e08811000e1f4c0dd84b717ff1f1c27d87d48f871f0c19a47d3800e12e43e94bfb906213ec3ff47c3800a02e400f85ed06ce05ea230c78509f61e3a0e0c1c108c216ec2528bac88c3170c0e08bff000e1694252877f05d6334c3e18bfb08c11f0e0e08007094a1f0a3e4c4f70f91334e00384a50f86001c1ef87cc97ff12943fc41c18b7607042b947cf820211fa2b9c4ad175907060e084ad0ff107062e18007038213f6256877e838316fc0e08007095a1f3a0e0c2eb038212b439341c1902216fc05e80bb0ae616942e687011a821c0c33b8007091601940318307020212b43ea8731071a2be40fa81c109fa334c5ff8d7c9bbf13c46cb4ddb8b820ce45b04dd980ce33942478ce888470bb4211471180ce0194388832a9bab137c2f6431d85e20dc418e4dcd8a320b4210dc21b05411e1e1b2878683db17dc0f6408d887e023269bc36b1a6d15b62fc856c892307542484d9f89ba367a0bbc4e302ed36ee02e8dba801301740044603836235f20a0c409007201b2001c08d080e3564301800f000605024f2c36913c937266b18bd507a1371e08085829b870da42f642db85760ae416d82a09b83020c04484369b7f021404483229b7b04ec1984db7826a0cc233cc3730cf136c61a18d1081ab035405046a189c61a826d7c311074214bc1f44dad83422b6c0b04dab8a6208b4129821e9b4f05740ad828a9b470cc41978257071d1aa61b381fb0d51345e0ea838e8d43345c19186a1039e03126aec531045e0e82109c2130541070e0e186829553357451441c7838e0682268c4d11551367e28289cc9b3b0f5c23282ca9b0702246c14d918bb236426c9c37306b936466aa8b5a999f162c2a9417782ee333a5adc46916b507c60f883248e230dbc1c6403f807e1c426c7c005034e06ac04286c101da381c02980111b070f0c0184381870214bc1e182d099a714746434bff9ab21474669808d17fd35f6071812c9acb0b3c15046c1805e00ac2ec86831b86030436080108cf319e41824d5d93ce0dc44c94ca986e60e6210bc4e308e205dc10b8383987e0c8a10bc4e31a2e0cd41c18177042d2a766548a9d1505354e0ba83349a3317046aa859a926f))) (q (ReplayFast.packedGroup 6 0x1bc41f649f586e20df44fa407180e210fc5bf4bfb834e012c0d240b3815202cc101446b84a63522077c0ef08d52c1e371824105a125e6025809e87af09042f583d712f20c524a7c93b129d264e49b8992922713dc58384ca8f1f1e3c489496f8a1225ba5edc0790ac20a3a5e2c34b1a6d2f06371830e977737245ea86e307a230925d7cbc11aea2da25cdc3691aae0c523dfcda50aca1efa5bdc3e1041d24f61b1893c866f0d8c1938051066d0cee17a833b02320c4a5bcc2f506761bda5bac36d03492dc617a833b1a9124fe1b4893e969f0da4119863295f702242238afa8a23073c28846f38bf20d9c37944878202366423f43d787ae0f942438d4e967f168c6e14b339c220e3a320c64103412ca66648160847f08fc0928314964f08dc1904b1b885a2fd21dac3670769071e0e681c695af0d8c19b4ad1809e360a554c42d16151dee292877a82fb133c0be4a2394463102038c40700e1081e1038037173601c2511ca2318891dee223877a84a30a045ed400980120ff2098c31b02620942532c4030c8d288e13f8c428497003412546fd8dfa0f62506c09d0871278627e8b288b7716ec4f083711319267e4c58a2106e2277a4a9ca0d12a60df44cf4a0d86ea0dcc4a049438b760dd41b98942849f093c1474a07926e2aa24e9c0cf03c1272e5038871020223f24d0cd550e2d25be2718d5292ab13bc219490389fa3172412c053024d081610382048c47188c0048819801e0ff2404c515016e031224dc37509351a3e4b789c106e22822313c9cb12ee0dc4506416f81ce189431086271bba059424483ab0d1e05ba403c4bf095e09123f9c1dd1b351f5e091836b09da303a3e9c115181d1f2611d83208d03020c04386808a8313ac1ef8dc083e3150433440b78bb202dc0598089010a07c23e1c083010e179415c454f8b1a165c2a747c1816a02cc1c747bf8b2e0c3a29dc58d0a750ec61b283b08f6b159c35247b1846634da28cc4eb07be146437f454d85720aec1ddcad7077505b6016846f0a9a05b418b47a98572036404f47a78a6208bc37f47a186e632b465441c186e60704654479184e205823bec77d15e114f671c853c8f1f114c4814001887e00023bec40717751dee2698d508e8306f46be414181a20502399cceb192a0c6c686472986a60ec21cbc371072d19ce2d0836d0ce51b9e2b0828a8d4b16f45e2466180b601740308be081ab16842ec8dd4808f011c06a46139ac211646b6451788962c9a27ec61309fa145a32fc4ed059518ce19c865e8c27063428b4251858609422ddca2313420df44aa4573819201b22a4c25b050d15065b88b4e8a2f313c0c38c4c89fb062c64e44b781ce04b2241c367034d11862038c7488bf06cc63d42678c86099a1ffc3c108860ffa1aec2f106b905b60e7817a825706c40b6812a889f14b42ac83a0864314b44e9405f80ba017c1904421823a0ab21a6c34d0476106414f85e50cc20e8220cc59707410fee6ab803102160b12193c363064d0de65a583530ac60d0414b828686ef0cfc60f4337866e3622193c3370cbd0c762f285e3022e12a440c42ef8b66184c6bc429588860f041fe40f181e21a92106ccbd1976123c63e41c19bc61a520dfc4df083105a61b385a10ce5040e58d858281d3371469f40598206204402c80e917ee1dea081c0e900b205a40818811068606fa081c05901d220445fb805901d205a469f87010cfe1c0c36386870cee001c2d587d509721fcc6c6810306a21f045e087a9063a34e415f829482d305a44088d3f0e061b1c0038bf716f61f520b4c811017a02e428b8d1102d206fe23083f30f1d05a64088d3f0e0235042d5806500c60bac0b487c11b2a03e40b081d915cd05a603384fb037e387a074c0590ed203a407c88010b4e1f6c3cc40e980b203a440087b102d20e343be87b082d31e846cb40e980b21da440083f3000e1f1c40080bd0172145c3fa84b90fc6169c03280630b921c0c34386c701d2115c23d88090e72138c0fa836702c2069419f816302d103a62d385c90e061a1c074833509c21f62074c16301d205a63c28e0f0f3103a605c806500c6007c19f816103ea05ea02cc059041a1ffa02cc0bd0172145c07488110176019c032805901f205640b481bb10621de40e0878d06560cc41b785991c3e29943d3838f0e321fc46f08687022e120c19a83d90e82059c40341c182b203e40e0883114ca0bbc18d8dd882d3204427e8bfa80b3204402c800702d2113c0dd416990622fec1a887bf16ea05a2177c4591935016605e80b90a2e2044032806302c207641068bfb0ef201640e0c7d30fe1016641885b10e52019c032805908b2147c37486eb0dce1b1c3008d411ac2363424b84951c3e010c25b845f06de1efc0e0832b05dd083640884fd0375070624685b109f6147c37486e70d8e35041068d611c3e0ef42108692837f18cc67441338d0e1a5465440fd96e232a2074c573037e16ec0dd85a5106203a439987f108b212542a0871d0bdd03a60df85bb03762eb425c85730b7606ec0df8133038202f424580b90a2e03a417785c1104a0fec18c806700ca322c41887790e52204403187f1064e0dbc1bb8379065605740ac8cb518ca077c07e8dba864f2b445328cef03b203e4193816085df20c405d80b900ce1e341c88b7881d315cc2dd81bb037e20c409981c10ef2) (q (ReplayFast.packedGroup 6 0x2d605a8d5507e11436469884b020224e2285c8ed10ce04044e04505845208d401843f18b86374c4d0435d8c1a265a18fc0cf07450bbe1b8835c826306f409841bb83ba32a202ac4ad00a904ce44d8bbf1525015602a85eb06da267c177850d0a16141409985c308d236fc1b283431a22368c5ad8a6d06ca34441b685eb02da35543728099046a0ad202ac133068601520bdc1dd0f41015625482ef00aa17ac1b6899f0a1a13c409985c308d236fc1b483651a22368c2cb869b05f60bf4588817b07960f0c4128d83181e01240b081d903760c7c4db887d090e295218fc31f07e226bc5df885a863f0c7c4fb43f1859a21fc5df8a5682f7165c177850509e20db409984690bd636fc1b483650bd2177c2f282d1044218b41218d55141205ec0ddc8f111c6243c1ce890c82f70ba45958a7914d626dc43e89ff03ba19e202ac5eb06da12a423481bb005a14bc0b6817b0ac601520ddc36d05de141427881bb0bd6267c28681330b8611a46df836507e235541a28da287e317ac1b6899f05de143409985c308d20d9400b824302f60fc42cb8da3187e17541f18310863f2efc43442ef8266170c1b685eb139a1a745aa41f19242210c0ee88f6826712a41b6836906ca218c2e8813303e20dc41b988570d1e04043068993090e0f2c581895283e312ac0f885d106ca0da41b684a910c60bbc18f861b12d616cc2578a868c370db425485d103e20bbc18f836506d2218c0ee884f095e16cc440431f9512077444142ef83e204cc2e8836506d20db42548863098a122c17784af063e04040ee860d15890c7e176889d10ae183418f8d3d0c362412177c1f1026617441b2836906da12a44318469098a122c2f5869903ba1bd41ec8163066a13c417784af1b2e215237ac36d0ba21a2438286f5095e360442a4699898a122c34c82ef09e227340b187af0deb15fc38f8b688d332144080860d095e261a0f8c36506d20db4254886302660bb42e88469098a122c2f583990d2a1a6433b86870a860c1c1ec81631b3e0cd4278851f03e2040444882ef10a107c654482ef12d504ce2e8836506d20db425488630266237c41b84ab11b6077425782cd11b904ce2e8836506d20db4254886306e204cc57a85b310920774255892682670da409984af126504ce2e8836506d20db4254886305e217ac25784ab124a211c0ee81f109e227340b181331b2517461b283690dea174425788fc8ba30da41b286f511aa23fc1b684a910c616ce2d9837d0bd6365c2e684f10e06273434385d08deb0d941b4836d0952218c17684af0dea28a44ac89cb126e1f6c27889ba8fb70d94254836d06d2272c4ac82ed0bd627340b18d7306b91bd61b2836906da12a443185eb08d21bd44268bbf12991bd62d685cd0fb61c0c38088730d0e35041be8e0f0dea35e2431c863132e238442c8101095e18344d248638956218c476883911ca234c1ba81dd15ea12bc4754863895e251c431860d13ae21944f34947973a24e2432c94705d616cc5828d9510c9251e49c860d128d2e764e089bf10ba2e744dc466990c60982177c37105e20bbc334486390c604044de49bb9b0a35e2430c9bb0e2221825e0c9db143e38a456446e58dca38f41954bbb84d638f415a4b8985860b0466e4b5b85b20b844044b17830e32a2572c3cb090d0c2658b8308933f127c34e89cc92a7254c4cf46f582c61bd2532c37307b1290647389bb10c22efc4ee4a3f8b1a16142c98599043505ee0bd832281e703cc0c049778b5a169c4bb4a39821a046c01847bf84761efa20fc5b1179905b620f816c8e530d9439449d38362274a10bc02b042d24c62ca8cce925f110c5c44923887e299211fc369047d246e2758ca68f630d2c3d84573806615ca268c5c709a10d362b1834c8aa7161c2c78553044d1a8623486a085b70d9416d4217802e085a48bc5df1b1d23ee2ec8b5a89a3169c26848e99472290427d8a3e849f093c146451189a61442349c4a9132112de0db84b684973774701824b0d250fae02783c3085a0faa0cdc1cd15c905f60e780ed033605f22c5c39f074e17b2272c58b09c90b3665482cd1b010fce22c86e084c3098449188fb122e24c427d88e907e624ba485c52b18792416381868706b907e61b382e503f20ee247dc2611246114c256890491d323a4260890491d30984229892283e307740f8426184c22f022f8c565177515be12b825b0add098649885f109e2365c474837311f6098427485f11236228448585d901363262639c0f918e51fa61ed85650fd117c664a85f0995b15945ff4c95926217d449785f911f632541c6426184c2246e494859f1142246c5ac455b8796156a649c59f1a8917c62f884ab122d17c648d85f111f6080429345f1926216c425f892f19261c046a085f1192b0dcc47445f18be224c2649c931191716c42e44c7d839a05fa5e0c4bf125d246e273890a908b08b45e04261908a176413088e902ce246a5dcc36505be2ee20c7c101031d2826270841f07aa10da439ca09020221ca63dc07f1b9531962ec8b6a98bb0bb41844c4d8ac60d02612c2d304b907f60fe8c24988b0bc437c4c4389522a42177c2ef0e321c7c33b86870b22160c654861b1b2531061b98e1e984b0b941dc4003887e000a60fc1b103c5303e2cf88151b212ffe1ed831082f705ec0c081cf062d2dfe015802f1866) (ReplayFast.packedGroup 6 0xe443f185ab05461cdc0ee853e8547019403182a302c2045402c42a383b21f8c1518d3e872312b4252438989721292101c0ab094a0e4425c87f08157129425e87b7072202ac28187790406129405d80b900ca018c40885450c7a04540b081d9095a0e243ff8c8f1a0e0e642478d7a8a8b0e4440887b70156080c252806500c635344e284ad02c20e643ff80f90d2d080e033806506de0cac3c68375106102ae0558811032b12f425240ab8f6e140c252806500c602ac0ec81dd095a05840ca80f9105102ae032806701560cac1b78503094a1edc256820316c2169429f42038daa1da2055c7b7094a02ac10184ad08de1e142e6870d0b221e641b883988a7f2b9c3db420381561edc28184a503b20774256819580ca018c3b48739020b04540b040ab80ca018c69f84590e061b1c23d80f91732116469f87030d8e11ec6b0804301f2122c28d8503017202ac03280630a8a14fc0a086191b72058410181850cb6041407180e5188e065463c454588de2eca29fc06500c62f742478c208a07129427cc4ad060212f402c44f580ce0194272879e899720a43e3412382460dac32f8599058912966888391175a001c3bf87b70faa0dd41c6439187222ddc0038ba487230e442b184a5094f001c3e644a58ace0e4626080bb01720e44003877f00ce0194399447d88be12d4238c4a900b1117e1a8866d127a2d140c882f908be1d54646446f8b5616b43c2445f8cda166448d8a6c83fb0d440fe42cf859e28fa202c4050a0510f61a48190861f1624187413385fa04ca108c53104220e8221bce3d056510d662a818d19890c2634181a080171f3c08083088013188c005800887e3034c65d43c78c7610a41e7439d8b5625da1aecd3b05950d662ec859b058311c42378030856310fc21e8d2e83ff158c35241db88621aba06fc07703fe037a0dec1db036e06c40de8c9e83b7076c0d781b91901076e22f8c76838301b42b98035144506461b48b42831f256c4c183f712e504be27b84f3147903ce2d0864c812310d4048843281170db444c405f85fa029a02ac05f095e0db444c84ab00be0154257808b0562063c4eb80f31562059c0808dc70cea19ec342850f025d063e0c7805f095e015455b418f831e017c25781670322114c4d54191895e017c4db84af00be1fa44ee418f85620644080808b03ba017c02a84af031e193c6b586c9163a371c4e841918116077402f8055095e12a454189bf02ce017c257808b137e0ac40e08a9481170ac402f84ab00aa0db41b285eb03222674507886d143a059c2538a031b8e040422d86750cf635bc287853f0d66064c23e841301160f2c21b89f8832301541b281911422064402a836506da017c50a84a71402266c43582b115ca2c0a0c8c36500be28940c88365094e28120c8c2b100be0db41b48365032212bc4d2816710e10646257845b08ea269443887bd1396064458e83d90d7a1b1436782c11ade15142a384cb031e317427a84f903b6082463d42b1895e12ac02a836906da017c1b285eb056223ac423891d02ce23f449281dd08a6241c48684a51222116c36c808b0dda24aa158c3690956017c02a891d124a13dc4994223839e05fa0c8c6890d922c72097ca650e4a2b12079c4a9150d017e079805f164a04ba099c13906861c5a097c4ab13aa04cc254805f01e60db4306812f10b904ce25480f300be0d941ae412f83ba0e6c57386950af22dba07dc49b135903ce1b4826080bf12a4255805506d20db4099836501f617ac02f87710ede1d9c39681670c35017e307813906d204cc02a836d01f6017c2458365068603cc11181d902b60ac42e787030bfe04bc0b3862d11e504be63c8beb0322038c097803501920f1a158c13306d212ac02a836d01f60d9441d8841107e0e74424422386da0154307834301e604e40998369095a1fe4254805f01f2122c0b0807506b2088c41e883f1086173c11b87030d8e079c1e583f105a1088e27e818705560ac463c8ca51942038c09780410412088a1acc60f027203e41a1816106da0154079836902660d9407d805f091631fc64e80e3025e18ec6dc835906de19e40b386cd11e519e6099836906ca0db4366883a86b331fc0718c9d01f232fc195835904c632e465782ab0082240c08240f381e605fc0e686f68c5b0b3448f461b8b9e1c0c2ff86c70db6079c3598b130796104c47f890f0d6e022c21b460f8266017c1b4836d106e12a446b805511b20d9425588d511b6077407d816708b6244c46f413389520d940998a0506ca0db4099810110dd04ce07d836d095204cc2f4cd810e1a1644714450b89e224d21f8c3f10dc50efe29682d0873b13dc1ce40ff8202223a07dc4a906d20db4334405f877e11d41b2836906da017c07d84ab0a16040407f88e48a1711d402a836d0b8e0da442f8839186e116c5db83cb179e0884520852905a10efe1b6805f077e12a442e43bf86ca0da41b6805f01f612ac25489b901ff07745ca850a81f7216447081010952265a02fc5ad00aa0da41b282f10baa17a430d84010b9a1c0c38086c70cfe183c02f80fb020203fc479875f11ee23c422d81e7167631141df890b11f1186e1b28369095617542f4860f020223d422988ee8c1f0db41b2886e8bd30d942ea84a9140917561b8860f1a79174604182b48b6700b400d812687e3165c2ca813b01ed))))) (q (q (q (ReplayFast.packedGroup 6 0x36b40b080a115b607f42f180d685470b7c45d4063864a00ac031428986c6232411982df0511077e11d81df06960c4c08582a283bf165c17b82f903be317a1b0c239023224f2178c2f106c116ee59388ba8a0703e4074443786ca0b7c281436b852e0aca144c4370511047e4a185ba8223165408883888043047c11c822b0041047e1b584d5055a047c100402186d6008410082c48c1f0d445ed446788ce04122f8c23b1789108611d84208b9b25441c945b786da1b5a0edc52716ae17ac0ed82b88b4313a42fc8d688b0b096c4d84581847618ca2bcc52f0a62044a2b6c25701890446088865e870f0e246b14137867e0e1c09b832a8acf0f546b141e586220f540f2442388b2108a26ec4dd0bd90e462d08103072115564b28718824b0f2c6b04113824a044a2a8c1d50189060607681808227044c018454585fa36da29fcad514d914d6283856c8a2b0444018450584720cea1d2c0ef02160e92281c351093513e66b8826089ef23a427b84ff147513d61b684df813613bc0d344cb830e383a1dac5f903f60ed225ec1011b29126e2fc8b3086e3139c59f40fb81f6252c07d89f5132903ee07d83710936258a1d8c3510761117e08e845e894f0b6417080c4894b35c407c8497978e2b5223ec15b050901961b6806486bb09ec59441cd839a304a0b9c2e502e50016002835c86b300141ac42c1800a0b02238c0050a0911be0028a38816b001405a419b800a066a1ebc00507ad10ae0028b9a87f7001458343f5800a2bea1e8c00516fd03be00280ee879b00141fa43a5800a14d21cfc00515a10e6600289a08723001468c4389800a1b8a199c005101105ce0028172864b00141fd42a3800a17c2118c0050d4108360028d82840300146ab41e9800a35520f2c0050de1077e00283d08387001457e410f800a0cca082c0050461031600280c4806300140184103800a34ea05ecc690dd616ac35a40bb8202040a05cc68d064902ae08a8ad480cf0d9416f819102aa0ee2032c09b0571018e0028cb080b30d440c14023800a2112010c005023e043a00ac02b0385001600284bf095e016400284c1094e0d340024007877a0f32002c065000e001401080ab05be09dc00a8067094a1d3a00ac021000a09dc05582df00ca001c00a80230e061b1c055806301f2019e49e805880cb005400383910046008424b80f9097a12d439387030d8e02ac16f80639b1a1d42011cd810b9216ac4004007895a0084055800705be1d22002c005002b008405582df0eb5001600280bb095a02ac1a484b900ce018c145823b002a03e40328ddb0172008c38140b988de1732032c23b00461c0c6c08b5d104d008e36387eb1b1a1ff200ac0ab0692019c031828b047612e408284bd102212b41b180bd01720194011801515ae0584162846f03b2166434d8bb10a3e1ab43fa8411066a13841f740bb815600141a4800700ce018c26f828a803f0d241b185f904020eca002c0ab03be0e4400285f9092e08042158b570de613c41b781e8800b11c40ef8391004202ac002806500c6007c00a84c301761f840f2820d074a0e7c1d3816116d6049a0f4c007071102ee39380bb0c1a20442298760817720441c880bd0176019c2b8855118360a8a0efc4bd03bd065612082ba804300840f48195081a02ac0338063068e0a320cac02103d202ac1a481950f7e1d52010c1e9015600841a8806700c61dcc1464021873207a423e80ab00ce01940318021067a200c146836f0aca0e3441040218042019c03187ab051208dc3c440218156008419e878a8043019c031801500420a341428565048d11f61cc85ad0b9a1c0c33b82eb060a0884055806700c60f6e1a882848733207c0f480630aca10441ed87de83d307a425a80ab06a207a4254839903d20164055893d047611f21cccbad0996001c07c806700c60a1411083990efe34f4381867716da137c3fc44cb83d2129608e805883d32eb41c881e901f2129400384cb0f89137e11d87cc894b2eb41c881e9094a02ec05c806716e202ac0aa8393030512961c880ab003e005409381f503060dbc003838d0fa90e461a880aa83d32eb4055806500c60e444088161098607640fa80070f8a1cc41cc877f0b5a17245d9870309e219dc0f487070e221d821ccc0ab00ce019440184f506de377c3ea4391975a02ac03380630722001c3e28731050a0e6411085550ec1125e055806500c608040b04399815617e41b18b30872317e41b38dee8713365c3ea42a3800e02ac07c8bab03b207d45d98b8b09e21fe40f48706841b02f405c851509e907a6032861e83cb019c03285850b020cc2051c1e901460792082c0ab00ca018c0fa8104832b02ac033806305be0652074c4df129102ae05583430fa203a425c87ec84070db44d141df895a0162074c2a301560d5c0ac815d01d21f7c56a875a81d302ac1018389097a057440884590b6e1edc0318d3f0e061c0436386d108f20f2c208827f041a125c24a80e9077a077c00387b700ce018c5e9831b1726301a1c4c2a3015612b40ac815d0ea22b543ec42a38f6e0a8c1018d3d0e1a164425e881117961cf2106c06509e2147410642a381560d5c055834b09f21de2101c0ab0406130425c81590f1a1e0c151872f0f022b543a242a381562efc1a5875c84070574055419584660a12055c0ab0f6e080c0ca88110712) (q (ReplayFast.packedGroup 6 0x8e611c8b00858f04bc695428f841e0b4a06bc53301ad02de14782c70515009605b816d004a0c9217ccd3314610b4e46782cf82a602aa156c0ab119d0a361a688b88513176426e425d8156093e5038d0e83bf2b0427d8aaa816f05b427080b70061054e0a9801f168a077c46441198bc60eb4241401f8232007c0ab86668233232400f81570879007e1a38145003e12bc08c8b4f02320d8c2c088c884572794464411984562d1408c836106c6018c127823304b308ec464424f868e0d8c15683a508c60b742b4824e82330464119841a8233007c2df834706c60ab459e859905f2055408c825d04b20b741448e0d0a9d0966142818304b207541c9428985ba09ac706834e8457007c257822b003e170c17a833706c6168c2c08b4f051a15a4167866b05110a3600f825b16e108ae11584af003d08ae151822a84bb051c250424f967a0a2c17b825c84570d1c167822b049e199c52383e70ad20e5a127c347074a08ec2b4824f051a0b4c19343a5868e2cf414282f7184a0c9e0aa818284570b3c1a3822b0cce0c361f382c5148d08ae5a2801f0b460c9c028830d04560e92193c01f0b7e0d1c59e82850b3209640aa8183028e12840ea8326869f16fc1e6855686930d3c2048348869f30ac2038d26864f0c9c1c941138fae044c0914349880630b200fc2cf003d08fe11f8c0886032f7c204840317c10a2620288b2847f101c672406780a60fb200fc01f047e019c21b83d3119d08fe1a4836307f62d240ab858d069d083e1a688c8803f083c1a3823f097e007c21b8289064e357c14582f706023092144c20f04760a22180c24d119d08fe261820f069a0a2210dc42b08b5083e1a38363041e2d141b0806300ce10dc10d84631175086e10d823e841f0e54180823b0436083a233c47f11790f4e1a4836307a60d242e3836304ea126c261446387aa2d9a10dc5c7049a15a20cac2ad0232168c10081950566027c057821a85af0b5c2e6412f89ee23a40978a4488b7302c2018c0c885710242038cf287f70d8c13d83d382ae0ab21cbcc270812344a162c2c51751044e24283d302250c562478d1c85df309c2038d1a80cf019c26142c59706136214fc0c31bf1083e130820f047f0d24033823f04db233c1008a74847f2b1c033c34d069217dc03388c8841f28941a68a1e837f176427186d6822315041ef8110809b14642a083df09d6367421c804d000a1e9c04e80b10cde359a05ec463037e0f0c19140ab815625a405e85a7041e22aa05ec0ab02d6214c05e8261096a2efc4b6410b94ca2c5c2c140bd815609b42d380bd021625b42e787030d8e22ac1b4823f062902f62d3826d0156255c0b58853130a07741308bbf12da12a41ef810d12ea088405e8bb50a0625f2136c0ab12d105ae05588ab0b4e02ac0b5897512d2015423380ab12d205ac4ba84a912da255c13085cf0c1a090638680f90b22125a0b5c0ab0b5617244b485a71156026c0b583f312d9083e1a58200821b150428c86ff021a046c1c4420186d20c5431f824104da0a7c08c82c482d70f7c338410b8a82047410740ab815622bc2ea88ac815716b40b580ab06d20bbc100831501f2042c08c83fb079610ac2e587030e1a1b1c2c8839708fe26f2215c201140a368411f42ef8b5a188a055c16b015616b413082eb0856116c17785cb1b2a1c046a084a502022da454944a58b5a172c3808d4116d2226a177c16b04c202ac215845b05d616b4177886e88b70bac2d68d950af22eda215c26105d602ac2d68a1f1b2a10ac44a8101151510ae44a84b50b5a2f5c55d42ef897a28120b5c5ad085627f2055c5ad06da02ac2e587030e1a19dc343859102d6116c277809b094a06a41308163062a0bbc4ed445b815616b4215c5cb0e1a16441cb89b482d703e408a84f8815716b40b581f7015627f20b5c633095228142d685c913fa026c3708a1f08b610ac50940ab815605ac56a463394161eec2d685c913fa13bc04d83f3140a045c50f862d8a320f7c3d382430009119e08a83148857015427785d90dae0f962e385fa862b090418a83e50b2e308a11fc0f9023208fa1f2c2410c7e0c542158597102902ae0fb80aa8403047410043d785f20bdc16883d507c600c21c1c45916f908fe085847f07960fea074c3df01d1083e1ef83dd0372119c107420187ae18fc120823f127e36741f28200858b0f54100411382260b120dfc463070606fa0b5c26101f205aa2bcc22101f21462106c671041a351a038c3bd00e1159e2298a668a5f0a5c14245158aca08ec5ff42c7858e0972090c4ed05a2373460c852f024214521eec6ff0a8215e428c423f86d20f741fd82d10b2e08fa089c5990225077e2b281de87a3009c1e84003819e000a167c363059d05b6270816c88cb17dc3944217805a085a22fc5dd122d108629785668373119448d416f837205ba038c40700e10f4600c83d087af18fc1eb43fb8c7e0fea167c3470842117a092c6c70249093620d862d02a70d2c4f2819104660b7c1268e3d059e0a140a981828c5b106c5a78b270b4f188c2d385ad1315188e2e4870d0b222f0230fc0930e450ae615d82d90571186e032820305b30b64150441b8f9223220fec23900a60ab2089c2f702262dec10040638696080403140d78836305a06ac5fb01a9028606b84ef0141035e1b3835103ea2ca2050c1f506ce) (ReplayFast.packedGroup 6 0x289c57c41ff8bea07fa0cac1010dde0652127c10d013904ee57b871c816b005c016813b08da02d41cc424d8b7a15642c2423b912e08ec496424b87aa0f8c0f4423b82022a3211cc89902022a42119c8bf020220d2115c2fd1b7902e6283841d017108662aa841e825f04d4097805e842f085c14541df83be2b3a10bc14f0655084e12d8bc8827b0bec23540b5816a04f206fc09305c2037a09ec38f1a2e04f202bc07500ad046e6b28e3d0659015e04c811b07c2015a043c0870ba1083e159820d9c7a0a12100c299161107f602483ec83cf19dc343819e83af056c0ab8ad48377309c08f8c5481d313ec074405985be06ec02c41cd85be05220dfc0d30431016616f805883771ac415b41ab8b0e2b62035c03700d505261b383510291067e2c18c7307b106560b38b12830720cc5df88bc83030d4403c82df06ca0acc307852e82d70dbc3054139813a29b2090c0790dcd008e00c802281430c6c090402786a20282011c0270045048e1328bba82430b0c12540d7963e14d406b40a786ce319204ec5bb012b04e40b581230b8e17ec04a88bb06da2c5404e848502410276276836d0ce606fc1c080111c2207341c740958b8e04e4091802102d617ec45d836d037e173c38186c7162a02741308a530c1a060407c83cb05a202542ca858f0b2e14c405385b7033e0ae20c0ca5303ce298a09cc4b502d622ec1b6809d03ee2c3c09c82d1062202542cb85890686042409a8791066102561b68094827312ac26885cb0e061b1c1e58138812b0b442988389012a0ae20b5c16b024629dc2e7870d0b2227f443d8a69037626d20b5c4b50042294c1308bbf10f505260fa83b88273294c6b08a5c82470a8c04e8123029215742a44123813a048c09c836709da22ec15982910952045c1bb81f5034a0dbc0b184d10b921c0c343835f1369048e04e813906ce22ec1598377070a048a0a9c1570301052619e809c8273027445d836505660aec71e8481067a0a1205ec33f03060524401409d92d204e445d809d0b5a02f2091c213054215946198c18817b172c3808d41164e29a45318a7317de29da04ec8bb0246085c0b5836d037e1f0c0a982d109c6027405e81630b5a172c381868717720a4417889b4813b22ec091821702d60db40df87c302a60e842b288bb0246085c0b5836d037e1f0c0a982d10b3e138c0108c3305b60e7c17f8095013a0b0418b85c7164e12742e24139824613a42cf8139032a05ac1c08b5900220b5c17141958272048c1b6859f01d605aa09cc123027205aa0a9c5310712025416d413983f60d9c2cf85a101d6163c1c082d10022117c6d48b0a824702ac45d8acd17722c9c16f8481052e0f6a08fc53d0c61047603180fb07ee047a077c40d098503ae2fc828881d316ac324409d87120d62026c0ad1821004e1e08013125d012e074804c8043012c0108b4f041d012e0108b4f0096232c1a5804b04d9014e00c809c8097054c0258b4f0155012e12688c90476054c16783390b020bd438784d50bd622ec02982d11b8216542c4804b023a095c091832f01d60cec1c44053919208ec45d83dd059e0ce4387805307aa065419c813916e202d412980ee832b0f2c07c84d10b921c0c3638466809710e4025809d086602c41e44191828e0caa0a1c3c506fd03be2e181530a0a2de409c87c11a2e03bc250412f98fa0caa08ec2f50662374408e4123971a345c19a411d85ea0cb40a9870f1c5e0cc40a18284822b16ac2d48aa28227102422840d792de0312010c34b004100be5ea80b6804b22141fb88928043054c0108369004a13041564029881e02da012c029097e0092014c02106d2096401085eb00522cdc01783130b2e0f5c089402f805e047406b811380420da446440d7869a130a017c4af004900a60108369051a00960a9802106d20ab2010c029069a08ac01080250052164c57640298052089c012815302d60e2c1274029804a19f40108029004a13a401781151a6e07dc0d28adb02c2098c29d402f8052009401084e9022a34dc0fb835c805312ac010c025005200843e984ef022500a60178025025e035c0148421119100a60978025005e035c0148515119100a6012812f005e035c014820f0321035e119861a8053035c01480250a9e19f2014c153004a035c097816b0abe281c3e48561148e17ec1c580290786004456e4029824615842af801b005a00a4261834904e20d3a0c8c5f10ad1044e340874c81af035c097802503220d34089895503fa0654012812f01ae0644113855f0b7225540fe8255069a00b410688c8832b13041f6419182a60e2c06b8011004a04bc2fd8adc81af04bc0128153011200840b584490ae2089c16a81910abe16e406b419182a60e2c50385fb15ba164c2a9825f04f613520c0c04702b606aa097c0250f6217c445c40638c4e253c1be893b133100961478025047208cc100832513ca0bdc2c685930b320b640ca4025851e2794193812f044e08e4536868100c6064417b8233097e00940c0861f0982164c0a9838b095e05540ab8147100e02dc0eb85d3167e254c1638953044e0e2c1a483c3086211342a6412f84720a3c536819113ca0bdc19384bf004a054c260838b0abe12bc0ab8807066e0d1c0978d0a868f0e2c61784071a510cde17780fa864f054c0558ac6864b1ea415942d38d1e34c41b983751271))) (q (ReplayFast.packedGroup 6 0x158c05582270716281c68040a3814608dc03882b501720b442cf8011019e158c00a834301be0304138815b029e055c195836f03362784045838d113503061a1820c814708dc168859f002201c406780550dfe028a05cc59f002208dc1688071019e01542f586ff0ac6005459380c301ea0ad40918109147e03bc06780c101860ad4150802b00aa17ac05c85c50285042606080ef01721aac1a1847d0a4d03d611b82d1085a167c0088071019e0aac37f80c1164e01541b285eb0ac6005407780b9044e03d207bc23904c103d600a80c102fe146c2b1843b01861134292838f01ea0a0c137834302a202ac33081bd140e33c46188cf901a2082a07ac0d704e2053c195825c81af305406880370c71033e2f68431057501c611b82d1019e09fc14086ff0ac600442cf80d70022167c6a282af019e09fc140807081af03bc02a85ed086201c2067cb27044d00462c785d90bbe2c9c11b87b3044e0b44171801116360aec140827f0289028e2b180ee802b00541b684df010a08dc10180a302ea351c20e84a6814733341b6801509be2b540768683168e351a00ac1eb03e6055411b836d09de026c0d48b2d00ca080c1dd841d002a0ae203acd5d057101c6614811f18ad01be067862a80d7348c18a8c9680d30084130402d8b2a165c07b4017804224b2000c2dd1c1a0b9416f8351002e10040348075050209a4128806f00e203040358275029e00b405181e500021bcc10b87330409000600b82e5080201d4140806b05be0004037807101460e9c0608d4305ca0b7434184c701ae08c414f86a502d2130a051c2df06a2005c2008075050209d4128806f01820b941348071005a053c05186f3042e1ccc2298984814713bc1b383a703561514569402d82ae07d41b38153008e17742f384ed09d2133c6d78ae1061200ac01680f50a6e166c24e824480e307d41b381570c8101be1a881f500d60d9c0b981d5039e0ecc2f1806e80d7055c5a0406980d2145c1a88037002d01a61a8801700d2112c01b406985ba0b941a881f5002e0d9c1d985e30de60ccc4a880379852101c68e4017802e0d4416e8e0d004f30a41408d24802f00041a8818505ca0e540688b090c3a122401381e1036606bc00b8cab1a1202140878d1e802f01ac0688b090c3a12241ca8185004e028c28d81e10366185c2eb8db31b9e00dc16f8017052a122c12284c5125d005e0348351093e005c18c8d07065236d467282a919e9009e1a881f500d6034458486190e2a06145778113089605cc0418c4e802f04fc3228017004d00de0688109006e2c2430c871503ea061408c851700e10466084803705ca020c087811386a207d46634109961218742448351030a0e540f089d3035e31e4584861d091206141ca89d3006e186438a81f506a201a40b082e5010a065c0878aef189500de584861d0912186438a835100d207d40b0806b06ce061417282dd072a1bcc1d985e30666112c01b81bd032e01c44e981b315de312201bc35105ba01ac17286f303ea0d9c1d985e30666112c584861d0912186438a806902c206141ca81e1006e065c038caef18a100de584861d091206141ca81e106a20b7403582e50de607d41b383b30bc60ccc2258001199600dc643406b800207d41a88185072a03040d681d5039e074c0688b090c3a12240f08cbf072a2c2430e848903c2185c6e782dd006e321464183ff1cba321a01bc3951612187424481e10c2e05945798dff1982330c64e821907560dec575400183ea0d441b3818505be0b941ca8089088e05cc0d681d5039e074c37983b303da0c7408c8aa9037e042413b826b026e044c00081210a26325c01b80d10746335c0358cbe806f0344584861d0912078465b4001822613c4261848b006e01c46448c9101a20b0c0004071826233940018cb2806f335c01b807082630c6c0988963101e2582089c0690226086c180831f069104260fa83510112111c0b981bf00d20d9c0e781d50766046416f82e515521014044844702e6073c0ea82df06a207d41b383b30bc62fec1728119155206fc03481a502120e1c2088a46837f07d41b38089088e05cc0e7835103aa0ecc2f181a502ae06fa102c8a908a625720dfc395030a0d440fa8089088e05cc0d681d5039e074c379828f037e2f741028be517da2fa431a80a10cb10816146863517f208145f941bf83ea0d44044844702e6074c1ca82df03aa073c379836707660c740f685e317f60b9408c8aa9034a042414785e10bb606140df8277070e08520dfcc0518022f645f381bf17e108560108247042a1044261428f84d209ac613428d8cae375c32c8ddd01ce12dc0b8848b098a0912038cd0700e2341212bc56918dd08ce11988a2848716e412b40fd81fa3102085c5910a8e15fc085422f848608bc018421980c202042218606829711642d784fb083e086464d87190e361c7436386010a86363424a851f0086052c1fc83c685172bcc6e7848f088a206401e42898bea0dc213dccad012909b61ef831084cb146404a42598bc62c3212bc5590539082e10582bf18f5026600c824301320b6a115c5d909c2273a05ac23700aa02d415c80990712308c018413d846e0b7c3c3809904ae08ac142813d0712096212bcbb904a6095c150425f895e2b0425787e908a6292a115c5c30455096603a803108420f5413d82d084ab) (q (ReplayFast.packedGroup 6 0x32cc069800318c2010c20981410d4e185c6e78165124616d402d851b0a22328c03e80e5035e061c302817103460ebc264845d05da14ac37d405b801a338c0a0861d091210fc030804f001e32cc06980890006318402680b1018a0af402d8ca309a6105202dc07d035e061c037404f801e32cc069800d19c633a422081b50a3a00fc0f1818509023024204800708a900fe672800d19c619646ff8141181237ac674803d8126248a01dc00d007e338a007cce5011610fc007803b001a338c0ad8c090282185c5798dff01a2016c026803d19d2149428883f519460af403e81b70c0d00ee0018c6101c6022a007c00d19c6003c30b8141015d003e245800d19c6373c4918ce4801b000c630800d18a6003c6728033019a06340c58cb31946056c604823f0382185c0a68c8905161dec674400d878610b4027800d007612e41f7403b801a1034026842d161635741cf803b009e0134216809f088e05dc5fa403b885a300a006c04d085a2c2c027809f07860fa41f584750006318401d8c09006a06146728089080e034403686191b72109c08380e1001a08bc1128cd48077013c026842d16160f0c20783e907d612d425d8b27046e025417c4033806630240018c61007608fc05640338066000c630815b1966053c6448ce5087e0234673808f001e0172047c1b10149017604480cd0a36147467484470a22328c02e800318c200ec026808f0c1205bc15e855119c1023621f80cd00760f040478621010f175c20b403399c600cc01fc40319c900ce671800318c200ec672803f0c4a1a8c043400f8146003c60484a90151003e05c8033001e32ca019c00318c20634019400f8916339405c80cd0006318401d806d087e185c6e783fd001e022c0468d590112000c630804d0e8200f46708ce9021e33b2054c99118a602e4672843f0916000c630815b029e32cc6448293036202a431040b98916000c6308401047e1a4c0ad8c531966053c1498c890c4a377430140b599d60a0466f4093891e024a058c00318c2074c0e481cf191232cc6518187183d02be0ad8c088073041409340038006055c604851b19ca08fc21f80d108aa00e436140ad8ae6032432840a99b9e2bcc1fe800f025900ce06980330ca5001e06982008007339400380030147103467540398bfa3022001c1471912055465981571812000c2478ce9087e034c00384ad009a338c01c8141077a1a9c30b861915e61c543488c530146328c0cb817d0a2210cc4bc40a380061234249805b00fa039c1d583b705e614ac2124087877a0f3a003c007010e055c11f8a47098633ac2ac80a2810f33942458157181205546598003010d028e1138cec800f121467180a308ea055c6048039000e0502051c40902ae3022003cce50c3210a4003408b829a3222026c0a30186339405c80b1015e02a40268cb30386337a026cc53181200cc21f80b5018e030406586250d761b0c22a851b009a131406380ad0526023c497808a8197122c24f8003191102e605c8ce90a3a32cc06e8cde817333a40618c530172028c60440c1816a0302061c0d919bd03066ff8572817300cc22080b50195022e630808b19cd02d611f80a381b6337a049c14f1911022e0c28189194603b43084087828e3222018c559006101d61138d2480e32d2c5a98464808b06a41488b848083173c1208b24806f08dc04e40318b7a16742ec81990a5a0f8c125859b06b208444984013808208dc0098311164e1fa401b80550b3e004401883cb0f66162413680150042316402280ab0686346c2e787030d8e01c46b08a8f07ee28d2038c8870d8e29ec3e78260808b01542f583cb1596022c52580c107962a441fb85b508b2184c23c84f10d96136c293840b02aa03dc2304041846e004c3f4803700aa1ecc2c4826d18b2130a01bc23700260c442cf80110bda10c403a403186ca0b7c06740138ac62c9c009822700622b2c29c87e9006e17ac02a8439055e292c55583f71a0500de018801119261fa42b18237021a097c2614031802614c411b803100aa2c5401b80ab068602d201bc531177235941d84031846e043459387e9002614e429885890b2e158c11b84c3086e02ac18c83430236089c68a8cf719b634741048045077a089432e86651b66135c15483cf19da09c45a640138ac608dc00a80110b3e205437f82d107aa01c404380cf06ca02e405182ab006e02ac0f48dab0062038406783650156024c21682ab00aa021c0778343026a030c0ed80d704e2055c272832b025e12442628cdb1a3a347c6388cf70412010403080810025035e1a1851b050a15bc15880d681870d0c0ad81ef0ada0a1201bc23705a2028c049859f002201c406786ff0fd202e402a80870ac6030c077815b02ba07bc14280c505aa00dc52540c38b3e004411b82d100e2033c2b18b270dfe1fa401080c30506022c06f8aca8187167c008823705a201c40678563164e2b2c37f87e90042030c0ac808b01bf01541e58a4b01820fdc67d40c38b3e004411b82d100e2033c2b18b270146024c21682ab0dfe1fa402a83cb002a030c07781db09e217ac02a80df01162b2c0108a4b01ea1b4c6c580c081eb1b1c23c8a9081bf115c1918a9c8183030453e40c381de1a740ed82230a12131c34d81610b360d0c2e240c19392121c48c40a3964e08dc03880a30b3e004416880cf06ca) (ReplayFast.packedGroup 6 0x23a05dc0b901622adc55c8bf713850236058808d156d02e603480b1156e12a404640b18042098425f84af0162017444489d501762a5a058c4c1001212ec2298a84811f2fdc54c405d898201162298008801b01740af804515be023c0228adf001a2d7c0228b81171e09e41038b50811f101c5c3400d80ba09bc006405d808a2e02026c40700110116026800900ba01143be405d84fa0a045cf4045808a09fc5cb4045809a0024203804515e209f45cf404d801a09fc2b082271745011613f828115c50036006804d008a02aa026c59f0b3a2b1a006c351173d0026523800d14920024126804c8013013402e8b4b13e229344af805d009a0024459844f04422ebc010889e8013002402eca49001b003418c802100ba0982006ca4d0b5e22d44af804d001a27c40298a46809b292c02688b500d2291c5178093011e02aa026c8b5148e292c01085cf0e0619dc517801510ee02c451a84a9009a03e40438221012d01b616681d906e6067a008c5f9002201b205ac02101632efc13040af90c2143203fc07f114102b6130835b13a9029e11080a6800300040a440a7814e2422054c1390442029e5db8988814b088401080a384c22edc455409f8b6a108a02dc05b04c1025e08684c2812b0dbc0cf409389ce0044239407b80f61c82047c31900b902364458bbf1501022e11b8064810308dc1274043813a025c088804280ff2edc452407d81361aa200ec0f9003901ee03e85cf00f501f601082610e061a1c31b87a480f720ac03d808d0ea61304229874a80f720bc047807b0e7e01f403f80810d72192c34289450f49020604087b880f70204415808f011601f403d807f0e7e1e943dc8813128a1a2c28787dd051209840c984b30fdd023e3ab87dd002a206a040c081011b12fc415408b8c861952040c08b011a20ac01080810eda12ec3f384c10f9612bc3fb880b15ee1a2c31b879c810312ec2608355095e17dc04086df0afe023c31b8092811f020436e86010ed61d8c3b284f31722023c3ba409381021b7430087970f361e4c2798b910f46023e1218822810301f404086b31a6a1f92046c08b102e201425787fb08ba01f40408021099a098436f857f0c6e2752045c82b0042022c3a3822b0f29022e2fb859d011a029c130807d00f618dc345850f0326022a046c4bb0fdd022e39a822b0e5502263818677010f0c2c1304075958e29d400a88ce80b738744ea403180b600c455a81670389016e018807517ee2b1c5598a1f04562322018c031098201d40188b3b08022fdc5658c5b0e321c7434386c70a86021c5fb84b9152100c622984fb0b62025403a808906e62fdc33b86db0e8600c46e385831c3a03e4110851913d628cc51b822b116100c636d874300ea02245fb818506e60df428d808b00b627b43d680fb006212ec4f7814b13d5022627d85b11c3e1c6438e86770d0e150c6bf8a9b08a60224045802111dd022e00f826081130f640c3858280eb2acc0448185011601d422989e880eb2d2c03a408b898202265fb808d011e022c565808909f616c404980958e3217ba049c6c70ab63582047cbf70a360be2046cbf714dd022e2008c5b0e321c6c38e86870d8e1c142a18c8b010e1304044c4b914a9021e27d8459029611ec265851e80eb13ec2d8807508a628b462d880f02f61c6451889e90cee007c4808dc7097628aa03ac45310e901c603889ce80e70df460e406f88ba13fc12a8d8a80db13a42db4065864209ea026c5410099008e015802280bb291c4af805d0ac60d14032832100e9019611b88b480bb2934525806510ee01744d44065806e22d2030ce1d0b06088407c832104c90176590821d044203e4080832104ca28d2009c2370026027202dca43149e26ac43c8ab313e501664c18abf06ea286a029c2df177208dc1bc404f859a2752026c4eb0c5901161a18b9e80871bfc04e403f8b5e2dca01ec13b17c500de00a803680772a2c552802104c2232450b8383112900d6080888c80670d940fa84ef013601640d3401d89de0db404d804500c9003e0b38e0e801b0dd45b9400789ce04e2001c0b5181208fc0018c61006a001c6738ce50782110c068806d010e185a004cb27148d001e0038c53001e32cc0018c61031a00ca003cce5001e32cc0018c61001a338c0048ca300fa06bc00e803b000e00fc044804d057a03140ea8ce11712337c1538053053500ee0018c61001e32cc0048ca3035e01f4003803f007600346718089009a19c400e82bd018a07546708b8900e633b200ec403087e0ef403080d3008615d434f4009800e00fc01d800d19c6100c21f800f1966034c2178089009a2d8c5b281cf018a0af400e819d0bda148c288848b093e32240d88008803b00fc0268089000e073c06282bd09a600346718403087e003c65980d301e232240d8801d0011001e0068ce3080610fc0078cb301a633a428e84550d86001c6f5803d181100fe01d800d19c6100c21f800f1966034c0018c61088e1074674803f036a14740f18455030a061c35f8ca30516072c644403b80761124676403b801e32cc0068ce300063184027803b0916127c6728c89087e100c3238d5b0c0500ee672804f001e000c01d8c090902011c02d852116ea134c631405b807630240238481009e003c001851116ea138c20a403b887e003467183bd00c200ec02784f1001e)))) (q (q (ReplayFast.packedGroup 6 0x1e04482e6800b00140078007049e0032007c00d000e0f7c60c85cf0e0619dc0108221047a02bc07c8086800b001445d400d919200160028139046e29b2002c00d000e12d400b8015097212a4002823704520d0c11a82210b9e1c0c33b80090042016c00981b9001e07a434e8213022a173c38186770e1a16440088e1d060a271c4ec857b016100460088017004223dc0f8839a8027001c2e787030cee17fc00b8011004203e4237830b02da23dc42188e70fe600f2007c005046a08a4003800d020600540dc805f08e1003600384b5002a0d0c00282370442173c3818677002e0044010808501061cec3bb830b016613f2002c00709d62cdc002800d04d209ac019400d800e00540078343097200dc2e3856919f900160038015068600dc00784b90b8e00142b48286800b001c00a83430972005c25480370026003c00485c70ad22e840028d1b1b4e12140068025086a095a01bc007001e00542e787030cee0044010825b103a00dc174803b03d206e41a180f9028e0c1c195816b11ed00ee02b8006806f001c02b8007002a13ac009825b0b8200441a18bc31792151459b81d1028e053c1e68b3303720a141c8821f054a03ca019c007002a12e400ec00906860bba009c01300220f92002c007002a12e400484eb0686015c1cb8157029e0b2c002825309c9005e008801d002e008450f8261119201044ed401d800e005c021823d045a0f7c08b80ae802f29b401b88ba8023173c38186770022001c01088ad00c22322009c4b5000d00460088015000d00461b282df0042173c19e87030d0e10dc009822100d20acc10782911c7a02f41b7835b002202b2009c437001e173c3818677000e12a4010805b0022387448a8bf7002d004600780070952271c5fb89de801f0204003c0070b8e003c11b8013009602743e18343002204f425585fa8023001c007803b00d22efc01b860d110e001c0078b2709a208dc04585cf0e061b1c01d80690012012c1a184591ac20f2c40685290df20c0c2018cd8801f00ec0038069016a173c38186770d0e030407c800f01362b5400e804f07e6271a007c03b0b9e1c0c3638033095a003c6b08a5a801f29c40078011006600ec06080f900ca0d0c03c8161157604a423b84ad01d2296a032c033095a00442e7870b0a86076453880b914cd00ce00885670011004605a85cf0e0619dc003806903ee004418580f90a7d004605a800f068607dc0038011044200cc032809b09ea080c56a81bb1c6609ac0c840658b9e1c0c33b800706da13a4008868700d229c44fd806d136500ce05a800703ae29b2007c0ab001e02d400380210066029c0c0403b800e171c01d8a8b046e004c025809d0f860d0c0328093027a130a032ca93071a28141b989bc8077001c04584ad00762942003c0710b9e1c0c00382210cee01a470e88ac800f234446480070b8e019403982d10b2a165c04a83430dee0dbc2858d96812b232404e8065000e171c04b40739192019404e80070b8e025c464809d000e019445e83cb075200f427085cf0e061b1c23c84571b7e092c1f188d10b8e01cc1c4893509e22ba4099407191920294038400791a22324034800700e2088459088ac800f22b4063833d11a23604381867700d23874110800701861a1c33b836703f6025437940c791a222bc2f488ac8187060c034407180ca01c2060c60d00d1012e045804a80c3018413040158972005205ac895016a2a2a05cc71314b502c62e787090a020fdc2a540af89d6370400240a9862e00f2027c04f095a003a027c1f7015207640fa804e815307640fa85cf0e1a1644054839b144102a60ec85cf0e16150c5d384f112e22c6401e404f9432013c55e401f8bb60732008c011003e29b2051c6fd0b06058c33a86150669023e4c789e306fa2b3a016c02d0711007670e858304420072006c00d0cc5023600680ea811300342c5407f801a352a03ec00d0cd501ce00688fa809708dc0384015801e01cc00a804b09520084038822101f20e7404485c880e7003c0388221004208dc03f4015801e00dc45d800f00e208840108015014501c6007809d00e213bc00a80210b9e1c0c055836704c2234445681f51c62079a038c00f049e01c44b68a93164626f2038c00f0642306c2e487011a8200841308bbf10a6226c12480730cd1003e05588c9001e011455d400f801e2b2427481fb0bf20b7c1da836f1b2e13c4293401f801a07ec2fc836500fa352c04d84f50d82381c13982b8801f01c400f800f13160bac2d68d95096a08ea007c00d06ca01c400f889501d600f40468d8104921c0c33b8687001e12d4057408d801a01c444a8365015203ac01e84e716b2190c4a0816704ce2ce41418b2e80e3007c494403d80e200f4058808d097e283a046c08f008901c605c808d016213bc03888c481770b1400440b98162298402988b6811f1304058403d807a12ec058403d816200f404684c1097e00242298a5f002a230a01ecab9011e02c453f80b9155a13042578009007a2a62047c08f01760234453801512cd02ee4bd808f8162023c0ff8ab4811f2ad4047808d002a298a047c0b1011e114c46140b9897e02c655b808d118a00dc55a408d811a02c455b408d9116023405a8a80811b12d4046408f89820022046caaf01622adc0348ab901762c841108139043a03e405c808d0a32) (q (ReplayFast.packedGroup 5 0x10c02580690afa0bac4b9818f0931003e0068001007a010c54284af0bee296401a85630012005c23f86c50da200144bf87590b4a001c1ca888f009601a401085b3003202dc0128221001e034c00580e10afa0bac4b9818f0256126200bc3cb002d00d60218aba8013002402280008013055c637828118cd00160068005000217dc3da8044800b003401a85f70f6a0014635800918d9001600685f70f6a00d46268341000e00f41f3804102b60a0403b81fd14b209640024035801a17dc3da8c4d000e008401e85b300ce00342608157017500ae01a8a84800300040038069007a03fc5424019804200f400c802b024d001e0fa8006803f158c0064007801a0d9c2fb83b9000e013c13a82770035001e00683670bee0ee416f800d000e17dc1b383b307720b2400f804701b6055c0d081c7050202140628341053d008e006830f1691007e006804f007a2d2c00f8563189a02dc1e88022803f013c003803d0619001e00684ef0bee0d9c1d98b4b03f2007c1dc8b53000d007e00685f7003e01fa027c4c10019012e5a5800c808712fc006404197a20134636403f895e003200bc017186a002461d4017802e0134696401b8036346a01ec4bb001900ee00685b90ab226c201ccaa7130613ec4c6403780c60b4c08e86128067157c0064031817e361a00dc04d184d0016048801b07862832000c4bf096a00040108437000900062fc84e903f6149c2fc8000804b33440268bfc8013100c00440178812002200ac3f70011004e20e803c802305e401e400f80a200e2006c013002e00cc006800f004a128c02a80d4801f004401d800d006e003c2d88031002a0dcc2f9871f021601a2018c48b008612d40194013801e00f40198031094600942588009002601bc0254013802e2c9c00940318066003401b800f0062004401d81dd0952009407e80148067005c0068037001e004c008803306e60052019c033001a00dc007804f1ad61b24010826100822ef418583cb04420efc01f804a809f003c38d8aff164e012a002c0050465012e0028aca808700140ef4041800a08e201dc005113100de0028a24806700145484031800a2b02012c0051555005600289e2801f0014567400d800a005c0068ac1000a00540498ac6801b0014008889913c60034567851b0062003c555400d800a005c1b28acf105a278c0128a91002222640108261047229d4563808d02da138404c800d08d215dc051836f011e07a461c4025800a01d400289e3000a226425484b50019005e00288ce802b001453a4013800a2b1a008c00500e9003e0028ac1007a2b3c44c802104c20654621400d800a2b3c56080311555) (ReplayFast.packedGroup 4 0x122c2d88037006a00141438d610d8a35046b780250022129c00980a909e200042f9403780160c8400f83a10622010c014803d079614a400b8021000a35843628261119a027c456402980160c8400f8bd500520c4200bc0170096011c0058037064208840218021007e1e3c0228baf12e5012e023800b006e0c841108b2700422cec1308baf1149011e01b800b164e234201bc043006e00fc0238aa0806f00fc02780450016007c021897306ea343401b8d24808f013c0224041808a2b0a00bc03f002d002e027800a804701140114037853e18a200cc045003100c601889a6806b098c134836a804b35dc27984ff1585000600080368047000402c400d8b7a003200cc0011435005e0008a0a801f0a74006400986ae0032003c00d097e003402e8a84800300341a9800d0982010c01e8001000b01145424001801a12bc000800b00a62302000c00d001625fc2c48563001200140ec800f001a002c0298563000a0554021804b0002001c463400f89f6147c37481251ac5002e02280348013010c00480451579002600684af0096158c0028155008601140008abf1542001e00a8c74800b011400684af000a00f4021804b000e01a40008a85111e00d42b1897f0b4a002400b847f0d8a1b440078161025200640058221016e0f440114019800a))) (q (ReplayFast.packedGroup 3 0x6942778a6c800f00fc01e804f000a0084022800704c22a7c0158b3513010016000814f000608dc190801f005d000e001801f1191000e0278001029e006a000c04f0016007c00180010076098c00d4003800a002c000815b04c609d400b801f0006003c2208011002600546868c9107e2028403d40138002088400b848b0086008400c8261004618bc01c4011801e13c400b829f0c5201aa007c00b002e122c00f8043001e00c4692400f8016007c69040058016007c00d4001808600a4020800b0642007c5ea80b702ae0e8418880490086162400785e3005210642c7803d00fa2cdc0168163071217941e58595002e) (q (ReplayFast.packedGroup 1 0x13c019801c800b000c0a78001001a096c019856a8007013c001804d044e3472001c227004e33fa000c043000a000c000803f028e053456d800706da) (ReplayFast.packedGroup 0 0x240008003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21915 : (runProg 6 (evenMask 217) (s21915,get4 s21915 0) p21915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u56 (R u54 (R u40 Z2881 40) 54) 56)
  have u52 := (R u56 (R u54 (R u40 Z2890 40) 54) 56)
  have u24 := (R u56 (R u54 (R u40 Z2894 40) 54) 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s21915 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4618 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z803 76),Z5609,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1818,Z6793,Z1818,Z1818⟩,Z3319⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5019,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1015 84),(R (R Z5764 u53 53) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 Z2173 108),Z7193,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3575⟩,⟨⟨Z459,(R Z5352 u38 38),Z459,Z459⟩,⟨Z1288,Z6080,Z1288,Z1288⟩,⟨Z2423,(R (R Z7704 u24 24) u55 55),Z2423,Z2423⟩,Z3858⟩,⟨⟨(R Z650 u93 93),(R Z5488 u50 50),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1578,(R (R Z6494 u24 24) u28 28),Z1578,Z1578⟩,(R u121 Z2949 121),(R Z4326 u38 38)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4690 u50 50) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,(R (R Z5642 u50 50) u127 127),Z864,Z864⟩,⟨Z1919,(R (R Z6841 u28 28) u99 99),Z1919,Z1919⟩,Z3372⟩,⟨⟨Z296,(R (R (R Z5204 u22 22) u53 53) u117 117),Z296,Z296⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5801 u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2241 u99 99),(R Z7310 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3633⟩,⟨⟨Z484,(R Z5397 u50 50),Z484,Z484⟩,⟨(R Z1365 u28 28),Z6224,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2481 108),(R (R Z7766 u28 28) u52 52),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3915⟩,⟨⟨Z699,(R Z5516 u93 93),Z699,Z699⟩,⟨Z1637,(R (R Z6564 u28 28) u52 52),Z1637,Z1637⟩,(R u126 (R u121 Z2997 121) 126),(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4945,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,(R Z5686 u127 127),Z908,Z908⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z6890 u24 24),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3428⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R Z5848 u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u76 Z2288 76) 108),(R (R Z7446 u28 28) u99 99),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,Z3690⟩,⟨⟨(R u76 Z573 76),(R (R Z5425 u50 50) u93 93),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1427,(R Z6308 u24 24),Z1427,Z1427⟩,Z2610,Z4114⟩,⟨⟨(R u7 Z725 7),(R (R Z5550 u93 93) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z6672 u55 55),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3059 121),(R Z4466 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4973 u50 50) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5726 u38 38) u50 50),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2112 121),(R Z7097 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3491⟩,⟨⟨Z387,(R Z5327 u93 93),Z387,Z387⟩,⟨(R u84 Z1220 84),(R Z5988 u24 24),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2382 126),(R Z7588 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3754⟩,⟨⟨(R u76 Z593 76),Z5452,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6408 u24 24),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u84 Z2702 84),Z4266⟩,⟨⟨(R Z779 u12 12),(R (R Z5580 u93 93) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1756,(R Z6757 u99 99),Z1756,Z1756⟩,(R u126 Z3200 126),(R (R Z4550 u38 38) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4646 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5616 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u40 Z1831 40),(R Z6808 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3323⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5029,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5773 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2187,(R Z7217 u28 28),Z2187,Z2187⟩,Z3593⟩,⟨⟨(R u76 Z467 76),(R (R Z5367 u38 38) u50 50),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z6120,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2431,(R Z7735 u28 28),Z2431,Z2431⟩,Z3862⟩,⟨⟨Z654,(R (R (R Z5495 u50 50) u53 53) u117 117),Z654,Z654⟩,⟨(R Z1600 u93 93),(R (R Z6508 u24 24) u99 99),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2955 121),(R Z4346 u50 50)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4714 u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R Z5652 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1923 u117 117),(R (R Z6847 u28 28) u55 55),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3378⟩,⟨⟨(R u71 Z318 71),(R Z5215 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z5810 u127 127),Z1108,Z1108⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z7355 u28 28) u99 99),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3644⟩,⟨⟨Z493,(R (R (R Z5404 u50 50) u53 53) u117 117),Z493,Z493⟩,⟨Z1384,Z6244,Z1384,Z1384⟩,⟨Z2507,(R (R Z7780 u52 52) u99 99),Z2507,Z2507⟩,Z3967⟩,⟨⟨Z703,(R (R (R Z5528 u53 53) u93 93) u117 117),Z703,Z703⟩,⟨Z1646,Z6580,Z1646,Z1646⟩,(R u57 Z3020 57),(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4951 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R (R Z5698 u53 53) u117 117),Z935,Z935⟩,⟨(R u71 Z2019 71),Z6908,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3445⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7454 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3710⟩,⟨⟨(R u76 Z577 76),(R (R Z5430 u93 93) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1432 76),Z6340,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2629,(R Z4206 u22 22)⟩,⟨⟨(R u71 Z740 71),(R Z5557 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),(R Z6721 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4482⟩⟩,⟨⟨⟨Z141,(R Z4980 u38 38),Z141,Z141⟩,⟨(R u84 Z1002 84),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2121 121),(R (R Z7121 u24 24) u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3501⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R Z6002 u99 99),Z1235,Z1235⟩,⟨(R u126 Z2390 126),(R Z7594 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3759⟩,⟨⟨Z612,(R (R (R Z5460 u38 38) u53 53) u117 117),Z612,Z612⟩,⟨(R u126 Z1544 126),Z6420,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2713 u120 120),Z4278⟩,⟨⟨(R Z784 u12 12),(R Z5587 u38 38),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1760,Z6766,Z1760,Z1760⟩,(R u126 Z3206 126),Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4658 u53 53) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z5626 u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6819 u28 28),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,Z3337⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5041 u127 127),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1023,(R (R Z5784 u53 53) u117 117),Z1023,Z1023⟩,⟨Z2208,(R (R Z7250 u28 28) u99 99),Z2208,Z2208⟩,Z3610⟩,⟨⟨Z473,Z5380,Z473,Z473⟩,⟨Z1337,Z6172,Z1337,Z1337⟩,⟨Z2449,(R (R Z7741 u28 28) u99 99),Z2449,Z2449⟩,Z3868⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5505 u53 53) u117 117) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R (R Z6528 u24 24) u52 52),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2959 121),(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4730 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z899,(R Z5661 u38 38),Z899,Z899⟩,⟨Z1968,(R Z6855 u55 55),Z1968,Z1968⟩,Z3385⟩,⟨⟨(R u71 Z322 71),(R Z5248 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,Z5821,Z1119,Z1119⟩,⟨(R u108 Z2279 108),(R Z7404 u99 99),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3651⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5414 u53 53) u117 117) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1391,Z6260,Z1391,Z1391⟩,⟨(R u121 Z2542 121),(R (R Z7830 u52 52) u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4074⟩,⟨⟨(R u7 Z710 7),(R (R Z5534 u38 38) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,(R Z6604 u99 99),Z1654,Z1654⟩,(R u57 Z3030 57),Z4434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4959,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R (R Z5711 u38 38) u50 50),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z6945 u55 55),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,Z3456⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1171 71),Z5956,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2334,(R (R Z7472 u52 52) u99 99),Z2334,Z2334⟩,Z3716⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5435,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6358 u24 24),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R Z2662 u99 99),(R Z4218 u22 22)⟩,⟨⟨(R u71 Z748 71),(R Z5564 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z6738 u28 28),Z1741,Z1741⟩,(R u108 Z3105 108),(R (R Z4498 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4989,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1006 84),(R (R (R Z5742 u38 38) u50 50) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 Z2128 121),(R (R Z7136 u28 28) u55 55),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3519⟩,⟨⟨(R u65 Z424 65),(R Z5341 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R Z6022 u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R Z7604 u55 55),Z2401,Z2401⟩,Z3789⟩,⟨⟨Z621,Z5473,Z621,Z621⟩,⟨Z1554,(R Z6448 u55 55),Z1554,Z1554⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4288⟩,⟨⟨Z794,(R (R Z5594 u53 53) u117 117),Z794,Z794⟩,⟨Z1764,Z6779,Z1764,Z1764⟩,(R (R (R Z3233 u55 55) u61 61) u64 64),Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4670 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5632 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1897 u53 53),(R (R Z6832 u24 24) u99 99),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3352⟩,⟨⟨Z292,(R (R Z5052 u53 53) u117 117),Z292,Z292⟩,⟨(R Z1049 u53 53),(R Z5790 u50 50),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2213 u44 44),(R Z7265 u99 99),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3618⟩,⟨⟨(R u76 Z480 76),Z5388,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1341,(R Z6192 u24 24),Z1341,Z1341⟩,⟨(R Z2453 u127 127),(R (R Z7751 u28 28) u99 99),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3882⟩,⟨⟨Z684,(R Z5512 u93 93),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6544 u28 28) u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2963 121),(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4938 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z5672,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6866 u99 99),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3422⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5834 u53 53) u117 117) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z7424 u28 28),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3663⟩,⟨⟨(R u76 Z529 76),(R Z5421 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u84 Z1422 84),(R Z6288 u52 52),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2589,Z4086⟩,⟨⟨(R u7 Z719 7),(R Z5544 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1658,(R Z6644 u99 99),Z1658,Z1658⟩,(R u121 Z3046 121),(R (R Z4455 u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4966 u93 93),Z88,Z88⟩,⟨(R u84 Z950 84),(R Z5717 u38 38),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u57 Z2086 57),(R Z7046 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3471⟩,⟨⟨(R u71 Z363 71),Z5319,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),Z5972,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2345,(R (R Z7524 u28 28) u99 99),Z2345,Z2345⟩,Z3733⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5441,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1461,Z6392,Z1461,Z1461⟩,Z2694,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨Z758,(R (R Z5572 u50 50) u93 93),Z758,Z758⟩,⟨Z1749,Z6750,Z1749,Z1749⟩,(R u126 (R u121 Z3156 121) 126),(R Z4518 u38 38)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5000,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1011 84),(R (R Z5752 u38 38) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7178 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3566⟩,⟨⟨Z440,Z5347,Z440,Z440⟩,⟨(R u121 Z1271 121),Z6056,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2405,(R Z7659 u55 55),Z2405,Z2405⟩,Z3835⟩,⟨⟨Z638,Z5481,Z638,Z638⟩,⟨Z1563,(R Z6468 u99 99),Z1563,Z1563⟩,(R u57 Z2941 57),Z4306⟩,⟨⟨Z798,(R Z5601 u38 38),Z798,Z798⟩,⟨Z1779,Z6784,Z1779,Z1779⟩,(R u126 Z3306 126),Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4622,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z808,Z5610,Z808,Z808⟩,⟨(R u40 Z1819 40),(R Z6796 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z3320⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5020 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1016 84),Z5766,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 Z2175 108),(R Z7195 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3579⟩,⟨⟨Z460,Z5354,Z460,Z460⟩,⟨Z1296,Z6092,Z1296,Z1296⟩,⟨Z2426,(R (R (R Z7717 u24 24) u55 55) u99 99),Z2426,Z2426⟩,Z3859⟩,⟨⟨(R Z651 u93 93),Z5489,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1579,(R (R Z6496 u24 24) u28 28),Z1579,Z1579⟩,(R u121 Z2950 121),Z4330⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4695 u53 53) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z5646 u127 127),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1920 u117 117),(R Z6842 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3373⟩,⟨⟨(R u7 Z304 7),(R Z5206 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,(R Z5802 u50 50),Z1103,Z1103⟩,⟨(R u108 Z2269 108),(R Z7322 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3635⟩,⟨⟨Z485,(R (R Z5399 u53 53) u117 117),Z485,Z485⟩,⟨Z1372,(R Z6232 u55 55),Z1372,Z1372⟩,⟨(R u108 Z2486 108),(R (R Z7767 u28 28) u55 55),(R u108 Z2486 108),(R u108 Z2486 108)⟩,(R Z3931 u38 38)⟩,⟨⟨Z700,(R (R (R Z5517 u53 53) u93 93) u117 117),Z700,Z700⟩,⟨Z1638,(R (R Z6566 u28 28) u55 55),Z1638,Z1638⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4399 u50 50) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4946 u50 50),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,Z5691,Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z6891 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3430⟩,⟨⟨(R u71 Z332 71),(R Z5285 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5849 u53 53) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2289 108),(R Z7447 u28 28),(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3691⟩,⟨⟨(R u76 Z574 76),(R Z5426 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6316,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R Z2611 u118 118),(R Z4118 u127 127)⟩,⟨⟨(R u71 Z733 71),(R Z5551 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z6708 u55 55),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z3060 121),(R Z4470 u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2115 121),(R Z7100 u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3495⟩,⟨⟨(R u1 Z389 1),(R (R Z5329 u38 38) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1222,(R Z5990 u28 28),Z1222,Z1222⟩,⟨(R u126 Z2384 126),(R Z7589 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3756⟩,⟨⟨Z599,(R Z5453 u127 127),Z599,Z599⟩,⟨(R u126 Z1539 126),(R Z6410 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u84 Z2707 84),Z4267⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5582 u53 53) u93 93) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1757,(R Z6762 u52 52),Z1757,Z1757⟩,(R u126 Z3202 126),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4647 u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z5621 u53 53) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6810,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z3326⟩,⟨⟨Z247,(R (R Z5032 u53 53) u117 117),Z247,Z247⟩,⟨(R u84 Z1020 84),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2189,Z7224,Z2189,Z2189⟩,Z3595⟩,⟨⟨(R u76 Z469 76),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6124,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2438,(R Z7738 u28 28),Z2438,Z2438⟩,Z3863⟩,⟨⟨Z657,(R (R Z5498 u50 50) u127 127),Z657,Z657⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6512 u24 24),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,(R u121 Z2956 121),(R (R Z4354 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4715 u53 53) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z5653 u38 38),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1955,Z6848,Z1955,Z1955⟩,Z3380⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1110,(R (R Z5812 u53 53) u117 117),Z1110,Z1110⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7356 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3645⟩,⟨⟨(R Z514 u12 12),(R Z5406 u50 50),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,Z6248,Z1388,Z1388⟩,⟨(R u57 Z2522 57),(R Z7795 u55 55),(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R Z4055 u22 22)⟩,⟨⟨Z704,(R Z5530 u93 93),Z704,Z704⟩,⟨Z1649,Z6592,Z1649,Z1649⟩,(R u57 Z3021 57),Z4422⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4952 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R Z5703 u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2023 71),(R Z6916 u55 55),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3451⟩,⟨⟨(R u7 Z336 7),(R (R Z5301 u22 22) u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R (R Z5864 u53 53) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7460 u55 55),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3712⟩,⟨⟨(R u76 Z578 76),Z5431,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6348 u55 55),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R (R Z2634 u52 52) u55 55),(R Z4207 u22 22)⟩,⟨⟨(R u71 Z742 71),(R (R Z5558 u93 93) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z6724 u99 99),Z1712,Z1712⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4483⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4983,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1003 84),(R Z5736 u38 38),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2123 121),(R Z7129 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3503⟩,⟨⟨(R u65 Z415 65),(R Z5338 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R Z6004 u99 99),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2391 126),(R (R Z7595 u28 28) u52 52),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3760⟩,⟨⟨Z615,Z5466,Z615,Z615⟩,⟨(R u126 Z1545 126),(R Z6424 u99 99),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4279⟩,⟨⟨(R u76 Z785 76),Z5588,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1761,(R Z6769 u28 28),Z1761,Z1761⟩,(R u126 Z3209 126),(R Z4566 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4659 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R (R Z5628 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,(R Z6822 u99 99),Z1871,Z1871⟩,Z3339⟩,⟨⟨Z289,(R Z5042 u50 50),Z289,Z289⟩,⟨(R Z1044 u22 22),(R (R (R Z5785 u53 53) u117 117) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2209,(R Z7254 u28 28),Z2209,Z2209⟩,Z3613⟩,⟨⟨Z476,Z5383,Z476,Z476⟩,⟨Z1338,Z6176,Z1338,Z1338⟩,⟨(R Z2450 u127 127),(R (R Z7746 u28 28) u52 52),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3875⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5508 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6532 u24 24) u55 55),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u121 Z2960 121),(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z5664,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6856 u99 99),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3386⟩,⟨⟨(R u71 Z324 71),(R (R Z5252 u22 22) u50 50),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u118 118),(R Z5822 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z2280 108),(R Z7413 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3656⟩,⟨⟨Z519,(R Z5417 u127 127),Z519,Z519⟩,⟨Z1392,(R Z6268 u99 99),Z1392,Z1392⟩,(R u121 Z2547 121),(R Z4078 u38 38)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5536 u38 38) u50 50) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,Z6620,Z1655,Z1655⟩,(R u57 Z3031 57),Z4442⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4962 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z945 84),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z6961 u28 28),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,Z3458⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5313 u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1172 71),Z5960,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,(R (R Z7473 u55 55) u99 99),Z2336,Z2336⟩,Z3718⟩,⟨⟨(R u76 Z583 76),(R Z5437 u50 50),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u84 Z1438 84),(R Z6360 u24 24),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2663 u99 99),(R Z4227 u22 22)⟩,⟨⟨(R u71 Z749 71),(R (R Z5565 u93 93) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z6740,Z1743,Z1743⟩,(R u108 Z3114 108),Z4506⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4990 u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2131,(R Z7145 u99 99),Z2131,Z2131⟩,Z3521⟩,⟨⟨(R u65 Z430 65),Z5344,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),(R Z6028 u55 55),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2402,(R Z7605 u99 99),Z2402,Z2402⟩,Z3823⟩,⟨⟨Z625,Z5474,Z625,Z625⟩,⟨Z1557,(R Z6452 u24 24),Z1557,Z1557⟩,(R (R Z2876 u120 120) u127 127),(R Z4290 u50 50)⟩,⟨⟨(R u76 Z795 76),Z5596,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1767,Z6780,Z1767,Z1767⟩,(R (R Z3234 u61 61) u64 64),(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5633,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1898,(R Z6833 u24 24),Z1898,Z1898⟩,Z3353⟩,⟨⟨Z293,(R (R (R Z5053 u53 53) u117 117) u127 127),Z293,Z293⟩,⟨(R Z1072 u117 117),(R (R Z5792 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z2216 108),(R (R Z7276 u52 52) u99 99),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3619⟩,⟨⟨(R u76 Z481 76),(R (R Z5393 u53 53) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1358,Z6200,Z1358,Z1358⟩,⟨Z2454,(R (R (R Z7752 u28 28) u52 52) u99 99),Z2454,Z2454⟩,Z3883⟩,⟨⟨Z685,(R Z5513 u93 93),Z685,Z685⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R Z6548 u28 28),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z2964 121),(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4939,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),Z5673,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1977,(R (R Z6867 u52 52) u99 99),Z1977,Z1977⟩,Z3424⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5839 u50 50) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z7437 u24 24) u99 99),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3665⟩,⟨⟨Z535,(R Z5422 u93 93),Z535,Z535⟩,⟨(R u76 Z1423 76),(R Z6292 u55 55),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2602,(R Z4100 u50 50)⟩,⟨⟨(R u7 Z720 7),(R (R Z5545 u50 50) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R (R Z6646 u52 52) u99 99),Z1659,Z1659⟩,(R u121 Z3047 121),(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4968 u38 38) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R (R Z5719 u38 38) u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2089 57),(R Z7058 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3472⟩,⟨⟨(R u71 Z366 71),Z5320,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,Z5976,Z1210,Z1210⟩,⟨Z2346,(R (R Z7530 u28 28) u55 55),Z2346,Z2346⟩,Z3735⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5447,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6400 u55 55),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2695,(R Z4246 u22 22)⟩,⟨⟨Z773,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),Z773,Z773⟩,⟨Z1750,(R Z6753 u24 24),Z1750,Z1750⟩,(R u126 Z3195 126),(R Z4526 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),(R (R Z5757 u53 53) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7179,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3569⟩,⟨⟨Z447,(R (R Z5348 u53 53) u117 117),Z447,Z447⟩,⟨(R u121 Z1276 121),(R Z6060 u24 24),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,(R (R (R Z7690 u24 24) u28 28) u99 99),Z2407,Z2407⟩,Z3837⟩,⟨⟨(R Z646 u93 93),(R Z5482 u50 50),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1564,Z6472,Z1564,Z1564⟩,(R u57 Z2946 57),(R Z4310 u127 127)⟩,⟨⟨Z800,(R (R Z5602 u38 38) u50 50),Z800,Z800⟩,⟨Z1782,(R Z6786 u99 99),Z1782,Z1782⟩,(R (R Z3315 u120 120) u127 127),Z4595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4623,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R (R Z5613 u53 53) u117 117),Z811,Z811⟩,⟨Z1822,Z6797,Z1822,Z1822⟩,Z3321⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5023 u50 50),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z5770 u53 53) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z2177 108),Z7196,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3589⟩,⟨⟨(R Z461 u12 12),(R (R Z5359 u53 53) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6100 u55 55),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2428,(R Z7733 u28 28),Z2428,Z2428⟩,Z3860⟩,⟨⟨Z652,(R (R Z5490 u53 53) u117 117),Z652,Z652⟩,⟨Z1584,(R Z6500 u24 24),Z1584,Z1584⟩,(R u121 Z2953 121),Z4334⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4702,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z5648 u53 53) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1921 u117 117),(R Z6845 u28 28),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3375⟩,⟨⟨(R u7 Z314 7),(R (R Z5211 u22 22) u38 38),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1104,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1104,Z1104⟩,⟨(R u108 Z2270 108),(R Z7333 u28 28),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3641⟩,⟨⟨Z486,Z5401,Z486,Z486⟩,⟨Z1373,Z6236,Z1373,Z1373⟩,⟨(R u108 Z2487 108),(R (R (R Z7768 u28 28) u52 52) u55 55),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3939⟩,⟨⟨Z701,(R Z5519 u93 93),Z701,Z701⟩,⟨Z1640,(R (R Z6568 u28 28) u55 55),Z1640,Z1640⟩,Z3018,(R (R (R Z4407 u53 53) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4948 u53 53) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z910,(R Z5692 u127 127),Z910,Z910⟩,⟨(R u7 Z1995 7),(R Z6899 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3441⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5852 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,(R (R Z7451 u28 28) u52 52),Z2295,Z2295⟩,Z3707⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5427 u53 53) u93 93) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1429 84),(R Z6324 u99 99),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2612 u118 118),(R Z4194 u22 22)⟩,⟨⟨(R u71 Z736 71),(R Z5552 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z6712 u52 52) u55 55),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z3069 u127 127),Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4977 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1000 84),(R (R Z5731 u38 38) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2117 121),Z7104,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3496⟩,⟨⟨(R u1 Z392 1),(R Z5333 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),(R Z5992 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 Z2386 126),(R (R Z7590 u28 28) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3757⟩,⟨⟨Z602,(R Z5455 u38 38),Z602,Z602⟩,⟨(R u126 Z1541 126),(R Z6412 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u84 Z2708 84),Z4275⟩,⟨⟨(R Z781 u12 12),(R (R (R (R Z5583 u53 53) u93 93) u117 117) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1758,Z6764,Z1758,Z1758⟩,(R u126 Z3203 126),Z4555⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4650 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5624 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1858 108),(R Z6811 u99 99),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z3327⟩,⟨⟨(R Z268 u22 22),(R Z5036 u50 50),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z1021 84),(R (R Z5778 u50 50) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2204,(R (R Z7241 u24 24) u99 99),Z2204,Z2204⟩,Z3596⟩,⟨⟨(R u76 Z470 76),(R Z5371 u38 38),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1322,(R Z6128 u24 24),Z1322,Z1322⟩,⟨Z2440,(R (R Z7739 u28 28) u52 52),Z2440,Z2440⟩,Z3864⟩,⟨⟨Z663,(R Z5502 u127 127),Z663,Z663⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6524 u24 24),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,(R u121 Z2957 121),Z4362⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4716 u53 53) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R Z5658 u38 38),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1957,(R Z6849 u99 99),Z1957,Z1957⟩,Z3382⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R Z5817 u50 50),Z1114,Z1114⟩,⟨(R u108 (R u76 Z2277 76) 108),(R (R Z7381 u52 52) u99 99),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3647⟩,⟨⟨(R Z515 u12 12),(R (R Z5407 u50 50) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1389,(R Z6252 u24 24),Z1389,Z1389⟩,⟨(R u121 Z2535 121),(R (R Z7801 u52 52) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4060⟩,⟨⟨Z705,(R (R Z5531 u93 93) u127 127),Z705,Z705⟩,⟨Z1652,(R Z6596 u52 52),Z1652,Z1652⟩,(R u57 Z3022 57),Z4424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4953,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5704 u53 53) u117 117) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6922 u28 28),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3452⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1167 71),(R Z5868 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7461 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5433,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u84 Z1435 84),Z6352,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2635 u52 52) u55 55),(R (R Z4212 u22 22) u38 38)⟩,⟨⟨(R u71 Z745 71),(R Z5559 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1734 u38 38),(R Z6729 u52 52),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4490 u50 50)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4984,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1004 84),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2125 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3505⟩,⟨⟨(R u65 Z418 65),(R (R Z5339 u93 93) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z6008,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2393 126),(R (R Z7596 u28 28) u55 55),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3762⟩,⟨⟨Z618,(R (R Z5469 u53 53) u117 117),Z618,Z618⟩,⟨(R u126 Z1546 126),Z6428,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4283⟩,⟨⟨(R u76 Z790 76),Z5590,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1762,Z6770,Z1762,Z1762⟩,(R u126 (R Z3210 u118 118) 126),(R (R Z4574 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z5630,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u38 38),(R (R Z6829 u24 24) u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3341⟩,⟨⟨Z290,(R (R (R Z5043 u50 50) u53 53) u117 117),Z290,Z290⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5788 u127 127),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z2210 u44 44),(R (R Z7255 u28 28) u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3615⟩,⟨⟨(R u76 Z478 76),(R Z5384 u50 50),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1339,Z6184,Z1339,Z1339⟩,⟨(R Z2451 u127 127),(R (R Z7747 u28 28) u55 55),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3880⟩,⟨⟨Z680,(R Z5509 u93 93),Z680,Z680⟩,⟨Z1606,(R Z6536 u28 28),Z1606,Z1606⟩,(R u121 Z2961 121),(R (R Z4379 u38 38) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4935 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),(R (R Z5668 u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6861 u52 52),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3388⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1125 u118 118),(R (R (R Z5824 u50 50) u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z7420,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3658⟩,⟨⟨(R u76 Z522 76),(R Z5418 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1393,Z6272,Z1393,Z1393⟩,(R u121 Z2548 121),(R Z4079 u38 38)⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,(R Z6628 u55 55),Z1656,Z1656⟩,(R u57 Z3032 57),(R Z4446 u50 50)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4964,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z947 84),(R Z5715 u38 38),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u40 (R Z2052 u38 38) 40),(R (R Z6999 u28 28) u52 52),(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,Z3469⟩,⟨⟨(R u71 Z361 71),Z5314,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2342,(R Z7491 u28 28),Z2342,Z2342⟩,Z3719⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5438,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u76 Z1439 76),Z6368,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2664 u99 99),(R (R Z4230 u22 22) u50 50)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5568 u53 53) u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1744,(R Z6741 u99 99),Z1744,Z1744⟩,(R u108 Z3117 108),(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4991 u38 38),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1008 84),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2136,(R (R Z7156 u52 52) u99 99),Z2136,Z2136⟩,Z3563⟩,⟨⟨(R u65 Z431 65),Z5345,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6032,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2403,(R (R Z7645 u28 28) u99 99),Z2403,Z2403⟩,Z3830⟩,⟨⟨Z629,(R (R Z5477 u53 53) u117 117),Z629,Z629⟩,⟨Z1560,(R Z6456 u28 28),Z1560,Z1560⟩,(R (R Z2877 u117 117) u127 127),(R Z4291 u50 50)⟩,⟨⟨(R u76 Z796 76),(R Z5597 u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1770,(R Z6782 u24 24),Z1770,Z1770⟩,(R u126 Z3302 126),Z4590⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),Z5636,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,(R Z6839 u28 28),Z1899,Z1899⟩,Z3355⟩,⟨⟨Z294,(R Z5056 u127 127),Z294,Z294⟩,⟨(R (R Z1073 u93 93) u117 117),Z5794,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u108 Z2221 108),(R Z7297 u28 28),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3620⟩,⟨⟨(R u76 Z482 76),Z5395,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1363 u28 28),(R Z6208 u99 99),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u40 Z2463 40),(R (R (R Z7753 u28 28) u55 55) u99 99),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3885⟩,⟨⟨Z686,(R Z5514 u93 93),Z686,Z686⟩,⟨Z1633,(R Z6560 u28 28),Z1633,Z1633⟩,(R u126 (R u121 Z2992 121) 126),(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4942,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R Z5679 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6872 u52 52),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,Z3425⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R (R Z5842 u50 50) u127 127),Z1129,Z1129⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z7441 u24 24),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3670⟩,⟨⟨Z538,(R Z5423 u93 93),Z538,Z538⟩,⟨(R u84 Z1425 84),Z6300,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2607 u118 118),(R (R Z4106 u53 53) u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5547 u53 53) u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z6652 u55 55) u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3048 121),Z4461⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4969 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R (R Z5721 u38 38) u53 53) u117 117),Z969,Z969⟩,⟨(R u57 Z2095 57),(R Z7072 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3488⟩,⟨⟨(R u71 Z368 71),Z5325,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),Z5980,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2377 126),(R Z7568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3737⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5448 u50 50),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6404,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u84 Z2696 84),Z4254⟩,⟨⟨Z774,(R (R Z5575 u50 50) u93 93),Z774,Z774⟩,⟨Z1754,(R Z6754 u28 28),Z1754,Z1754⟩,(R u126 Z3198 126),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5010 u38 38),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1013 84),Z5759,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7191 u24 24),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3570⟩,⟨⟨Z450,Z5350,Z450,Z450⟩,⟨(R u121 Z1277 121),Z6068,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2409,(R (R (R Z7695 u24 24) u28 28) u52 52),Z2409,Z2409⟩,Z3839⟩,⟨⟨Z647,(R (R Z5484 u53 53) u117 117),Z647,Z647⟩,⟨Z1566,Z6484,Z1566,Z1566⟩,(R u57 Z2947 57),(R Z4314 u93 93)⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1787,(R Z6791 u52 52),Z1787,Z1787⟩,Z3317,(R Z4598 u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z5615,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1825 40),(R Z6807 u24 24),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5025 u53 53) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1018 84),Z5772,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2180,(R Z7201 u55 55),Z2180,Z2180⟩,Z3591⟩,⟨⟨(R Z462 u12 12),Z5361,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6116,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2429,(R (R Z7734 u28 28) u99 99),Z2429,Z2429⟩,Z3861⟩,⟨⟨Z653,Z5492,Z653,Z653⟩,⟨Z1585,(R (R Z6506 u24 24) u99 99),Z1585,Z1585⟩,(R u121 Z2954 121),Z4342⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4706 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R (R Z5649 u53 53) u117 117) u127 127),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1922 u117 117),(R (R Z6846 u28 28) u52 52),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3376⟩,⟨⟨(R u7 Z317 7),(R Z5214 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R (R Z5807 u53 53) u117 117),Z1105,Z1105⟩,⟨(R u108 Z2271 108),(R (R Z7346 u24 24) u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3642⟩,⟨⟨Z491,(R Z5402 u127 127),Z491,Z491⟩,⟨Z1374,Z6240,Z1374,Z1374⟩,⟨(R Z2504 u104 104),(R Z7769 u99 99),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3947⟩,⟨⟨Z702,(R Z5524 u93 93),Z702,Z702⟩,⟨Z1641,(R Z6576 u99 99),Z1641,Z1641⟩,(R u57 Z3019 57),(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4950,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z915,(R (R (R Z5694 u50 50) u53 53) u117 117),Z915,Z915⟩,⟨(R u71 Z2018 71),(R Z6907 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3443⟩,⟨⟨Z334,(R Z5293 u22 22),Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,(R (R Z7452 u28 28) u55 55),Z2310,Z2310⟩,Z3708⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5429 u93 93),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u84 Z1431 84),Z6328,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2613,(R (R Z4199 u22 22) u93 93)⟩,⟨⟨(R u71 Z739 71),(R (R Z5553 u50 50) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z6720 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3071,Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4978 u93 93) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z5732 u38 38) u50 50),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2119 121),(R (R Z7118 u24 24) u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3498⟩,⟨⟨(R u1 Z398 1),(R (R Z5334 u50 50) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),Z5996,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2388 126),(R Z7591 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3758⟩,⟨⟨Z609,(R Z5456 u38 38),Z609,Z609⟩,⟨(R u126 Z1542 126),Z6416,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u84 Z2712 84),Z4276⟩,⟨⟨(R Z783 u12 12),(R (R Z5586 u93 93) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1759,Z6765,Z1759,Z1759⟩,(R u126 Z3205 126),Z4559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4654,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),Z5625,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u108 Z1859 108),(R Z6816 u52 52),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3333⟩,⟨⟨(R Z269 u38 38),(R (R Z5038 u53 53) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z1022 84),(R (R Z5779 u53 53) u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2207,(R Z7248 u28 28),Z2207,Z2207⟩,Z3609⟩,⟨⟨Z472,(R (R Z5372 u38 38) u127 127),Z472,Z472⟩,⟨Z1336,(R Z6168 u55 55),Z1336,Z1336⟩,⟨(R Z2448 u127 127),(R (R Z7740 u28 28) u55 55),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3866⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5504 u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6526 u24 24) u52 52),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,(R u121 Z2958 121),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R (R (R Z5659 u38 38) u53 53) u117 117),Z897,Z897⟩,⟨Z1959,(R Z6854 u52 52),Z1959,Z1959⟩,Z3384⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1116,(R (R Z5819 u53 53) u117 117),Z1116,Z1116⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z7401 u28 28),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3649⟩,⟨⟨(R Z517 u12 12),(R (R Z5413 u53 53) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1390,(R Z6256 u28 28),Z1390,Z1390⟩,⟨(R u121 Z2541 121),(R (R Z7822 u55 55) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4062⟩,⟨⟨(R u7 Z707 7),(R (R Z5532 u38 38) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1653,(R Z6600 u55 55),Z1653,Z1653⟩,(R u57 Z3029 57),Z4430⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4956,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R Z5707 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2035 40),(R Z6936 u28 28),(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z3454⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5871 u53 53) u117 117) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2325,(R Z7471 u99 99),Z2325,Z2325⟩,Z3715⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5434,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u76 Z1436 76),Z6356,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R Z2660 u99 99),(R Z4214 u22 22)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6737 u24 24),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4494⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4987 u53 53) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1005 84),(R (R Z5741 u38 38) u50 50),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u121 Z2126 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3517⟩,⟨⟨(R u65 Z422 65),Z5340,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z6020,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2394 126),Z7602,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3763⟩,⟨⟨Z620,(R Z5472 u127 127),Z620,Z620⟩,⟨Z1553,Z6440,Z1553,Z1553⟩,(R (R Z2874 u117 117) u120 120),Z4284⟩,⟨⟨(R u76 Z791 76),Z5593,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1763,(R Z6772 u99 99),Z1763,Z1763⟩,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R Z4575 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4667,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z5631 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6831 u24 24),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3351⟩,⟨⟨Z291,(R (R Z5046 u50 50) u127 127),Z291,Z291⟩,⟨(R (R Z1047 u22 22) u53 53),Z5789,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z2212 u44 44),(R (R Z7256 u28 28) u55 55),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3616⟩,⟨⟨(R u76 Z479 76),(R (R Z5386 u53 53) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1340,Z6188,Z1340,Z1340⟩,⟨(R Z2452 u127 127),(R (R Z7748 u28 28) u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3881⟩,⟨⟨Z683,(R Z5511 u93 93),Z683,Z683⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R Z6542 u28 28) u99 99),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u121 Z2962 121),(R Z4383 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4937,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z5670,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1975 u118 118),(R Z6863 u99 99),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3413⟩,⟨⟨(R u71 Z326 71),(R (R Z5260 u22 22) u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),(R (R Z5833 u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2282 108),(R Z7422 u55 55),(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3661⟩,⟨⟨(R u76 Z525 76),(R Z5419 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1421,Z6284,Z1421,Z1421⟩,(R Z2556 u117 117),Z4082⟩,⟨⟨(R u7 Z716 7),(R (R Z5540 u38 38) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1657,(R Z6632 u99 99),Z1657,Z1657⟩,(R u57 Z3034 57),(R (R Z4454 u53 53) u117 117)⟩⟩,⟨⟨⟨Z87,(R Z4965 u127 127),Z87,Z87⟩,⟨(R u84 Z948 84),(R (R Z5716 u38 38) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2083,(R (R Z7000 u28 28) u55 55),Z2083,Z2083⟩,Z3470⟩,⟨⟨(R u71 Z362 71),Z5317,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z5968,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2344,(R Z7522 u28 28),Z2344,Z2344⟩,Z3722⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5439 u53 53) u117 117),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6380,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R Z2665 u99 99),(R (R (R Z4239 u22 22) u53 53) u117 117)⟩,⟨⟨Z754,(R Z5570 u93 93),Z754,Z754⟩,⟨Z1746,(R Z6746 u52 52),Z1746,Z1746⟩,Z3119,(R Z4514 u38 38)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4998 u53 53) u117 117),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1009 84),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2145,Z7173,Z2145,Z2145⟩,Z3564⟩,⟨⟨Z436,(R Z5346 u50 50),Z436,Z436⟩,⟨(R u121 Z1270 121),Z6052,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2404,(R (R Z7651 u28 28) u55 55),Z2404,Z2404⟩,Z3833⟩,⟨⟨Z632,(R Z5480 u127 127),Z632,Z632⟩,⟨Z1562,Z6460,Z1562,Z1562⟩,(R u57 Z2940 57),(R Z4292 u50 50)⟩,⟨⟨(R u76 Z797 76),(R Z5598 u38 38),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1773,(R Z6783 u28 28),Z1773,Z1773⟩,(R u126 Z3303 126),Z4591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4686 u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,(R (R (R Z5639 u50 50) u53 53) u117 117),Z859,Z859⟩,⟨Z1902,(R Z6840 u28 28),Z1902,Z1902⟩,Z3357⟩,⟨⟨Z295,(R Z5196 u22 22),Z295,Z295⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5796 u50 50),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u108 Z2222 108),Z7298,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3632⟩,⟨⟨Z483,(R Z5396 u127 127),Z483,Z483⟩,⟨(R Z1364 u28 28),Z6212,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7758 u28 28) u55 55),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3886⟩,⟨⟨Z687,(R (R Z5515 u50 50) u93 93),Z687,Z687⟩,⟨Z1634,(R (R Z6562 u28 28) u52 52),Z1634,Z1634⟩,(R u126 (R u121 Z2996 121) 126),(R Z4392 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4944,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,Z5680,Z907,Z907⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6881 u52 52),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R Z5275 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R Z5846 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z7444 u28 28),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,Z3689⟩,⟨⟨Z545,(R Z5424 u93 93),Z545,Z545⟩,⟨(R u76 Z1426 76),Z6304,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2608 u118 118),(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z5549 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1669 1),Z6664,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u121 Z3058 121),Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4971 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),(R Z5725 u38 38),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2099 57),(R Z7088 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3489⟩,⟨⟨(R Z386 u104 104),(R Z5326 u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1219 84),(R Z5986 u24 24),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2380 126),(R (R Z7578 u24 24) u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3741⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5450 u53 53) u117 117),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6406 u24 24),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u84 Z2701 84),Z4263⟩,⟨⟨Z778,(R (R (R Z5576 u50 50) u93 93) u127 127),Z778,Z778⟩,⟨Z1755,Z6756,Z1755,Z1755⟩,(R u126 Z3199 126),(R Z4546 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5011 u38 38) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1014 84),(R Z5762 u50 50),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7192 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3572⟩,⟨⟨Z458,(R Z5351 u127 127),Z458,Z458⟩,⟨(R Z1282 u93 93),(R Z6076 u99 99),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2413,(R (R (R Z7696 u24 24) u28 28) u55 55),Z2413,Z2413⟩,Z3854⟩,⟨⟨(R Z649 u93 93),(R Z5487 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1574,(R Z6492 u55 55),Z1574,Z1574⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4322⟩,⟨⟨(R u76 Z802 76),(R Z5606 u38 38),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1788,(R Z6792 u55 55),Z1788,Z1788⟩,Z3318,Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21915 ok21915)
