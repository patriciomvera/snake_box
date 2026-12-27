import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s32265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008905281637974068) (lf 57349) (lf 57349)) (node (lf 87046200935750735069642768) (lf 864785691287486508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 8456699976) (lf 13624729795) (lf 13624729795)) (node (lf 811091) (lf 7305766411889671651336) (lf 811091) (lf 811091))) (node (node (lf 684626317392527492) (lf 128652189450342) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12416491657) (lf 12080431156) (lf 12416491657) (lf 12416491657)) (node (lf 8634058124478226456714) (lf 138001058430984) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3449251) (lf 7010456383720266088468) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 8634040080386325397528) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 100063611781174) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1130512368456482842) (lf 14698586323) (lf 14698586323)) (node (lf 3375413) (lf 111060741341206) (lf 3375413) (lf 3375413))) (node (node (lf 84122774184073) (lf 119852807815196) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 128657088397396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305041) (lf 1130512370872401982) (lf 15101305041) (lf 15101305041)) (node (lf 3506553) (lf 12349374500) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335431) (lf 14630469643) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 918828888695078956) (lf 1335331) (lf 1335331)) (node (lf 112163408068740) (lf 1053954471447314508) (lf 112163408068740) (lf 112163408068740)) (node (lf 1859763) (lf 7305577262904345001996) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 7822194189957278826520) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129204361715875) (lf 7896125296833490157620) (lf 129204361715875) (lf 129204361715875)) (node (lf 121510062301381) (lf 1130500272888872972) (lf 121510062301381) (lf 121510062301381)) (node (lf 3260687) (lf 828752501322055700) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 864785690750451740) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 8634058111277509328950) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653364932) (lf 1130534359092019232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162439) (lf 96767358402586) (lf 3162439) (lf 3162439))) (node (node (lf 50029859676187) (lf 117654455762972) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559221) (lf 128657893703776) (lf 12953559221) (lf 12953559221)) (node (lf 1603336999258325028) (lf 1130517869235929162) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 83571943637016) (lf 8781541983078813581350) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 4630618117) (lf 983051) (lf 4630618117) (lf 4630618117)) (node (lf 55528894341157) (lf 8634058105779951190060) (lf 55528894341157) (lf 55528894341157)) (node (lf 117661570228358) (lf 1053958869493825620) (lf 117661570228358) (lf 117661570228358)) (node (lf 25233924214) (lf 87970325725196) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433739) (lf 8633895965198249279512) (lf 1433739) (lf 1433739)) (node (lf 103915728511147) (lf 981883681524891700) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 1130507970007253012) (lf 14027448523) (lf 14027448523)) (node (lf 3195163) (lf 855785094202769428) (lf 3195163) (lf 3195163))) (node (node (lf 954862087250813074) (lf 98962892029980) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 190221619183690) (lf 1130511269750145062) (lf 190221619183690) (lf 190221619183690)) (node (lf 3490133) (lf 90170691190816) (lf 3490133) (lf 3490133))) (node (node (lf 1279039888305635340) (lf 128649974824988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105565935550622) (lf 105561169920064) (lf 105565935550622) (lf 105565935550622)) (node (lf 1126030764498763978) (lf 5903624711100845686792) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 83571944439832) (lf 7453376415266868084784) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 73735) (lf 1008922873824018516) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 819754093060210740) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 123153758863456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 210015244697710) (lf 7305766414088694906892) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 5435957257) (lf 864774699795087384) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 12214403126) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 1130511268676403222) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3162407) (lf 828750302432985110) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 15033171996) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 983112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101288607) (lf 138001058758704) (lf 15101288607) (lf 15101288607)) (node (lf 3408231) (lf 107762877497376) (lf 3408231) (lf 3408231))) (node (node (lf 1302683) (lf 8043600165833586163756) (lf 1302683) (lf 1302683)) (node (lf 106115288670369) (lf 112156897542216) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503516619794991923246) (lf 7231844327605877866504) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 11543863340) (lf 13960151120) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 286727) (lf 954863185621057590) (lf 286727) (lf 286727)) (node (lf 123705863954585) (lf 864785693166534700) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235375299) (lf 8043744298613848326220) (lf 15235375299) (lf 15235375299)) (node (lf 2023669) (lf 108860778528776) (lf 2023669) (lf 2023669))) (node (node (lf 614411) (lf 10200776728) (lf 614411) (lf 614411)) (node (lf 1515697) (lf 7822284277342989189172) (lf 1515697) (lf 1515697)) (node (lf 44535388921869) (lf 1130514566271811592) (lf 44535388921869) (lf 44535388921869)) (node (lf 3211529) (lf 6272613642368306118676) (lf 3211529) (lf 3211529))) (node (node (lf 3422773267) (lf 8634085116382599184408) (lf 3422773267) (lf 3422773267)) (node (lf 1450033) (lf 918834387595395126) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 1130493677161185312) (lf 14430134467) (lf 14430134467)) (node (lf 3522869) (lf 828750302701420570) (lf 3522869) (lf 3522869))) (node (node (lf 101715094462601) (lf 8456306716) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 14362116182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821409) (lf 1130534361105285182) (lf 17248821409) (lf 17248821409)) (node (lf 3416479) (lf 114360215797796) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 15033524320) (lf 1597579) (lf 1597579)) (node (lf 3422871587) (lf 8265096202707324796972) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 963886876946251860) (lf 1630279) (lf 1630279)) (node (lf 2007221) (lf 7305586270103599759372) (lf 2007221) (lf 2007221))) (node (node (lf 918828891447050372) (lf 774702707247513624) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1053936882281627786) (lf 8633995059783214399540) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 990906280989769924) (lf 1103490769752735756) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3227925) (lf 6494001592850987663380) (lf 3227925) (lf 3227925))) (node (node (lf 46732801155093) (lf 1008900880973791260) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 8634085132875273601078) (lf 12953460909) (lf 12953460909)) (node (lf 1098999269653250196) (lf 138001058660388) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3342663) (lf 12349292570) (lf 3342663) (lf 3342663))) (node (node (lf 10404368998033136959498) (lf 119853479051292) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 15704342628) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 16443375696) (lf 65427854647335) (lf 65427854647335)) (node (lf 810731505138958360) (lf 828759099868315690) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 9463472261) (lf 1138814) (lf 9463472261) (lf 9463472261)) (node (lf 11611185315) (lf 1008900882584829996) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 117654590095446) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056427) (lf 91268860657676) (lf 2056427) (lf 2056427))) (node (node (lf 1695879) (lf 112160387203096) (lf 1695879) (lf 1695879)) (node (lf 103915460059277) (lf 1008905279289163828) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 1130517865612050452) (lf 13893198023) (lf 13893198023)) (node (lf 3375389) (lf 12349243412) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 12214255644) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 12885737536) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 16443031590) (lf 14832853147) (lf 14832853147)) (node (lf 3359067) (lf 828759099197227040) (lf 3359067) (lf 3359067))) (node (node (lf 2214846491) (lf 7084360466799689891884) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8043735284817523802176) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 7674512142180183867400) (lf 876645) (lf 876645)) (node (lf 100064618266652) (lf 882809992917844030) (lf 100064618266652) (lf 100064618266652)))) (node (node (node (lf 1122439) (lf 123154362826848) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 8043600170231632674868) (lf 12416508069) (lf 12416508069)) (node (lf 113813212455107) (lf 8456700004) (lf 113813212455107) (lf 113813212455107)) (node (lf 2105537) (lf 111060070252556) (lf 2105537) (lf 2105537))) (node (node (lf 9731940489) (lf 1053925882802536472) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 1130517865746268182) (lf 14027448525) (lf 14027448525)) (node (lf 3309863) (lf 90170020102166) (lf 3309863) (lf 3309863))) (node (node (lf 7896026202252887867526) (lf 983068) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578646) (lf 119860458373196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698602655) (lf 1130517867491098672) (lf 14698602655) (lf 14698602655)) (node (lf 3285391) (lf 111061412429856) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 819749698234925100) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545776) (lf 116554944118856) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407344681134) (lf 87970057289736) (lf 131407344681134) (lf 131407344681134)) (node (lf 94567328940076) (lf 107764890763326) (lf 94567328940076) (lf 94567328940076))))) (node (node (node (node (lf 548899) (lf 12886040640) (lf 548899) (lf 548899)) (node (lf 123708011454617) (lf 918828887084433452) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412161093) (lf 1008918473428697164) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056439) (lf 5534689831825006821388) (lf 2056439) (lf 2056439))) (node (node (lf 1663115) (lf 83569594826776) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 864790092957876276) (lf 1400875) (lf 1400875)) (node (lf 5436448781) (lf 1130534357481406472) (lf 5436448781) (lf 5436448781)) (node (lf 3178765) (lf 7231844334202947633172) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 83570937593880) (lf 12013707411) (lf 12013707411)) (node (lf 1369129474381430828) (lf 8634031089679745056822) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8043744303020015894674) (lf 138001058627616) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244351) (lf 87971265249306) (lf 3244351) (lf 3244351))) (node (node (lf 101715631349897) (lf 112158642372636) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526455) (lf 123159932829786) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 16443277380) (lf 6913040483) (lf 6913040483)) (node (lf 3441023) (lf 882806693175001126) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 835595) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 954857687458938924) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 981901275455766612) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147479) (lf 7305604284502109274124) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 810731502521712664) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 954862083760619572) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 16442818572) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3277079) (lf 8781397857995132813332) (lf 3277079) (lf 3277079))) (node (node (lf 117108257235091) (lf 94566456066076) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450129) (lf 100064014663734) (lf 1450129) (lf 1450129)) (node (lf 1540295949585793046) (lf 1130514568150859812) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 3490121) (lf 7453376403172240179226) (lf 3490121) (lf 3490121))) (node (node (lf 119857371897994) (lf 123152148201500) (lf 119857371897994) (lf 119857371897994)) (node (lf 69823350956079) (lf 983142) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925227) (lf 16846274670) (lf 1925227) (lf 1925227)) (node (lf 954846692946640920) (lf 104465013653546) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 10000375941) (lf 105562176946240) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 94566053871660) (lf 12148056197) (lf 12148056197)) (node (lf 1477224663142137864) (lf 1008926170010091610) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2056381) (lf 7305703363693911605260) (lf 2056381) (lf 2056381))) (node (node (lf 7600842271574581133446) (lf 128653061865496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 1053941275965554740) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1130488178931875862) (lf 16040714439) (lf 16040714439)) (node (lf 3522845) (lf 8781532965983954173972) (lf 3522845) (lf 3522845))) (node (node (lf 84022336846697872777953286) (lf 100062269456412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 13690830920) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305051) (lf 138001058709546) (lf 15101305051) (lf 15101305051)) (node (lf 3375457) (lf 882806692772347936) (lf 3375457) (lf 3375457))) (node (node (lf 4228112411) (lf 8264952087519248678956) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 8634085138372831739968) (lf 175926222913568) (lf 175926222913568)) (node (lf 827437) (lf 7305586267904576503816) (lf 827437) (lf 827437)) (node (lf 105557411463175) (lf 936856486981271620) (lf 105557411463175) (lf 105557411463175)))) (node (node (node (lf 1122313) (lf 123154362990688) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 105565196386356) (lf 11879637129) (lf 11879637129)) (node (lf 129207314784459) (lf 1130484879457419272) (lf 129207314784459) (lf 129207314784459)) (node (lf 3195139) (lf 828744804740546580) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 918817894920978456) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 128655075131446) (lf 7449600047) (lf 7449600047)) (node (lf 14027432081) (lf 1130491477735243802) (lf 14027432081) (lf 14027432081)) (node (lf 3244331) (lf 936849887629803542) (lf 3244331) (lf 3244331))) (node (node (lf 18143619768341) (lf 963875879145439260) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091735) (lf 128656551526476) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159933730974) (lf 138001461477438) (lf 123159933730974) (lf 123159933730974)) (node (lf 3359091) (lf 828755800930730020) (lf 3359091) (lf 3359091))) (node (node (lf 53330676293663) (lf 112161729380396) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 119854821228616) (lf 1597507) (lf 1597507)) (node (lf 17248936145) (lf 93467615510536) (lf 17248936145) (lf 17248936145)) (node (lf 94566053412871) (lf 114361960628286) (lf 94566053412871) (lf 94566053412871))))) (node (node (node (node (lf 1204357) (lf 14227767303) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079192) (lf 94566456295468) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747289283) (lf 112158239916108) (lf 117111747289283) (lf 117111747289283)) (node (lf 2056419) (lf 6493920523659648335884) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 83571339657240) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994736874783047434250) (lf 98962757976116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912724082829) (lf 1130491476795719692) (lf 114912724082829) (lf 114912724082829)) (node (lf 3293453) (lf 87970862596116) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 1053925884144992280) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 963870382527004726) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 1130514567882424352) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440961) (lf 91269800181786) (lf 3440961) (lf 3440961))) (node (node (lf 828746454143238280) (lf 1053958868151468060) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 14630715482) (lf 106115288703129) (lf 106115288703129)) (node (lf 15772442787) (lf 1130517868967493702) (lf 15772442787) (lf 15772442787)) (node (lf 100064618266635) (lf 104464745218086) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 2483101701) (lf 15704342539) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 963864886311043116) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 116556286427220) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523800631) (lf 7010483400919983849484) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302673) (lf 810731504266543128) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 954862085505450036) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 1130491477332590612) (lf 7449747535) (lf 7449747535)) (node (lf 3424537) (lf 7231916391796985692180) (lf 3424537) (lf 3424537))) (node (node (lf 117110136316053) (lf 918833285130780700) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 100064014827574) (lf 3557187619) (lf 3557187619)) (node (lf 14430036119) (lf 1130496976098770982) (lf 14430036119) (lf 14430036119)) (node (lf 3342673) (lf 114359544709146) (lf 3342673) (lf 3342673))) (node (node (lf 18143888236557) (lf 6845923356) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 954868679756546112) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030076604459) (lf 828739306377019400) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008889888475185176) (lf 12349472816) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 13221666949) (lf 9060679752) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 1053936878858616876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979623499) (lf 1053962167626055770) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007261) (lf 891813890684928012) (lf 2007261) (lf 2007261))) (node (node (lf 3288473613) (lf 7896071238244798824472) (lf 3288473613) (lf 3288473613)) (node (lf 846771849111306380) (lf 1053941276905127988) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 1130496975025029142) (lf 53331750412361) (lf 53331750412361)) (node (lf 3277089) (lf 114359142055956) (lf 3277089) (lf 3277089))) (node (node (lf 100615582834835) (lf 589852) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759972) (lf 15033172040) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305037) (lf 1130514568553513002) (lf 15101305037) (lf 15101305037)) (node (lf 3514795) (lf 1071957877122252832) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 810742499382820908) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 1053947873035321408) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076833871) (lf 828747002958528520) (lf 61030076833871) (lf 61030076833871)) (node (lf 9328951324) (lf 13289062470) (lf 9328951324) (lf 9328951324)))) (node (node (node (lf 9740205138888510980100) (lf 9329115236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368201) (lf 117659824472116) (lf 1368201) (lf 1368201)) (node (lf 129207314768067) (lf 1130493675550572552) (lf 129207314768067) (lf 129207314768067)) (node (lf 3285391) (lf 82473304375316) (lf 3285391) (lf 3285391))) (node (node (lf 14027071633) (lf 954846690732048408) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 7896071254737473241142) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 1130500273828397082) (lf 5839167571) (lf 5839167571)) (node (lf 3211569) (lf 7674728322658879438870) (lf 3211569) (lf 3211569))) (node (node (lf 1261025489527685140) (lf 1053947873035026460) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 135802505322663) (lf 119860995244116) (lf 135802505322663) (lf 135802505322663)) (node (lf 23623114832) (lf 2007224) (lf 23623114832) (lf 23623114832)) (node (lf 3408249) (lf 7305703376888051138596) (lf 3408249) (lf 3408249))) (node (node (lf 53330676293661) (lf 11543560236) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 8053882952) (lf 13356277955) (lf 13356277955)) (node (lf 1712305) (lf 936849886690279432) (lf 1712305) (lf 1712305)) (node (lf 12080021515) (lf 114362497499206) (lf 12080021515) (lf 12080021515)))))) (node (node (node (node (node (lf 155653) (lf 98965107179572) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820304) (lf 7527136367765052981292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161600707) (lf 954875277900152908) (lf 14161600707) (lf 14161600707)) (node (lf 811059) (lf 7674701293364533772296) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 9060679782) (lf 106507) (lf 106507)) (node (lf 1515685) (lf 12080578612) (lf 1515685) (lf 1515685)) (node (lf 8634058124478159274122) (lf 1130507969201946632) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3514795) (lf 7305604288900155785236) (lf 3514795) (lf 3514795))) (node (node (lf 1812111379) (lf 963853891194765336) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 100064014434358) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1130514567479771162) (lf 14295916739) (lf 14295916739)) (node (lf 3391797) (lf 114359276273686) (lf 3391797) (lf 3391797))) (node (node (lf 101715094462613) (lf 123151745351708) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 14228062292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304993) (lf 1130514569895690302) (lf 15101304993) (lf 15101304993)) (node (lf 3539321) (lf 7305766427282834440228) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597575) (lf 14630871130) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 8633995055385167888428) (lf 2617548835) (lf 2617548835)) (node (lf 116561454579844) (lf 112158642733132) (lf 116561454579844) (lf 116561454579844)) (node (lf 1728691) (lf 7453151215494289850380) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 8264916047727113371672) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 783720904639398026) (lf 8043699249423435006004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 138001058463756) (lf 114912724033677) (lf 114912724033677)) (node (lf 3293455) (lf 7305649324896429572116) (lf 3293455) (lf 3293455))) (node (node (lf 29139004465171) (lf 94562832187420) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 981884782378696758) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364884) (lf 1130494776941264932) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211591) (lf 855785094605422618) (lf 3211591) (lf 3211591))) (node (node (lf 50029725442067) (lf 1053959967663112220) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 15033368672) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365639) (lf 16443326538) (lf 61029808365639) (lf 61029808365639)) (node (lf 83572212072472) (lf 111061815083046) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 2483200005) (lf 1138808) (lf 2483200005) (lf 2483200005)) (node (lf 55528894275589) (lf 981879284820557868) (lf 55528894275589) (lf 55528894275589)) (node (lf 963883583311200390) (lf 981902374967394390) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 25233924214) (lf 828752500785184780) (lf 25233924214) (lf 25233924214))) (node (node (lf 1695883) (lf 819738703521300504) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 981883681659109428) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1103489670777962516) (lf 14027448519) (lf 14027448519)) (node (lf 3244315) (lf 882806691967041556) (lf 3244315) (lf 3244315))) (node (node (lf 7822230218758660702340) (lf 1053941275965161500) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 119859653066816) (lf 12282388643) (lf 12282388643)) (node (lf 190221619183642) (lf 1130512369261789222) (lf 190221619183642) (lf 190221619183642)) (node (lf 3539285) (lf 7305658338692754096160) (lf 3539285) (lf 3539285))) (node (node (lf 1279038238836817932) (lf 128650914381852) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935485086) (lf 105561572573248) (lf 105565935485086) (lf 105565935485086)) (node (lf 1126030764498763946) (lf 828743704423596040) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 94567328481308) (lf 108863462883376) (lf 94567328481308) (lf 94567328481308)))) (node (node (node (lf 188423) (lf 1008923973335646294) (lf 188423) (lf 188423)) (node (lf 12282355879) (lf 7527091336166825705524) (lf 12282355879) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 123153759010912) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1720444884563640382) (lf 104463000387596) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3288604689) (lf 918817891968155672) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 112162400469046) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1103490770423824406) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3211559) (lf 7305631311597431685142) (lf 3211559) (lf 3211559))) (node (node (lf 118209782210711) (lf 819228) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 1032264) (lf 1499191) (lf 1499191)) (node (lf 15101255887) (lf 1130507971886301232) (lf 15101255887) (lf 15101255887)) (node (lf 3457383) (lf 7453376406470775062560) (lf 3457383) (lf 3457383))) (node (node (lf 12819095703) (lf 8264961094718503436332) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 1053954470104891464) (lf 141300197695649) (lf 141300197695649)) (node (lf 13503584176538181550126) (lf 7305631303900850290696) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 94567060275244) (lf 15973417070) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 286731) (lf 100064618807350) (lf 286731) (lf 286731)) (node (lf 123708011454623) (lf 8633941012189639344172) (lf 123708011454623) (lf 123708011454623)) (node (lf 8338874188302428700867) (lf 963882477154910284) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007267) (lf 111059801817096) (lf 2007267) (lf 2007267))) (node (node (lf 1155211) (lf 83567715778584) (lf 1155211) (lf 1155211)) (node (lf 1450121) (lf 8043645206227906461748) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 1130517864806744072) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227913) (lf 6493974571253223391252) (lf 3227913) (lf 3227913))) (node (node (lf 5570256915) (lf 1008889887468552216) (lf 5570256915) (lf 5570256915)) (node (lf 35737416622125) (lf 918834387998048310) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430134419) (lf 1130494776672829472) (lf 14430134419) (lf 14430134419)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))) (node (node (lf 88520954912905) (lf 112156897542172) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 128657222615126) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890896033) (lf 1103490773510832196) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359103) (lf 93469628776486) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 819207) (lf 1335443) (lf 1335443)) (node (lf 6644097059) (lf 954857685714108460) (lf 6644097059) (lf 6644097059)) (node (lf 47833655337027) (lf 981901273710936148) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023543) (lf 82472767504396) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (node (lf 1053937981793255562) (lf 918833288486420532) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 936861435992506508) (lf 1130512367516958732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162391) (lf 7231871355800711905300) (lf 3162391) (lf 3162391))) (node (node (lf 46732801187861) (lf 94564711235612) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686289) (lf 100062404050998) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 1130507971080994852) (lf 1761367) (lf 1761367)) (node (lf 3408201) (lf 104463939911706) (lf 3408201) (lf 3408201))) (node (node (lf 120407194820755) (lf 1053962166686400540) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211759) (lf 983140) (lf 35738356211759) (lf 35738356211759)) (node (lf 13208400242012121219142) (lf 16846028880) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 10201653272) (lf 96768432144426) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 10000343173) (lf 105557948628999) (lf 10000343173) (lf 10000343173)) (node (lf 12148056227) (lf 1008900882987483180) (lf 12148056227) (lf 12148056227)) (node (lf 44535120437257) (lf 1053959967663243350) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056411) (lf 828755799320117260) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 116558433779736) (lf 1433759) (lf 1433759)) (node (lf 103915728511141) (lf 8634085131775761973300) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695947) (lf 16442884116) (lf 1695947) (lf 1695947)) (node (lf 3391773) (lf 104463537258516) (lf 3391773) (lf 3391773))) (node (node (lf 47830836387863) (lf 864791188308672540) (lf 47830836387863) (lf 47830836387863)) (node (lf 169328347856932) (lf 128655746220096) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569883) (lf 16845684774) (lf 14698569883) (lf 14698569883)) (node (lf 3391835) (lf 7305703374689027883040) (lf 3391835) (lf 3391835))) (node (node (lf 2214846487) (lf 810742495758942252) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 954868680964603968) (lf 35738356162593) (lf 35738356162593)) (node (lf 876621) (lf 81372987424776) (lf 876621) (lf 876621)) (node (lf 229383) (lf 12752191550) (lf 229383) (lf 229383)))) (node (node (node (lf 1237127) (lf 123154631262304) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 819754094939258932) (lf 11208532105) (lf 11208532105)) (node (lf 129206509478091) (lf 128651317035110) (lf 129206509478091) (lf 129206509478091)) (node (lf 17248821441) (lf 114358605185036) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805715085) (lf 83570937364504) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 16442900502) (lf 15101206735) (lf 15101206735)) (node (lf 3326247) (lf 91269531746326) (lf 3326247) (lf 3326247))) (node (node (lf 7896026205551489900678) (lf 1032220) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512780695877238806) (lf 123158993305676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123159933796558) (lf 16443113520) (lf 123159933796558) (lf 123159933796558)) (node (lf 3309935) (lf 114359947362336) (lf 3309935) (lf 3309935))) (node (node (lf 35736342749213) (lf 819749698637578284) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595480224) (lf 1053958868151468104) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2105583) (lf 828752500516749320) (lf 2105583) (lf 2105583)) (node (lf 94567328956460) (lf 7674737351848366751806) (lf 94567328956460) (lf 94567328956460))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1105992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 94564711465004) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 1008918474770874444) (lf 55530505183301) (lf 55530505183301)) (node (lf 2023651) (lf 5903624713299868942348) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 83569729044504) (lf 1155085) (lf 1155085)) (node (lf 10994466657705893576714) (lf 954862082686779444) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5167947789) (lf 1130484879725854732) (lf 5167947789) (lf 5167947789)) (node (lf 3195149) (lf 7305631310497920057364) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 83571340247064) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227842879504) (lf 954863184614424630) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1744981) (lf 1130507970812559392) (lf 1744981) (lf 1744981)) (node (lf 3277119) (lf 7305649328194964455450) (lf 3277119) (lf 3277119))) (node (node (lf 6789122479188201341064) (lf 981901273039798300) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 14630551642) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181475939) (lf 16845930564) (lf 7181475939) (lf 7181475939)) (node (lf 3506559) (lf 891813892429758502) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 1138790) (lf 1089541) (lf 1089541)) (node (lf 11476983971) (lf 8043744281021662281772) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1008922871475208276) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121147447) (lf 7674539165976971395084) (lf 8121147447) (lf 8121147447))) (node (node (lf 81605370723245044590002182) (lf 810731502655930392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 954862083894837300) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 16845471756) (lf 1695823) (lf 1695823)) (node (lf 3293463) (lf 6494019607249497178132) (lf 3293463) (lf 3293463))) (node (node (lf 117110136283283) (lf 819754091852234780) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 1053942375477198902) (lf 12953460881) (lf 12953460881)) (node (lf 14430134471) (lf 1130517866685792292) (lf 14430134471) (lf 14430134471)) (node (lf 3195211) (lf 7674737332057157451802) (lf 3195211) (lf 3195211))) (node (node (lf 119857170497674) (lf 1053965465221333020) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823350956063) (lf 15704457322) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449960523) (lf 5460866824533992112136) (lf 7449960523) (lf 7449960523)) (node (lf 954846693215076376) (lf 882806693846089776) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 11074117765) (lf 112159246352456) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 94566456524844) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 1053962166686482522) (lf 1663051) (lf 1663051)) (node (lf 2105589) (lf 96766418878476) (lf 2105589) (lf 2105589))) (node (node (lf 1187857) (lf 10201530392) (lf 1187857) (lf 1187857)) (node (lf 846773498580123812) (lf 98964503035956) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1958095) (lf 1130491477466808342) (lf 1958095) (lf 1958095)) (node (lf 3178785) (lf 108861583835156) (lf 3178785) (lf 3178785))) (node (node (lf 84023517438318590189256710) (lf 1053942375476805660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 14227767368) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853205) (lf 1130507971483648042) (lf 14832853205) (lf 14832853205)) (node (lf 3408225) (lf 891813892027105312) (lf 3408225) (lf 3408225))) (node (node (lf 4228112407) (lf 810742497637990444) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421881) (lf 1008911877701107776) (lf 106115691421881) (lf 106115691421881)) (node (lf 630829) (lf 7674521149379438624776) (lf 630829) (lf 630829)) (node (lf 116557292929052) (lf 13154844740) (lf 116557292929052) (lf 116557292929052)))) (node (node (node (lf 40133852274697) (lf 123154363039840) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450151) (lf 12080185396) (lf 1450151) (lf 1450151)) (node (lf 120410416439491) (lf 1130485978969063432) (lf 120410416439491) (lf 120410416439491)) (node (lf 3219847) (lf 7231799298206673846292) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 918817895323631640) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 12214796342) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 1130493676758532122) (lf 15101206673) (lf 15101206673)) (node (lf 3260715) (lf 12349259798) (lf 3260715) (lf 3260715))) (node (node (lf 13745439023113) (lf 981890277923356700) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 13691191372) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159665295518) (lf 138001998348358) (lf 123159665295518) (lf 123159665295518)) (node (lf 3391859) (lf 7305676355290286866468) (lf 3391859) (lf 3391859))) (node (node (lf 35736342732825) (lf 119858310889516) (lf 35736342732825) (lf 35736342732825)) (node (lf 4765294659) (lf 123153356161096) (lf 4765294659) (lf 4765294659)) (node (lf 16040730801) (lf 96766150443016) (lf 16040730801) (lf 16040730801)) (node (lf 94567329103916) (lf 108864805060676) (lf 94567329103916) (lf 94567329103916))))) (node (node (node (node (lf 1335429) (lf 14227767307) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079184) (lf 7822338316140471222316) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747289221) (lf 112158642569292) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056403) (lf 828743704692031500) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743109) (lf 6641602569237720039448) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218878664867) (lf 98964100153396) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793849541) (lf 1130493675819008012) (lf 121509793849541) (lf 121509793849541)) (node (lf 3162383) (lf 8781370836397368541204) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 810742494416699420) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 8634040096878999814198) (lf 11879702701) (lf 11879702701)) (node (lf 186922681532436) (lf 1130517866417356832) (lf 186922681532436) (lf 186922681532436)) (node (lf 3506497) (lf 7305676349792728727578) (lf 3506497) (lf 3506497))) (node (node (lf 828750302635278472) (lf 116556286296092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 14630764634) (lf 12416622745) (lf 12416622745)) (node (lf 128658095751330) (lf 16443293766) (lf 128658095751330) (lf 128658095751330)) (node (lf 112159246352395) (lf 107763280150566) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 4630585349) (lf 15704612970) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 963864886713696300) (lf 15235113123) (lf 15235113123)) (node (lf 963883583311200390) (lf 116556689080404) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798679) (lf 7305631306099873546252) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433745) (lf 100065759117336) (lf 1433745) (lf 1433745)) (node (lf 3288702989) (lf 963869284357554228) (lf 3288702989) (lf 3288702989)) (node (lf 5302214727) (lf 1130493676355878932) (lf 5302214727) (lf 5302214727)) (node (lf 3490073) (lf 7453277320681902964756) (lf 3490073) (lf 3490073))) (node (node (lf 117110136283269) (lf 954862082686615580) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187603) (lf 12885491776) (lf 3557187603) (lf 3557187603)) (node (lf 135804116066455) (lf 1130500274633703462) (lf 135804116066455) (lf 135804116066455)) (node (lf 3375445) (lf 130852219371546) (lf 3375445) (lf 3375445))) (node (node (lf 15944730714125) (lf 128649974808604) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 105559827742784) (lf 106115691372703) (lf 106115691372703)) (node (lf 58830516477995) (lf 7453115184498247565320) (lf 58830516477995) (lf 58830516477995)) (node (lf 83571944226840) (lf 104465416306736) (lf 83571944226840) (lf 83571944226840)))) (node (node (node (lf 13221798021) (lf 9060728904) (lf 13221798021) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 1053936879261270060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081278531) (lf 123152148234336) (lf 50033081278531) (lf 50033081278531)) (node (lf 2007229) (lf 909828289194442764) (lf 2007229) (lf 2007229))) (node (node (lf 5435957261) (lf 864774698050256920) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580074636) (lf 1053941277307781172) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 1130500273559961622) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195173) (lf 130851816718356) (lf 3195173) (lf 3195173))) (node (node (lf 118207768879251) (lf 13690830876) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 819272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832804045) (lf 1130517867088445482) (lf 14832804045) (lf 14832804045)) (node (lf 3539297) (lf 104464342564896) (lf 3539297) (lf 3539297))) (node (node (lf 1319071) (lf 100067101294636) (lf 1319071) (lf 1319071)) (node (lf 106115691323553) (lf 105561170149440) (lf 106115691323553) (lf 106115691323553)) (node (lf 69826438324303) (lf 84671522357256) (lf 69826438324303) (lf 69826438324303)) (node (lf 9329115164) (lf 1071965575314260038) (lf 9329115164) (lf 9329115164)))) (node (node (node (lf 9731907717) (lf 8456536071) (lf 9731907717) (lf 9731907717)) (node (lf 12416589989) (lf 119858847760436) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478226456770) (lf 1130494775062216712) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 3293443) (lf 8781325800401094754324) (lf 3293443) (lf 3293443))) (node (node (lf 14027202705) (lf 8634031073187070640152) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 8043645207327418089526) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 138001058578458) (lf 6107603027) (lf 6107603027)) (node (lf 3244337) (lf 107762206408726) (lf 3244337) (lf 3244337))) (node (node (lf 1261025489527685128) (lf 105561169854492) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802505322647) (lf 123159530176596) (lf 135802505322647) (lf 135802505322647)) (node (lf 23623114784) (lf 2056376) (lf 23623114784) (lf 23623114784)) (node (lf 3424633) (lf 96768029491236) (lf 3424633) (lf 3424633))) (node (node (lf 35736342700049) (lf 128654404042796) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 8456536136) (lf 13624713411) (lf 13624713411)) (node (lf 140753461969072) (lf 12349145096) (lf 140753461969072) (lf 140753461969072)) (node (lf 12080734260) (lf 130855172161606) (lf 12080734260) (lf 12080734260)))))) (node (node (node (node (node (lf 286725) (lf 98965375615028) (lf 286725) (lf 286725)) (node (lf 87046201075363972919787536) (lf 7822284272944942678060) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 954875279242330188) (lf 15235342531) (lf 15235342531)) (node (lf 679987) (lf 104462731952136) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 9060728952) (lf 221195) (lf 221195)) (node (lf 1351817) (lf 12080627764) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (node (lf 3383707) (lf 7674539170375017906196) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 1008889886126374936) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 918834386253217846) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1130517866014703642) (lf 14295916691) (lf 14295916691)) (node (lf 3424565) (lf 130851950936086) (lf 3424565) (lf 3424565))) (node (node (lf 88520954929289) (lf 6711476252) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076626847213796245654) (lf 14228111444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17248821457) (lf 1130517868430622782) (lf 17248821457) (lf 17248821457)) (node (lf 3187075) (lf 104464611000356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 15033171975) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 918828890037256236) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 963886875201421396) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224480056518695862450) (lf 81373255860236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7527046280383705464964) (lf 774702705502683160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 8265060178308352278580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 1130507969470382092) (lf 121510062301325) (lf 121510062301325)) (node (lf 3326223) (lf 90169885884436) (lf 3326223) (lf 3326223))) (node (node (lf 29139004497941) (lf 954857684640038940) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450157) (lf 981884782781349942) (lf 1450157) (lf 1450157)) (node (lf 1098995421161226388) (lf 1130496975964553252) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227975) (lf 891813891624452122) (lf 3227975) (lf 3227975))) (node (node (lf 10404098780955983101962) (lf 117655797940252) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685058221) (lf 15033417824) (lf 12685058221) (lf 12685058221)) (node (lf 65428391780423) (lf 16845979722) (lf 65428391780423) (lf 65428391780423)) (node (lf 774702707851493400) (lf 114360350015526) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 4630683653) (lf 1032199) (lf 4630683653) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 1008900881242652716) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453701) (lf 1008923970986836054) (lf 44535120453701) (lf 44535120453701)) (node (lf 25233924214) (lf 90169349013516) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302663) (lf 105563317338136) (lf 1302663) (lf 1302663)) (node (lf 103915460059301) (lf 981883682867068980) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712335) (lf 1130512368053829652) (lf 1712335) (lf 1712335)) (node (lf 3277083) (lf 891813891221798932) (lf 3277083) (lf 3277083))) (node (node (lf 954862087049461892) (lf 98964099989532) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388627) (lf 123158187999296) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 1130514568285077542) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3359063) (lf 91270202834976) (lf 3359063) (lf 3359063))) (node (node (lf 1279039888305586188) (lf 128651317035036) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144030826654) (lf 918839883811356736) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1126030764498567338) (lf 7231790284410349322248) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 98965106622492) (lf 111062486171696) (lf 98965106622492) (lf 98965106622492)))) (node (node (node (lf 319495) (lf 117657073123414) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 7822239241346715402292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385855918090) (lf 128650914381924) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 210015244697662) (lf 7305793435686459179020) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5436088337) (lf 954846689523990552) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1130512368188047382) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227943) (lf 87970996813846) (lf 3227943) (lf 3227943))) (node (node (lf 6715326495144419672198) (lf 835612) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 116561923440716) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101255839) (lf 1130512369932877872) (lf 15101255839) (lf 15101255839)) (node (lf 3162479) (lf 7674737335355692335136) (lf 3162479) (lf 3162479))) (node (node (lf 1302679) (lf 819749696892747820) (lf 1302679) (lf 1302679)) (node (lf 141300197630113) (lf 112158239719496) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040943823) (lf 7453205256490795139080) (lf 16040943823) (lf 16040943823)) (node (lf 918828891312324652) (lf 7305793463174249873470) (lf 918828891312324652) (lf 918828891312324652))))) (node (node (node (node (lf 286739) (lf 12885426183) (lf 286739) (lf 286739)) (node (lf 106113677861009) (lf 864785694508711980) (lf 106113677861009) (lf 106113677861009)) (node (lf 1613893) (lf 981896875664425036) (lf 1613893) (lf 1613893)) (node (lf 2007251) (lf 114358336749576) (lf 2007251) (lf 2007251))) (node (node (lf 1269899) (lf 963853888912588824) (lf 1269899) (lf 1269899)) (node (lf 1515657) (lf 864790091213045812) (lf 1515657) (lf 1515657)) (node (lf 5167996941) (lf 16442785800) (lf 5167996941) (lf 5167996941)) (node (lf 3260681) (lf 828750302298767380) (lf 3260681) (lf 3260681))) (node (node (lf 10134659219) (lf 1008889887871205400) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 8265096208204882935862) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 1130496975696117792) (lf 14698569923) (lf 14698569923)) (node (lf 3408183) (lf 7305631313796454940698) (lf 3408183) (lf 3408183))) (node (node (lf 101715631349909) (lf 1053954470104891420) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416639157) (lf 14362280022) (lf 12416639157) (lf 12416639157)) (node (lf 141302345375905) (lf 1130512371275055172) (lf 141302345375905) (lf 141302345375905)) (node (lf 3383707) (lf 7305703377987562766374) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 819211) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 8634031084182186917932) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 8634058127770183745620) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523817079) (lf 828747003226963980) (lf 8523817079) (lf 8523817079))) (node (node (lf 385041) (lf 810731500642664472) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 1130514566540247052) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3211543) (lf 7453232284685629177876) (lf 3211543) (lf 3211543))) (node (node (lf 83418980732527781374738436) (lf 1053936877918584860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953460881) (lf 1053942375477182518) (lf 12953460881) (lf 12953460881)) (node (lf 1540295949585891398) (lf 1130511269615927332) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3424585) (lf 7305793443383040573466) (lf 3424585) (lf 3424585))) (node (node (lf 86871821664394) (lf 119854821228572) (lf 86871821664394) (lf 86871821664394)) (node (lf 35738356211743) (lf 1032292) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400242012121219110) (lf 1130534362313244752) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 10201686040) (lf 882806693443436586) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 11074084997) (lf 105562445217856) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 94564845912108) (lf 12148121765) (lf 12148121765)) (node (lf 1477224663142154308) (lf 117656200724566) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2105595) (lf 93467883945996) (lf 2105595) (lf 2105595))) (node (node (lf 1695903) (lf 123155503644696) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 1008905281033994292) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 16845537300) (lf 16040714443) (lf 16040714443)) (node (lf 3440925) (lf 7453367392674450538516) (lf 3440925) (lf 3440925))) (node (node (lf 47832447000599) (lf 963870381587218460) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856916) (lf 12885884992) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698504347) (lf 1130534359494672422) (lf 14698504347) (lf 14698504347)) (node (lf 3440987) (lf 96767761055776) (lf 3440987) (lf 3440987))) (node (node (lf 4228128799) (lf 7822230229749414133804) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 8634031095177303195712) (lf 175926223028272) (lf 175926223028272)) (node (lf 876589) (lf 828744803935240200) (lf 876589) (lf 876589)) (node (lf 229387) (lf 891820490707484740) (lf 229387) (lf 229387)))) (node (node (node (lf 1368199) (lf 123154362843232) (lf 1368199) (lf 1368199)) (node (lf 1368229) (lf 819754095073476660) (lf 1368229) (lf 1368229)) (node (lf 120410282221763) (lf 8456700006) (lf 120410282221763) (lf 120410282221763)) (node (lf 3162371) (lf 6124994653782087483412) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 918817893578801176) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 12214632502) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 16845553686) (lf 15101206733) (lf 15101206733)) (node (lf 3162411) (lf 7305703369191469744150) (lf 3162411) (lf 3162411))) (node (node (lf 7896026205551422750854) (lf 105557948629020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 13691027532) (lf 101717107957911) (lf 101717107957911)) (node (lf 1008926177661403294) (lf 16845766704) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3342703) (lf 130852622024736) (lf 3342703) (lf 3342703))) (node (node (lf 53328528793629) (lf 105564659515436) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933327044768) (lf 116556286296136) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1958097) (lf 90169080578056) (lf 1958097) (lf 1958097)) (node (lf 1053936879865249836) (lf 108864402407486) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 1106053) (lf 589835) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 1053936877918814252) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 55531042054213) (lf 1008918475173527628) (lf 55531042054213) (lf 55531042054213)) (node (lf 2023635) (lf 6124985642184786214924) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 1053925882802176024) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 981883680853655604) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082885) (lf 1130485979237498892) (lf 114912724082885) (lf 114912724082885)) (node (lf 3244301) (lf 7453205263087864905748) (lf 3244301) (lf 3244301))) (node (node (lf 10403111059) (lf 1053925882802782232) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 954863185017077814) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681647172) (lf 1130511269347491872) (lf 186922681647172) (lf 186922681647172)) (node (lf 3350935) (lf 90170288537626) (lf 3350935) (lf 3350935))) (node (node (lf 720660063086346376) (lf 116554944118812) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639129) (lf 14630568026) (lf 12416639129) (lf 12416639129)) (node (lf 7181492323) (lf 1130534361507938372) (lf 7181492323) (lf 7181492323)) (node (lf 3539327) (lf 936849888703545382) (lf 3539327) (lf 3539327)))) (node (node (node (lf 872488965) (lf 15704342535) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 963864884968865836) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1008922873220038740) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800679) (lf 84671790792716) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187979) (lf 8633886957998994522136) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 8634031088580233429044) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1130534357749841932) (lf 5436465227) (lf 5436465227)) (node (lf 3326231) (lf 7231889370199221420052) (lf 3326231) (lf 3326231))) (node (node (lf 99516071190661) (lf 12080021532) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 100064014680118) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 16443015204) (lf 14430134423) (lf 14430134423)) (node (lf 3293515) (lf 108861986488346) (lf 3293515) (lf 3293515))) (node (node (lf 981871590588432522) (lf 123153356161052) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11732417495893667069982) (lf 15704506474) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7449960491) (lf 5682227753418909384712) (lf 7449960491) (lf 7449960491)) (node (lf 963853892201398296) (lf 891813893100847152) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 13221601413) (lf 123154362794056) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1053936877919060012) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 119854821310554) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 855785093665898508) (lf 2105565) (lf 2105565))) (node (node (lf 1140957193) (lf 10201579544) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 1053941275965571124) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1130493676490096662) (lf 1712209) (lf 1712209)) (node (lf 3211553) (lf 111060607123476) (lf 3211553) (lf 3211553))) (node (node (lf 84023517546408279848181766) (lf 100064014286876) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 14362001480) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853197) (lf 1130511270018580522) (lf 14832853197) (lf 14832853197)) (node (lf 3440993) (lf 936849888300892192) (lf 3440993) (lf 3440993))) (node (node (lf 10805829787) (lf 8633886968994110799916) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 1008911878103760960) (lf 106115691421857) (lf 106115691421857)) (node (lf 1957999) (lf 82472499068936) (lf 1957999) (lf 1957999)) (node (lf 116557561364508) (lf 1071964475802632260) (lf 116557561364508) (lf 116557561364508)))) (node (node (node (lf 9739988966106397196292) (lf 9328967780) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 112162266251316) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 1130488177992351752) (lf 129206509461699) (lf 129206509461699)) (node (lf 3252619) (lf 7305586274501646270484) (lf 3252619) (lf 3252619))) (node (node (lf 14026940553) (lf 8043735262827291246616) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 12214845494) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 1130494776270176282) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3309867) (lf 104463671476246) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768329) (lf 105559827677212) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841239) (lf 13691240524) (lf 105015642841239) (lf 105015642841239)) (node (lf 119861130412190) (lf 138002266783818) (lf 119861130412190) (lf 119861130412190)) (node (lf 3252619) (lf 93469494558756) (lf 3252619) (lf 3252619))) (node (node (lf 53328528777241) (lf 123156845821996) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033730115) (lf 123153758814280) (lf 5033730115) (lf 5033730115)) (node (lf 2105553) (lf 882806691161735176) (lf 2105553) (lf 2105553)) (node (lf 94567329153068) (lf 114362363281476) (lf 94567329153068) (lf 94567329153068))))) (node (node (node (node (lf 1597573) (lf 14362001419) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 8043699245025388494892) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 116561924366530) (lf 112158642585676) (lf 116561924366530) (lf 116561924366530)) (node (lf 2056371) (lf 7010429357724455305228) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 94568200896536) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204361732267) (lf 98964502806580) (lf 129204361732267) (lf 129204361732267)) (node (lf 112713566560397) (lf 1130494775330652172) (lf 112713566560397) (lf 112713566560397)) (node (lf 3211535) (lf 6272631656766815633428) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 819749693805658140) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 963870384271835190) (lf 1450159) (lf 1450159)) (node (lf 117112149942421) (lf 16442982432) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522881) (lf 93468823470106) (lf 3522881) (lf 3522881))) (node (node (lf 828750302635262088) (lf 116556688949276) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526425) (lf 15033204832) (lf 12953526425) (lf 12953526425)) (node (lf 6778806309) (lf 16845946950) (lf 6778806309) (lf 6778806309)) (node (lf 123154362793995) (lf 7453376409769309945894) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1409392645) (lf 983047) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 8265123224305089069100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263053914246) (lf 1053958868151615572) (lf 113263053914246) (lf 113263053914246)) (node (lf 7986798647) (lf 7453205258689818394636) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 7084369463003828371480) (lf 1695889) (lf 1695889)) (node (lf 3020201997) (lf 963869284760207412) (lf 3020201997) (lf 3020201997)) (node (lf 7449731147) (lf 1130494775867523092) (lf 7449731147) (lf 7449731147)) (node (lf 3522841) (lf 96766955749396) (lf 3522841) (lf 3522841))) (node (node (lf 810731505810817156) (lf 981883680853491740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 112163071557696) (lf 12282405043) (lf 12282405043)) (node (lf 1108003719927611542) (lf 138001058676774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3391829) (lf 828752502127362080) (lf 3391829) (lf 3391829))) (node (node (lf 18143888187405) (lf 8053882908) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 105559961960512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407411962059) (lf 76974940848136) (lf 131407411962059) (lf 131407411962059)) (node (lf 83571944243224) (lf 7305793455477668479024) (lf 83571944243224) (lf 83571944243224)))) (node (node (node (lf 7231862348606289805445) (lf 9329164360) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 94566456688684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979639883) (lf 123153356193888) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810621) (lf 936849886958714892) (lf 1810621) (lf 1810621))) (node (node (lf 2214731785) (lf 8633941001194523066392) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 98964503199796) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 138001058545686) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227941) (lf 7305604289999667413014) (lf 3227941) (lf 3227941))) (node (node (lf 100615985504407) (lf 14227767324) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 835656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008927827197329612) (lf 16845717546) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3391845) (lf 7305793446681575456800) (lf 3391845) (lf 3391845))) (node (node (lf 10671579287) (lf 7084369473998944649260) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 105561572802624) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291535) (lf 6051252706886319079432) (lf 69826438291535) (lf 69826438291535)) (node (lf 9060728860) (lf 936859785516154954) (lf 9060728860) (lf 9060728860)))) (node (node (node (lf 10268778629) (lf 8456536075) (lf 10268778629) (lf 10268778629)) (node (lf 11879620745) (lf 123157382692916) (lf 11879620745) (lf 11879620745)) (node (lf 8043708269824413548682) (lf 1130496974085505032) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3318163) (lf 6493947549655459119124) (lf 3318163) (lf 3318163))) (node (node (lf 7674638256168252833928) (lf 954846691940007960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 864791190724673590) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1130507970409906202) (lf 6107619411) (lf 6107619411)) (node (lf 3260721) (lf 7674737329858134196246) (lf 3260721) (lf 3260721))) (node (node (lf 1261025489527668744) (lf 105561572507676) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 135801968320663) (lf 14227898452) (lf 135801968320663) (lf 135801968320663)) (node (lf 193520556703776) (lf 138004682702958) (lf 193520556703776) (lf 193520556703776)) (node (lf 3449251) (lf 891813892295540772) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 11543707692) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 8456552520) (lf 14161584323) (lf 14161584323)) (node (lf 974931) (lf 1071957875511640072) (lf 974931) (lf 974931)) (node (lf 954862086109429812) (lf 130855843250256) (lf 954862086109429812) (lf 954862086109429812)))))) (node (node (node (node (node (lf 548869) (lf 12214951990) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 8043645201829859950636) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161633475) (lf 954875279644983372) (lf 14161633475) (lf 14161633475)) (node (lf 1666396739890462770) (lf 107761266884616) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 352267) (lf 774702701744455704) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 864790089333997620) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 1130512367248523272) (lf 44535388921925) (lf 44535388921925)) (node (lf 3178761) (lf 84672327663636) (lf 3178761) (lf 3178761))) (node (node (lf 5570224147) (lf 1008889886260592664) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 8633995060882726027318) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 1130534358689366042) (lf 14698602707) (lf 14698602707)) (node (lf 3506485) (lf 6125039693076896153626) (lf 3506485) (lf 3506485))) (node (node (lf 101715631349911) (lf 8053653532) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653869361651826838) (lf 123159664394326) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206689) (lf 16845881406) (lf 15101206689) (lf 15101206689)) (node (lf 3219847) (lf 108862657576996) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 15033171979) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 918828890439909420) (lf 2886000675) (lf 2886000675)) (node (lf 116561924366468) (lf 8634040113371674230868) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007253) (lf 8781316788803793485836) (lf 2007253) (lf 2007253))) (node (node (lf 918828891648401546) (lf 774702706844860440) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1053937981860438154) (lf 918833286741590068) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 121509793800333) (lf 1130511268005314572) (lf 121509793800333) (lf 121509793800333)) (node (lf 3195157) (lf 6272640663966070390804) (lf 3195157) (lf 3195157))) (node (node (lf 46731190542357) (lf 981879282806915100) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766673) (lf 1008906378800791606) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 1130500274499485732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293511) (lf 936849887898239002) (lf 3293511) (lf 3293511))) (node (node (lf 85232590831888008332066826) (lf 117656200593436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565801316524) (lf 835684) (lf 105565801316524) (lf 105565801316524)) (node (lf 61029808136231) (lf 1130534361910591562) (lf 61029808136231) (lf 61029808136231)) (node (lf 810731504870522904) (lf 130853024677926) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 4630814725) (lf 1106046) (lf 4630814725) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 8634085127377715462188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 1008923972329013334) (lf 40136939708425) (lf 40136939708425)) (node (lf 3080313) (lf 7305658327697637818380) (lf 3080313) (lf 3080313))) (node (node (lf 1433735) (lf 10201137176) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 981883683269722164) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 1130514567077117972) (lf 16040730831) (lf 16040730831)) (node (lf 3293467) (lf 936849887495585812) (lf 3293467) (lf 3293467))) (node (node (lf 954862087250813060) (lf 98964502642716) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 819754100241744018) (lf 12885721152) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832853195) (lf 1130517866820010022) (lf 14832853195) (lf 14832853195)) (node (lf 3424599) (lf 93469226123296) (lf 3424599) (lf 3424599))) (node (node (lf 1302559) (lf 6715425585324827770924) (lf 1302559) (lf 1302559)) (node (lf 105015575691422) (lf 918839885153534016) (lf 105015575691422) (lf 105015575691422)) (node (lf 1126029114627145898) (lf 7305577260705321746440) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 98965375057948) (lf 114361021104176) (lf 98965375057948) (lf 98965375057948)))) (node (node (node (lf 581639) (lf 117656804851798) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 7896026217641687826484) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 128651317035108) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105569) (lf 108861046964236) (lf 2105569) (lf 2105569))) (node (node (lf 5436219409) (lf 83569595187224) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 1130514567211335702) (lf 123709085573325) (lf 123709085573325)) (node (lf 3260711) (lf 7305649325995941199894) (lf 3260711) (lf 3260711))) (node (node (lf 7895918115861830975622) (lf 15704342556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503578662) (lf 117661435084876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698602703) (lf 1130514568956166192) (lf 14698602703) (lf 14698602703)) (node (lf 3244399) (lf 108862389141536) (lf 3244399) (lf 3244399))) (node (node (lf 1564831) (lf 8633895976193365557292) (lf 1564831) (lf 1564831)) (node (lf 7121298999747529801888) (lf 112158642372680) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040943791) (lf 7674566185375712411656) (lf 16040943791) (lf 16040943791)) (node (lf 94564711235595) (lf 7674728344649111994430) (lf 94564711235595) (lf 94564711235595))))) (node (node (node (node (lf 548883) (lf 12886007872) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 864785694911365164) (lf 123705863905425) (lf 123705863905425)) (node (lf 46734143692867) (lf 981896877006602316) (lf 46734143692867) (lf 46734143692867)) (node (lf 2007219) (lf 130851011411976) (lf 2007219) (lf 2007219))) (node (node (lf 1400971) (lf 981868287690506264) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 8633941016587685855284) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388872717) (lf 16845438984) (lf 44535388872717) (lf 44535388872717)) (node (lf 3293449) (lf 7010483405318030360596) (lf 3293449) (lf 3293449))) (node (node (lf 10403094675) (lf 1053925882802765848) (lf 10403094675) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 954863183272247350) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1130500274231050272) (lf 14698569875) (lf 14698569875)) (node (lf 3424567) (lf 7674566195271317061658) (lf 3424567) (lf 3424567))) (node (node (lf 101715094446217) (lf 112158239719452) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 14362329174) (lf 101717107974297) (lf 101717107974297)) (node (lf 1153045214430625952) (lf 1130517868833275972) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3408255) (lf 96768163708966) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 1138788) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 954857687056285740) (lf 12013838499) (lf 12013838499)) (node (lf 56630151028807) (lf 981901275053113428) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147495) (lf 7010456379322219577356) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 8043591147639215128600) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 8265096207105371308084) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1130517865075179532) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3227927) (lf 91269397528596) (lf 3227927) (lf 3227927))) (node (node (lf 99516071190675) (lf 94566053412892) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581233) (lf 100063612010550) (lf 1581233) (lf 1581233)) (node (lf 1540295949585891350) (lf 1130512369127571492) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3457353) (lf 107762474844186) (lf 3457353) (lf 3457353))) (node (node (lf 981871590588432522) (lf 123152013983772) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956087) (lf 15704342630) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400238163494748198) (lf 16443621486) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 83571943997464) (lf 12349423658) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 13221568645) (lf 1053947873035026443) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 1053936877919043628) (lf 11611185285) (lf 11611185285)) (node (lf 1477220814650114056) (lf 117656200872022) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056413) (lf 828759097855049740) (lf 2056413) (lf 2056413))) (node (node (lf 1695919) (lf 10201366552) (lf 1695919) (lf 1695919)) (node (lf 103915728511117) (lf 98962892423220) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695943) (lf 1130534358286712852) (lf 1695943) (lf 1695943)) (node (lf 3490077) (lf 107762072190996) (lf 3490077) (lf 3490077))) (node (node (lf 47832447049751) (lf 981884780365135900) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347742228) (lf 12885934144) (lf 169328347742228) (lf 169328347742228)) (node (lf 9224362949183415074970) (lf 1130500274902138922) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 855785095008075808) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 8043591158634331406380) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 1008911876358930496) (lf 175926223028256) (lf 175926223028256)) (node (lf 827469) (lf 7231799291609604079624) (lf 827469) (lf 827469)) (node (lf 1138716) (lf 909834889216999492) (lf 1138716) (lf 1138716)))) (node (node (node (lf 1630343) (lf 1053965467167572064) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 819754096684089396) (lf 12416589991) (lf 12416589991)) (node (lf 129206375243971) (lf 1130480481410842632) (lf 129206375243971) (lf 129206375243971)) (node (lf 3187075) (lf 6272568606372032331796) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 8633995044390051610648) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 12214648886) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 1130534358420930582) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195179) (lf 96767089967126) (lf 3195179) (lf 3195179))) (node (node (lf 1253401) (lf 918839882200645660) (lf 1253401) (lf 1253401)) (node (lf 105015777091751) (lf 13691043916) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159933796510) (lf 1130534360165761072) (lf 123159933796510) (lf 123159933796510)) (node (lf 3482023) (lf 7305658340891777351716) (lf 3482023) (lf 3482023))) (node (node (lf 35736342749209) (lf 11543314476) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602263833815416992) (lf 116556688949320) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1958065) (lf 91268592222216) (lf 1958065) (lf 1958065)) (node (lf 1053936880133685292) (lf 111063425695806) (lf 1053936880133685292) (lf 1053936880133685292))))) (node (node (node (node (lf 1138821) (lf 13690830859) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 94566053642284) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55531042086981) (lf 1053954470105088076) (lf 55531042086981) (lf 55531042086981)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 83570937004056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736874783114616842) (lf 1008905279020531764) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 121510062301387) (lf 1130488178260787212) (lf 121510062301387) (lf 121510062301387)) (node (lf 3260685) (lf 7674566191972782178324) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 1053925883742339096) (lf 12013723795) (lf 12013723795)) (node (lf 1369129474381430800) (lf 8265105215404137693238) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647124) (lf 1130512368859136032) (lf 186922681647124) (lf 186922681647124)) (node (lf 3408193) (lf 7305658335394219212826) (lf 3408193) (lf 3408193))) (node (node (lf 828750302635278484) (lf 116555078336540) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526453) (lf 128657491050586) (lf 12953526453) (lf 12953526453)) (node (lf 15772442819) (lf 1130514570432561222) (lf 15772442819) (lf 15772442819)) (node (lf 83571943604235) (lf 12349390886) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1409359877) (lf 15704580202) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 8634040091381441675308) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 1053958868151599188) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523800663) (lf 828750301761896460) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187975) (lf 810731503863889944) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 954862085102796852) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1130488178797658132) (lf 5436465223) (lf 5436465223)) (node (lf 3408153) (lf 93468420816916) (lf 3408153) (lf 3408153))) (node (node (lf 117108257235077) (lf 98960878764060) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 1053942376819408950) (lf 3691421747) (lf 3691421747)) (node (lf 16577650887) (lf 1130534359360454692) (lf 16577650887) (lf 16577650887)) (node (lf 3178833) (lf 111061009776666) (lf 3178833) (lf 3178833))) (node (node (lf 18143888236565) (lf 123153758814236) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719620923834398) (lf 1032312) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181262891) (lf 5903588682303826657288) (lf 7181262891) (lf 7181262891)) (node (lf 981868290710913048) (lf 936849889374634032) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 11074183301) (lf 9060515912) (lf 11074183301) (lf 11074183301)) (node (lf 30239724199971) (lf 94566456541228) (lf 30239724199971) (lf 30239724199971)) (node (lf 50032947060803) (lf 119855223980122) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105533) (lf 882806691430170636) (lf 2105533) (lf 2105533))) (node (node (lf 2214731789) (lf 864774696171208728) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123788) (lf 98964503052340) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535523156041) (lf 1130494776001740822) (lf 44535523156041) (lf 44535523156041)) (node (lf 3244321) (lf 8781559987581718446100) (lf 3244321) (lf 3244321))) (node (node (lf 84023517546408279781031942) (lf 12885426204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 14630469704) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305045) (lf 1130512369530224682) (lf 15101305045) (lf 15101305045)) (node (lf 3490145) (lf 12349341728) (lf 3490145) (lf 3490145))) (node (node (lf 10805829783) (lf 810742498980167724) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 105559962189888) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826438324327) (lf 5903651732698609958920) (lf 69826438324327) (lf 69826438324327)) (node (lf 9060515868) (lf 936857586492899398) (lf 9060515868) (lf 9060515868)))) (node (node (node (lf 79791760533807327459983364) (lf 9060679780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1515687) (lf 116560312827956) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 1130491476527284232) (lf 129207314800843) (lf 129207314800843)) (node (lf 3260675) (lf 7453160227091591118868) (lf 3260675) (lf 3260675))) (node (node (lf 11879587985) (lf 954846690597830680) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 7822284278442500816950) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1130496975293464602) (lf 1728595) (lf 1728595)) (node (lf 3178801) (lf 7305793441184017317910) (lf 3178801) (lf 3178801))) (node (node (lf 18143619751945) (lf 105559961894940) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 138002669437008) (lf 1843297) (lf 1843297)) (node (lf 3375481) (lf 828759099465662500) (lf 3375481) (lf 3375481))) (node (node (lf 35736342732817) (lf 11543543852) (lf 35736342732817) (lf 35736342732817)) (node (lf 5033746499) (lf 128649974808648) (lf 5033746499) (lf 5033746499)) (node (lf 2105521) (lf 891813890416492552) (lf 2105521) (lf 2105521)) (node (lf 819754097288069172) (lf 130855037943876) (lf 819754097288069172) (lf 819754097288069172))))) (node (node (node (node (lf 1204359) (lf 14630838362) (lf 1204359) (lf 1204359)) (node (lf 1008911880453030032) (lf 8265060173910305767468) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 954875284410613892) (lf 1053954471044661324) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 112711552835717) (lf 7527046284777389129752) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 7822338320538517733428) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849485) (lf 1130496974353940492) (lf 121509793849485) (lf 121509793849485)) (node (lf 3244303) (lf 6493992585651732906004) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 11543085084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 981884781036519478) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 16845635616) (lf 121510330671253) (lf 121510330671253)) (node (lf 3547567) (lf 7305703371390492999706) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1008923970718318620) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 15033221216) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6778560549) (lf 1130534361642156102) (lf 6778560549) (lf 6778560549)) (node (lf 9060679691) (lf 108862791794726) (lf 9060679691) (lf 9060679691)))) (node (node (node (lf 2483134469) (lf 1106040) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 981879283478380588) (lf 1351717) (lf 1351717)) (node (lf 117661100425350) (lf 116556689096788) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577650871) (lf 7674566187574735667212) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302667) (lf 819738701776470040) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 8265123228703135580212) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 134702523645972) (lf 7449731143) (lf 7449731143)) (node (lf 3162395) (lf 8781442893991406600212) (lf 3162395) (lf 3162395))) (node (node (lf 954846693886673028) (lf 98962757812252) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170915) (lf 116561118134336) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 1130507971215212582) (lf 1794139) (lf 1794139)) (node (lf 3424597) (lf 7305649331493499338784) (lf 3424597) (lf 3424597))) (node (node (lf 1279039888305635348) (lf 8456536092) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105565935550638) (lf 1053947873035092032) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407411765419) (lf 5682263782215928414216) (lf 131407411765419) (lf 131407411765419)) (node (lf 83571944390680) (lf 107763951239216) (lf 83571944390680) (lf 83571944390680)))) (node (node (node (lf 1105927) (lf 112159514984524) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 100067638165556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 123153758847072) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153058959936684220) (lf 12349177868) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 3288473609) (lf 864774699392434200) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 105565330604086) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1130507970141470742) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3309861) (lf 84672461881366) (lf 3309861) (lf 3309861))) (node (node (lf 118209782161559) (lf 14630469660) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 15704342600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101288663) (lf 1130534359763107882) (lf 15101288663) (lf 15101288663)) (node (lf 3359079) (lf 7674728328156437577760) (lf 3359079) (lf 3359079))) (node (node (lf 12819095707) (lf 7822239236948668891180) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 1008918473160097864) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826438291503) (lf 828750301493461000) (lf 69826438291503) (lf 69826438291503)) (node (lf 11543085067) (lf 13557497930) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 10268844169) (lf 9329164388) (lf 10268844169) (lf 10268844169)) (node (lf 1450149) (lf 12080414772) (lf 1450149) (lf 1450149)) (node (lf 8634004080183119200394) (lf 1130500272620437512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3350935) (lf 828747003763834900) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 954846692342661144) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 8633941017687197483062) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1130511268944838682) (lf 14430150867) (lf 14430150867)) (node (lf 3309873) (lf 108861718052886) (lf 3309873) (lf 3309873))) (node (node (lf 88520954929301) (lf 116553870278684) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 14227914836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556703776) (lf 1130511271360757822) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473785) (lf 936849888569327652) (lf 3473785) (lf 3473785))) (node (node (lf 87045020344130017658339344) (lf 11543756844) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 128650914381896) (lf 15235326147) (lf 15235326147)) (node (lf 974899) (lf 7231979435594699227144) (lf 974899) (lf 974899)) (lf 954862086377865268))))))
set_option maxRecDepth 524288 in
private def p32265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79c85750c7a1920f241b183bea15f440c13d82cd1ade0b1c6af82df010e0ab4328864d219e341c8578301078e0f0c1b7837707920fbc6778063039e436a857d0cf1a0e440c13d82c71abe192c6be90c71a4243a41ec90d3019e33bc0e790af221714ac2ba50c7a20609ec1668d6f2216324406f82c71abe353411382df010e0ab486383bf07920c3c37b866f0dda0a4a870d0e10dc1436e32590daa1d70c041c250c7a20609ec1668d6f058e357c11382df06c643ac863510b850235f2827c30f209e0962884c7850dc1441e3c386c0a20709ec88082f7220644160f383c2a20709ec86a91018ca2192487dc2d705b6023c17e90fc864f09ec3288649016a02e405d83c3064e43ec16b90ff85b643f611682aaa1f709ec05c80bb07860c9c6b783c9216a02f405a82ad0ca219343258649013a03bc07580e9090236b469083ef1922369c865836f00c202246a682e1217943e63c28720a1ef1b0487ac7870d3943c60ec82f707b60f0a13dc27b1af942ce328864d216542de05990bf0da50f0630e861100d601b41c290b684f71f0c6af90f121d234841e08d6f07ae0efc1b1837106de33bc6a68063044e0b9c13d828704b234dc64886e1007203740ba866f0d0e01d2874c1d907b20f0a1e0c7c31abe0f041578d37056232d4029808b05be192c69090cb0502324405080b9216a06c41b1837106de341c6778d4d020a089c87450f383be42b2878c3c10f86357c05d80c105ee35bc15782b11a6e32d4877c053014143b60868164a1d7019412c86e10cde1a1c06f90cb21d205d40018074a1d301940ba815121cf096435887690dcd43960a8807521c71aac870c7850d0d1a9e3c386a6a1bf0cbc1f750dba17a437a1e0c7c30782357a86ac3d71af94346328864d0c960f1c1c8901d07dd1f0e3248679811e43521e0c3c10792436c0f390d10c96021c3e180bb0182033c16e830105ee35346b780650cf11f0e04383c900d60f1c1b1837106ee3534032822705ce096437086e50cde19d437b869f0f8635bc870830e8f87434419683db1a421f0c06884b3098a02cc0728dac8f873484045808d196a341c0dc87c2a1c3034c03586510c9a35bc1f780d901be32d46488049030a020286ec49909010f061e090db83ce43443258cef21ba0f0c06782fd0aea357c29590afa1b603fc08290aea1bb33bc03181e721a2192c1e490dd0176030406782dd05ee0bf46b78d5f010e19e633c90bd1a42437e80e8daca1bb079c1e383911af9436e03183bf07860d8c16e830102ae3534359822704b2436633e86e8a1af1ba4059867d0d450f061e083bea187192c86150d585fa0a9a868d0cb1a42434468381cf19de35f4869c37107b20efa868c1c7219f192c866c08d0361432e0e3864b0392072c6838cef011a430a864c22704b1431e1e08ceea18b192c0d850c3822a06d2860c30f01661bdc85fc7850d3542f6325864901ce0c3c37b866f0d3602cc25a84b7217119e632580e3061e1bf433c86d90ae215dc10190bd0362341a85ec1b70372333c65a90bb80a2028285ccd9f0992369a85bc0c5018e0f1a85ac0b901760f1a859c0bb01e642c61f783c2a15f341c856c64b215702340da500d8c5a4032854c4cf08790f061b88d7c877f0f0406583be846f192418285e9019a0f0a11ac235046e1892853c517214b1d0432286838d061e02342c6850f15428e0fa857aa143057c1c2509f8c5e190284ec62d0cc9426e1a690998ef21c0e3c48702a11b18a484646858d0a1ddc32250978cde1cdc270509581f2086a849c4f90a2d424631d84310a59423e26a85faa11b0cf41ad508b83ce0f0c0678572a11304841a650878d061d5c2bd50858c0a0d32841c62d0c8942061178030a0ff15ec27c87550e7f1cfc28b507d89f6150a83dc6390cc941e60fe83ce8e171e3438550778e7a1e243a9507583f20f3a382c4fd0a851a0638283cf0d021c62839c337069941c62aa865ea0df13c42fd473f8efa1cfa35dc6830d751d263c68748a0db13cc2c747458f1a1d12835c77d0e090c7e199831f01a141a6015802d0b35419e17e82a2a0cb155423884a8a0c71904830c57920bf1dec3be875486cf18e41d78366a0bb13e428a505b803200b420f50578caa19742ab9056a0b3195432e855920af086410b81d907d10d4e1a98111027940962009024899302442648401090541560bf9053821a04f2828c313209f1b84826c7850ded412e05c80bd0ae141261d1865ea08f02f40668216a08b01bc21e504380d203c40c58080a0831da4358503f83b615c2118c0c3019200c2117c22f0462189281ec06f099210f221dc06f099210ea81dc4cb090540e607881d7030a085281bc4d301a114460898510a06b15642565033896a138a818c17f205f043409f502d8ab212c210fc0b7018a086a10cc21f01720862815c0cb043540a63248bb4a04f1e1439b50258122132423e50238c9a193c2c7458d8b1a162c32f50218b0a160432f501781220fec80b501f898615be03783f9087915ae2b780cd0ad540760ed8587203713142b8501980d203d40405017892a130423e5015898610ea809c23305451d763c4875ca023186c306900f8ab2197a806c6430cc6402e3bb90098f1a1e2a0d7c6310c89047608e81aea00f18cc32250058a061414018500384660bec132500189fa15027ffc4310899) (ReplayFast.packedGroup 6 0xb942dc8227051a0a0c6398cd501be0abc14a86ef233744a4189519984620c448cbd133228146561578c9aa087012c821517b846245ec69e5193806e01d28c8c1cf219e33d28bdc27b046235b4188917b1a7216e4328864905060b4c69182af13f5426e84d8642a31f0b948c6c1cb051a0a0c63d91111a4545ee66b8063097a02241728649011e0bf415382ab055a00ac8798cf5039e42c468580e3226d42c630e861103b243a41c283c6862308c48588310a2b735142d38d968623078c861827b1ada0b94118864d0c961924694915b22f60c446a2809122ea17ec86e84c1202e32742408d41056201042428313231744ac04c51818f0e1a4a4fcc2311ada27e48bac0e701b2351c86e8c9c93f309ec1188d6d05ca46041578d23050634f2188c1e3218627e48bd915b1a5245d41885187855e34c41418d74862309ec2d3822700ca35b41728d97230e0c448c4c27b0bae1fd486e910113fd461e13d85a71ada1934158916f195546161b190c8a307192c3248cf51a06169c2648d00a2f709ec8ad85b903c6430c6948d6d05ca08c48bd82b32306460618986f70cde46028c1c64b01c6039c685901d1a8d46063768296a2f709ec8ad81e3218634a46b682b322f545fe89e8d98a2fb44f4655517b844e01942dc82e506230a5437686ef0cde19cc37b86e321920d8c1df83c90621456e0f189f904f608c469c85a7227a355a881c363220527e60f1913d13f142c6324808f05fa0a9c8ad910103c601ac328864d009203a4142828d01020b4c0c282fd216145e60438065044e452c8bbc2950dc61e1c377517583c644f28b9c065229544f6267913ca2e3022c8b4c0ef014127e66b69169056627e28b7d0dd0bf527e632685fb22d227e48b7823122a209ec6b690dd0ca20a4416982e50c920a148b885b9175d45c66a28c892296037c828516fa2d208c48a881e3218609ec6b682e5220244cc8b79171056227e28b8c087193a325c64c914b01c6072486b516f8c96192425984b9097e35f46cc8091090213b42b8516d839206e4059809722d71a6c3c28690a2d345a41188d5d22b7192404782fd054e456c880516983c601ac328864d0c9245a404782fd054e0aac1e183c72202006c1b880e9010206141f751698462454413d8d6d05ca194469c87f501ea0a141698d250446096c370866f0dee459464f916781b20adc1895165811601240505163806a19f403c825b0d0e004433787210869437626090dc9afb12f425f8d968cff1ca4059867f0d4919f637086e90cde19f434387271af9458626280d0a2bf19d48aec69f0165456e04581e30c920bf415383c7058e0dc41474d7d9afa01e28acc7750e49455e17e8d50a2ab1ba43a78726a2a71bfc189515180ca019c6a1514f899615d28a6c2210555452e113825aa293131489c80650c9643746b38575227a14ac8a3cd65228b169c1fb8438a287343c80e8d68a1bb022c325864921b94506328864d0c3a18441c283ef077d44fe01582aaa27b192c89dc5390ae944e63258649097a12fc89acd6709923592861c08d218508c61808231038e0f0c1e383910c9a19441f791338c9640743fac64d0bf508c613d9135046244043e1830100da44cc0ec90e907860f1c1bb8d6119460f2432582b1001212cc3fa80d1042615c23fac6490fea1fbc2eb87eaa2670c04328864d22660fbc882513781661a6c33786f7062544ce18091328013021c15880d9001144d611891010f860c046a8913386de44c60f383c6a25f01d40018150a237446c25c8c8aa25b0254187912b8d2644a63c386f8a24f024426080d0a24b4484059511fa23e02ca891c7750d5d448635787750d3d447e350911da0820542118c26d0461446e172861921811bfe33e86fea15f40742fd4d7d800e10d2004c2e50c96192418790c10dee002403180670cde336467286ed09920a542dc8ce69a5302140438cf68c33039c06f8c8a84630c04045832700da09ec328861d0c360b4c85781e707860f1c1e4836f06ee35f406890cf222e047c6948d5119ba358467d82eb039e0214259808b0c36186403190c101ce037c6bb8c810092130426180a50462128c2055115a22a44641578cf9039e336a88cccf7039e336288accd5039e33ca694cd61222a34a288bc08b217544561578d50a2271e143554cbb811606dc050805119754446031803901ba05d4887c075217f02cc85f8686a2070efc1e483168d8b1da436250af8ca20c043268261077e0f1c0ec827707dd35f6328864d017203ac8584d2d9a5a31e42238d2e864f1924887427b8ca2192413d9103011642bc19383011afa0b4c887c233055535f61938d7d21b70f5c865c36f077d0c9e8578d371a9a088c032827b055a194419380ab015e071c8658d2121e235bc16982fd078e0f0c86ac3630792413a193d0af1a6e353411180652206022c193827b21b635bc17b82c31abe021c17390d503ce0f1c1e1836307ae0964372877507821a7c06884b30165435613d90db1ade43c469080dd1922443c0f1911121aa0efa888c61d0c220a1c1c2510f85ee443619083c2a1b742bc69b8d4d0446440c045827b055a1944324830905a60bf4155802b21e6341c04290db21a6038c69090e91af9436e17e86492206022c1558021064e12cc0f380d0a1a70b8403280b321821a7c1e48675077e1b941b18258a15f)) (q (ReplayFast.packedGroup 6 0x9bc69582af1ac546d60f090cea363023432491b0a36708b415451b185520a9c01580cb2159010686480410dc146be1448cfaa35b0a0c67d41b187d607540d851ab865e0fa28ced19d07d5468613b8388a33f0a1c1408cf9055e33ca8cec1d5219d430e0ee90c28367023432581b2a32f02343258037198206ce08781b2a32b02340ef81b0a3270c1417b8008a13b03ac88b478b8f1a1e2c84e519199ee16e468150b3817203c4859518f8c9217a28c6c2df05c234e28c4c4d30ae145e6184800922eb0c148afc64909a617a285dc1e306e20f1a65cc0e922c932de05c80bf2175324e65c8cb7192606dc64b4cb7837a06e465b4cb9997233c40dd8c98a28303342f45131a33e33440e48cd2a23b071c68681c9039633dc8618cd8a233447403286a10dce02cc2ee825ea22b02cc87a86ee9a5b34b48ca8c9ea207192c3248d590992355a869c08f05fa192415382ab055a088486950f3844e169c12f50c78eea1b92858c17302a134b615b82b11a49338636b8ca38eea1a2a4fcc06523251d9e2dc8d448ceb192c32484bd097e35142648d428623018c059912102ad0026118827b0c9619246b682e5062244640048d4519ae45d404884c900c6350c25f89f90ece34e40438ca3077e0d8c6708d0b03b243a40678483005a43cc67a81cf020a02cc34f86750d5e442c0ab4ce1810e12fc8c74ca3801208c488c8d4504f635b418889f90ece34e404386490c9613246a184bf19ae0b941ec918d1a1527e6324864b0992350c25f8cd700c645d4172861d0c220e148a083bf03b242c41e482fd232234e4043866f81661a6c020c66f0dee0c5a004c31104f635b4118864b0c9218743088041070a45041df90b10182033c17e89f9090600b48798ced1a52192432584c9079201941728d511ae633ec11384bf0b4e073c12d80090dca328c33a90dd0d3e35dc653c0e7016527e602091191ae9010614180408ecf0244325864905fa0aac0178483019a19ce1e1861987220f1a020d119062209ec6b682e50c96192414680410992339c6988c890446037c01c86190626019437b86fb0cde19d4370868b04b201d41b18175077e0f6468c4619855a0abc3e18d5880830a3488c827b1ada0b9432680411a6234bc30c84bf0b4e17ec63c8d2f00ca192c86e9017193634b48b14041a232369413d8d6d062244643b386730c9a01042d385fb09aa13048cc82b7231101066b686190446019413d82e504b601046ce461981be036430c90dd18dd010613d84bf0dc219bc34880911ada192c3248ca70fea4374260901718de12046428083056e01044fc4ca78dc219bc34886870122192c32480390cfa01d4224844702ea329c68d8d8f21d20fec0678482994f0244325864921ba130480b8ca70902020c15b89f9890a02623b3c06505ca192c6738cd518e6339411180df097e169c12d867d0892111c674901719c119ce88c831104f635b417282310c96192430e861122620efc1c287670ce6335c67384c90506339466a85a7055e45e2339c2311ada0c4488c91310ece021c308861d077e0e141b1827b00c6457c4fc82310c221924325827b1ada446489883bf06c6187418883850ece018c8af84c90522021c172822721921b8c33986ef052a0abc863828d050607646978c79219e12fc06f91152205457e04382e51a8a089c86486e30ce61bbc14a82af050634c23b3d15f0ece356417e91048ecf018c1df836304f60b9432586490992441417e8d391aae12fc2d3825d0dca19d43b385e0a2bf192c3248ce719b2024417e82ab078600bc0668482a263446418882310c9619248cb913119ce3364048915ea263465c88c83111ada08c413d864b0c92467404891311a72457e17e82ab216200bc8a084830722455e06683c6a2631874308915f070a455c898515f8c92192c264809100c60b948d4839107b244c406782fd0906355c686802d07e212fc2d380e3039643cc5998915029a10e43928d2922bd46766ac82fd216245041c89130a32f08c4188919707b2431a8ccc64b0c9202442648481195612646cc50c7810e4464188827b1ada0b94118864b0c92431c6a28cd71a1613248c684bf1a85431e6b6828d22f60a0c0439119062209ec172864b0c92431c1578cd51a6246ac26481cb1a5e12fc881517b81c6037c63b51199ada46648ce80e301be44641ec91a0a23345ec88c822704f616e403280891ada0b941df836321921b8c33986ef05660a528cec27b223216e48ce919922f612f40448d6d05ca440c0e381cf218e0abc14190cf19e546ae1418d08a18f089c03282950dda1bbc33786730dee1b8c863830ea3530e748d3c395077d440e03282e501661a6c34f866f0cea1bdc3729103219146961a591a3a132190a88cd19d233209ec25e80891ada0b9488c87c3234634348d2828d18f946960e59111050634928d1d19903b243a41ec80bb077e0e5410a519b83be433a349d19b0d2544668cc917b00ca09ec25e8089062235b41728651055a468c169828118fa037c89b81c7219e44628d1d10101160ab48ce919922f609ec25e8089062235b4118864905fa0aac858802b044243cc8cf90d301c6037c8d0c28d18ed467e0e581cf19e146768cc917b04f612f404483111ada08c4324919d19b2023c17e82a7055642c4156802b0442334c87980e319a20724869519d8112) (ReplayFast.packedGroup 6 0x1b943ba87110de21a6406680cb0c92475466c8227076e0a642ed85e919dd47560f081e519a202140ed8cd301ba032c05f8649054e0b0c15691e51929453617681c7229a1b943ba8711076943be3258649097a12fc8ea466f85de018406f866e9a570abc65290ef1a5544be2ea8008859b0b3489781db03ce344a8ebc7890ee71dcc303519b864a0a9a897d19b059a078489791d6a2ef45dc374512f86ca0bb40a481c700c201c40ed8ced225e46fa8f0c227055a0a4a897c6b10ed21b9c89751d783b633c28cdc2cd03b6342a8c6c64b23ae0ebc5cd4d238c962d0a166c1e7059932de030918c859b361c0e391e1059a05d406e82ed21c90b368f081e1059a05d406e81c70196018467a8d3f020a46fc8f4919b0d5e32740db8775197a1c4465b8d231a720ba41da4d23855a018416182c71a76348c1718039061e01d48f5cca30df547a60f08cf502ea03740e3806123cf06e4361c105010a1b0c0d242cd87920b341b183bf23c3352c1b28d868d87192c36186c10eea1e1c35786d502a6080487ec52b0aee15aa166c17501ba07840e3806121fa33d404291bf0d561ac43c287690d0e1a848f080b3059a348c8c6c03900e90b3606e80b9017e018403a8033006a327416680a11a760b1c8c651e5806a47928f0c0cd0196192433a85e91a9943f687e817501ba07840e380cd0196192487282ef0bd2341a87ec1c723c643f40ba80dd00c246fc35587850d0e4784650803500e9478e0ba80dd05c243928f0c06102ea071c8df86ab0f0a1a1c06e80cd019619248f090e500ea0bbc01c85e923c547960dc8094a3c7357c15f8d36a3c305d40e380dd05ce439287ec06102ea071c8f191bf0d561e14343817501ba071c06680cb00c21924872807505c20b9c177803921fa0b0c8f051e382ea03740f081c70196439417082e719f20b0c67b51e18bd2357a8efc2e905be358a8eec2f11abd476e1e58316a3b30334065918ea29b032c05f8649219209648a68cd8a25f032c05f8649219209648a68d0ca1cb0184897874f0dd20964006800521c944be030868f0d6644ba8ebc64b15d1475668c84c91a2d474e6b1836519b5474608281cf010e0d940d291bf239f448c36151cd86162d2a87ac013016643d433851cb8e9e1bd28e4c1e3070143f63248d271a9e023c87e42bf845a0afa394c7150e510b0e045864905860a9a8b5d16b0165471e34e80b2a1ef02cc87b81a4a38b023c55a42bf8c92023c15f82a8a38733840ff51c199461a528dfc10502a146de17b83c2a363021c1494d1f9a3e02ca8d4c2f305552ad63248ab4a337018406e81cb03fe054489186d6a2ef1d3c34c42cd811603b416690eea18b43c467c50bb8ef61c6255ac23305f60aaa4ccc999116a2ad40938942933342ec0928129133142ee47d812b112942de37a80130cf71d3c33d504da16e080a68fc7690d4133b66768d1f02ea323a41bc4fb214d1a0e34187408fdf417c2bd474b8f121d2a3bdc77d0ef51cf635180b28ce7430c67d43278f121cf20d8c1b121760c9c0f087ef21890c2e324830a864f19cc3248cfd106e0c9c185c30b20510c9e0d8867319fa46a485d8cf905c61944326884f07d20c9c67b8d2923620b4c67a8281044e31d414a80df0dda413418743278c9a194485d8673109e0fac19382ff2265213e3248b4a906f0c9c06590bb19f219cc67e82e303621874308864906c6098c67a8381071201941c8883705fe341c8998cf1039a0f2c071884f218212fc89e8d00906f019467b8d29044e45dc86443278ce642ec0d886510c9a0c9c67a919b106e076c1f543278fde0c9c8d8c65123520b4c1348cfaa35319244fd4837836242ec3f786730ca2193412a919b07d20e441ce88368fdf1944324808f01160b5c3f74837a17619cc67e81b10ca219244fd883715e20d94668816500560aac14182d2a33733d485d8cf90ce633f417181b10ca219248d4919b19e240a44fd883b10722d2c1d78af1236233ec37283950eea1bc414b8cf7055608b416d91b381d608528d8c0650c92432412c914d19ed46a633991a92336075c67851a999ea33f430e86110c9233448cec38906ca2bc28cdd0bb19f219cc67e8649232f0f2c5a54673a17619cc8bc8cf88ce7464c0ef867322f23582874c3d719f542ee0d88649064a27ea0d8c1b1236a46ba185c3af15e106ce1338380836340a430e86110c9242ec87490c3233606c46b181b306162d2a0d9c6510c9a46720d8c64910761944325864d036606c45a54cc1a1320d2a0d9d19b218640a430e86110c9206cc185c3af23422bc20d9c30d06160ab48d890c30c9220e441a8cdf1aa646dc1578d3f1a56089c14081b30532320c66086f1232e05cc3ba868b00e9466e86190290ca21874308864d0c920fa41c18b4b15e20ebc6b850e999f633e485d8cfd0c9220ec156864b233602ec06580cf21d233cc15782b719ee325c15482ff003602942b8864d233f13b42fd50e9a17633e4324883b055a09a41408c7501be46cc67a8cfd19f20b8c3248839106a40a48748cf6a3370b8c3248839107620d481482ad054e33dc157919f19e631d413480df19ea43a611382990de21bbc3ba87870dca1be486483af062d42ee15686490f86464c8cd8cf719f646a487490bb233e23446788cd102ea31d28dec1e3070946ee19783c2a37318dc33251b784d2))) (q (q (ReplayFast.packedGroup 6 0x42a6324864b099212fc25b8d95059a475401d91c101313506048864b0c92132c24183fb015a114c1d486510c9a440c6aa84bf096e111c6af8d5b21ba42dc80e8c9f05f234341f581b91a9e0f2c4b64d158c9602b426585750a560244324848307f60fc4011802f09920ea40308d5d156a3424155866f05e602cc34d869f0f0a1dd4343872523aa34546978d429a2b01842198439088e169c6a0445783a202b4325922d2472115c25f8cbb097212f48fb806f227a36840478ab523f2407433a83651a32478c6b382f31935115e22b85d9a38a357222bd23905e2074491b81a308ae07440428d4b011e0bc403080b30d361e1437b86491a2a031c6978d6d2152176415450a9805e42a2697c08f0d3e1dd4372869b0f0a1bdc34382f1015a01843248d651a620ab4154802b044208b412c8d2f06c60d9465b8ce502de0592698c2f10625345604780ad0ca2193c325864d0c920a9c15582ad004208b416d8d31099e15c40688d1501d6163a698c69b0f0a1bdc17883131ac9115e04782f1010a074403080b30d3e1dd437287250d361e1434380ad0c9210a422b8d4522b6096c12e8221002200141b18365055610e403a8ce7018e14ac9104457810a352c1fb808f00c202cc34f87750e4a02b432586490b4e10e42958575019e0aac11083b68347023c0428061016602b432482f3057e0b0c15382ab055a008411081a31936115c6cb4c9b8c9e192c32684cf0ae2034407d80f70b1d115e34e87870ce21a6c3c28691010a01846978cab0072115a0d1c08500c202cc34e87870ce21a6c3c28691193600e46988d45193a0fdc0d14d3180c2488a64dc69d0f0e19c434d87850d2202140308d3119360fdc01a81a38346025291bc2f1010a074403080b30d3e1dd439280ad0c96356469c923d1aae44f4267923719b148f605680610c960fdc2d38439241614ac6ad923b898a15d291cd22d1b6148de2ba810506ca48d62958310a4670c0c2f4523186ca4392917c2e305da34ea916c4d30c9217a417f8d5ca457134c914c649244f0be42f45225820a0d9418852238b4e0eda910c16f02d5487e2d38bae85870bcc1614457a422025422b81a38346004a847c64d211d48768f990f11a35486e6c083c307ae35ca90bcd3f242e0f0a8f9c0910c9619248f9521987f603b425851f3898203ec8f98482a42f0f5c69e4d8984f636228eac0611b3e47546ca52158c9a484e13985faa42300d404c5209a4120a4a907cca30de142de04884cd0c96192485b520b896a01841fb920aa41b0184905c44908690ace1598292a413173414c5207898e17a285bc483004642da68ac649011e0aac0108d14a40b32b416b92038562453285bc64b0c92024485b84809a2b1944324808f054e0aac068822d1a294806295816f02cd47ce01180d0a3db131c8c750b789e2034268ac0ef05b53426047864905fe0aac017864b099a120a0e3c0610c9235646d0808f156a0bfc07081c68e23192417f85e8838f0aac2248d45045a0bb469880b3007247ca056c1e1038e037c06a80e1015a33e464b8d0521ba17cc8f640ad83b602b2166ccb521ba36b2056c1c701ba035464c80e11a36437468c82cd238a34343888d210b72192c32480ad07ea2e5c68a845709462dc2056c1c701ba035464c80e11a36437468c82cd238a34343888d210b72037c68780ad03c234a40f28cd3020a42dc1338d08a16f018401c8225216e0a62388c1c701ba1c428ffccef020a06a28feccdf19ce117c8f351fba1b63542352c6a501651b0e2dc845f0d8547e667784bd19cd47de88184bd1abd47d68ee91f4a173192c32490b8a3eb354c1758d88a3e71a6c3c2868700f147c6030817502a5071e1668273038d47be030803300f147b616691c503c247a60d891911a0d479e2dc8466a3bb0ba48ee51d58076111c03c4d7d8bd208c266ac1b912b11b0e14b85d308c5117e174800f002206a422f8298838f071c16682771ac1071e06680cb0c9217a436181c703b634820e3c06103c20b343618231238a435c0e385b519a9071e69481c719ab076c68641c7838e335437787870d3a02cc0ed90ee99ab0acc14b46c383d20b348e286510c9a476411883eb21ae1b0c13682d2997735f46cf84bb1b4d1b0e16691c50d8605d465d8d5d229a0abc8ea4cbb83ca337a361c2cd238a32ec3618cd5056245346c34cd583c2079416691c5038e018467b91e719b132ee030803900ea1a2c3ba86fb0626476c1578d528d8707840e380b900c207948f48cd519e6326c65d86c2a3d309b416651e58d3602ca8eac2cd03ca05d466a826919b945361e589eca1af477c1718d528e23037c0708d0f0be6346a34cc44909c919be33782ef05e234fa337cd4d05da36222ecc2ad06250ede86b825a859b0b340f281e719be076c66983b719ba0f2c1448cda876f0b340f28cd70d320784668808503ce337c17681db19a603740e380cd019601843258649076e096c2ec85e919b633bc2d38ce50992339c25e80b30d361a743c287870d221bbc8ea8cd90b720a622ecc1e119a202140e386510c9a0c241f5884f23b233bc2ec866e8d33032c05f86490442089c1558cd8876f018416681e503ce337c66b81db19a603748a682ed0dc21e1437b83b7062e474a1dbc1e5059a076c66980dd03c233440428cd703ce337c17681c700c21ba43a786a30166) (ReplayFast.packedGroup 6 0x3612376c291034648a46c484bf010a02b423d8b5d00c2137c39287750d3e02cc0d081c90e421e14348864908a6364c3768035012e11644b344df89be0fc41fb8da5221b192c3248b6f8122120a5aec2dd05d60bbc33783c31a72351c1eb808f01f60f061e080d089bf12fc32580ad0aea14ac03084390b4e352a23dc291034648a46c484bf0c9602b42b885770aea14ac042806108922d7423d84df0b4e2dbc69f82eb21e202cc0e48d0a89bf01840d1864b015a15d429585710aee0a449148d890892137a5b7c4290c9619248ad85a70122120c69c802f2351137e25f84e5086d11ee25f84290c96192434d869f0f0a1dd439b872509be10cc21b848507e211ec8ad4b5d88920a440d192291b1212fc32580ad0ae215dc2ba852b00c20fdc21984e58e421e1439b84e483470a4426784d30346360400480ad019e0a44267921b03470a4426984c50346361400480ad019e0a4426281a31b0a0f0c1eb8d768347134c262864d0bf609cc14881a30996033c0568b5d1b060f0c1eb8d7496bb134c1488d89019e02b432485b9175e169c90b41a389a6131432681a30bf50b3617282ef1a75068e14881a3238a47ec6a941a38522134c6c484cb098a12cc06780c3010a02b40308b5d059a068c1618d531a7243c4177923d223a19fa0d1c291194a068c87881c919310b363278093091212b41664b5d8c9235646c1910d054d0b363248b7116ea175c5b741a38522134c6c484cb0966327c64e82ef03450a46056864b0c3a184432483a90522034c06e80df01aa038466a86ed2066022c166845f228646645ae901d1a32345c685913d24520e248c5ccd31a42461e1b285b915e12d7622f83a90c3a18443248da122fe43f46a3838906ca48a457885b91b59117e26284cf1b310b3614880dd01aa0384819808b01be335437680d3015a192c324845f228648a46c982cd21ba12046a3849d0b4e11545ae514380da0bd4068445f8996117a819c64b195e407464c4d938c9619249148297203a34646908d0b0b72487a14bcda11b5a16e414b4cd58c96450a376c64b0dda407468682c319311bb665782c31ab5117e14880e101aa037c2628d311b4235a465782c31ab616e4139829688af1b04377873308bd0a5e324921f1a8d0a4605686510c96192422b829105d20a5c22984c9099615c46c98cd50dda36ac6b28d8f233242a48198093056242e42ed82d713fd363e32484b9246642e2376c0910c961924265848307f613246c680ad0ae20a4404286511a86363c9148d650dda46646cc80930562407416b8d170372247a376c2270076018422580790d0e1e1437692089b2b17341494d8f8c92024432584cb0902132422990b9097213b46cc4cd59b260a5c26584570c9212fc25b8cd524661b86048864b0c92132c24183fb07e200b401180ad0ae2120427682e9010a02b40308d471b1e089c01d844700f21a1c3c2866d0dc2004c8648103020a0d8c6648ce902ca060c6bb4cd58122192c32484cb09060fec6ca82cd1b5a111c80e8cd51a4136ae048864b0c92120c1fd802309020bd48f980d101da40b26c9c2970122192c32484cb09060fec26480ad07e215d4295845705d202140e8806101661a7c3ba87251b3a01842198455888e364a14bcda5052e1b0c32580ad096615c432484bd096a115422e8b711b5642a42768dac9b57192405684b3075218743088dab245232ec6cf8d4d227a46726d5c3a9015a1944325861d0c2219343249033227a0e241858b4b07d640746d5503387521944325864d0c9236646b2901d1a2e0fac8cb46c38976369214bc45705d20744042806101661a743c386c10dde1ccc361829708ae0ba4056864b107615d42958db12152352c81990b71b2e44f467350a98c9248ca819c64b015a20ec2b885770aea14ac22b82e9010a074403080b30d3e1dd4372869d0f0e1bbc34d87850e6e0ea4328864d1a96089c14c8459216e367c854903321fa407427683eb16ea2cf41d790c8a1fb45fc67450a985f242a26cfcd9f227a33ba85bc1d1010a4892854c83b075202b430e8611231e367c037913d19360e246778365100d20ee26784d31b3d0a5e22b82e9010a074403080b30d3a1e1c39986ef0d820a5c361c45f1b491a66030800700f1117e17481d1010a1b0a14bc64908be0a5c6d384d324650a5e14b83031b61117e34c845705d202140e8806101661a743c386ef08be35146b38227230e0a4a22fc45705d202140e8806101661a7c3ba87250d3a1e1c37786c10d361e1439b82910752117c8548d41060e17b46d5469988ae0ba404281d100c202cc34d87850e6e02b432590b705ea0a5c6d384d323da15c46d085770d310a5e22b82e9010a074403080b30d3e1dd4392869d0f0e1bbc360869b0f0a1cdc34380ad0c96192422f8d4108923454219848508b2122429591ef10760a5c2ba82ad017a134c0528cb4a16f192485b8da709a6489a85bc45705d202140e8806101661a7c3ba87250d3a1e1c37786c10d361e1439b845f2152350417c8db0a15302b4030864b0892345421984590a560a642ba822709a635326a0c6491a6217a46d84d31898a134c6d64d1580c2192c224843321fa137a22bc1d1010a192c324845708a6024426484cb0902120c242802f07f634546a08d0905560aa417982ad215242e46b28d8d097200ec8cc918b1a61)) (q (ReplayFast.packedGroup 6 0x17ea085c08500c202cc34f87750dca068c860825906c64632084d175038e068c32586490212471485484cd09a210da084c1c7015a192c269810903a2073c6c0913b19bd04260e3810909a602140308649021634fc38882e11aa617a406080bb226e0ab41588d2a8217071c08481a3010a018417180b30d3a1e1c36086ef021606a400682b28217071c08482e309a61c446ab869900de112c21e83f91aa904262ea800703460214030864b0c92358c6b281d1099213443888d672152353c9178b97173602cc2dd8b950d3a18d43c385ab0d821d840d48789021604243b941c789aa001c32685fb08ce19248ce8467215202b432581c703a215d42b8852b0aee13920e3c449000e021403081c723be17620e3c007038e1bb491782e11a7d1bb62248699810a01842ecc0b30d3a1e1c360869b0f0a1a1c0d18736838f001c6b18d4f1a12071a233c4d5000e1934175c4d30bf509ee06780c30c920aac1538221055a413a0e3c4d5000e068c0428061245e071c05983f70d3a1e1c39984670b961182003c0ad000e01b417a827b05d6068c056864b1b3a208c64d42eb85d612cc17a8429097617648f985f3197517663258da11b5615c2175c4b3096e12e425a90a9217109ee00382f5015a1c8c13d81d11b26447213dc27b0e46001c17a845f231e35f213dc723000e0bd404280ad0c9610a42ec83a9078e436c1b18b250d3209ec66e81050aea1bb429582eb06212c962ec80070e4647140d1808500c2134c13d84c50996356c6d082eb164933762ec8007015a0bd41e383770e4647140d1808500c233a466c91f305d6339c592c0b3164a0a4434e45d98e46001c17a91c50346021405680610c9633748c791f501661a743c387330ae236ac2ec8da5164a350266ec007238a021403084d323ea02cc34e87870e661c8c00381a3010a176426284cb1a622c946d04723800e0bd403681a3015a192c3918cdd03a2447407b882301a134562c7857099bb345400380ad05ea0f1c1bb836321b643c41d48723238a33748548d889a2b1c8c0038d15215235f617a91c500da068c056864b0c9215c46d88dab1aba2e5c41185b91936365a68ac723000e47140428061089217bc8fa80b30d3e1dd4392869d0f0e1b040d18085015a018432585750a5610cc00781a899bb02140308d5105d602cc34f87750d5e33748df81751a212c961fb91e696432e5c5cd85d717291cde0d4800300f11c8e26984d5242a001a21bcd57086e365a34cc5f31aed001e00382f7015a46ea26fc2e72191001e00384df0bf2361226fc007034602b4325861d0c22192426f84b324521a646ce84c9227a0e248fc8db10cea0d9459285db16411a6632581a3085212fc65d8dad202e11545ab44df9a96001c34c81d1010a018405681a3245219bc059869f0eea1c946d884df0d361e14369864b0ae215dc2ba852b00e2187430890b721fa40746ce913d0712334c676918d04091a660d1864b098a34c422f8d4708cb169c5ca44378b6e2e5a003c0071b0d0f0639182918f0e1cca003c007096612dc25c84b5245242e2003c1d109aa068c04280ad00c2193c325864d0c92001c2ba85710a5648a433780b30d3a1e1c36086ef0e660a446d88d4b00de132489e90b723fa163c91b80f7011e0bcc06842918c9602b42ba852b245202140e8806101661a7c3ba872505223672166c09109010a4603084490521001e0e881a3010a018426784d3099619bc059869b0d3a1a7c3c287870eea1cdc3998725000e350c6a28d4d07ee0b3468a4007810a074403080b30d3a1e1c39986ef0d361e1434884cb099e033c06181a30c921a64224883b1b2e0f0423284610b72001c21b4699810a074403080b30d3a1e1c39986ef0d361e1434384d3099e132c06481a31afa365c1e0869908c135f604281d100c202cc34f87750e4a1a743c386c10d361e1434381a3015a192c0d48b9501fe003c00181050b4e10cc03b920119dd346e03080b30d361e143438079000a0eda655c649011e11ee153832b01a110de6ab82c3054e32ac156809887830bb405e80c3010a121424384891b1a32ac16180551aae478405242cda3ce122469c82c319390a462148433086e0fc41fb910d22b6369a0d1c0ad0522068c06980dd01be03540708d1319aa40cc17b90f10786022c68d83d7098a0f020d1c64903460b34811847b060235f2811c2cd23ee192c05681a30ae20a4403882f51b2611ec86d83c706ee408c07d8ced03361eb48a142cda3de11ec897847b059a192c05681a30aea187430882f707860f1c1eb83850a7236728f7c1a3052247bc6c450d19b120c1405690d1078547de26a80ad034647dc23d80090c9615c4327864d21e2163a890c0b32242054a847c649233911ee1488d86859b068c148847b059a42a41188d86859b423c23d81a30522021403091f71b1212fc26f82cd0e4a1dd434f80b303920024689c64b1a2547de0d191ef852219246c3919d860a17a2689cd85203a344a847c47b0c9602b40d185710aee15d42958291211e139622484b700c2463c18284e508660fc41fb910d1b0511ee139847aa23b067c0e491311a262d761bb83c68ddb471432585750c22186c6a983c706ee14f223dc1a30522021405680612452362425f847b16ba137c39287750d3e02cc0e486ed1b26346468982f72439364e325901d21e2) (ReplayFast.packedGroup 6 0x3400380ad00c2192c32485750a5619fc2298091090600bc01683f1215a341c67a9183097e10e4393874f0dd246a40038061229633da33fc00d0c9602b42ba852b085217bc33786110c3619fc861853c8cff10a465d800700c2341c67a8d030b6a169c1fb82bf087233cc39382230e9e1ba412d45bb815a433a2dac00723d110f600381b1015a341468391f32321003600680cf0186001c0d880ad0c9619242628d31099634146d081b50b7200ac1558d5a801b003406780c90186001c0d880ad1076326c265843d0b72365a006c5ef0b6a430c00680c90c96030c05681b50056033c33f400d819e1924061864b015a06d401582ab021e03fc8618007036218743088389099600340e98cef19ce10de2dc8cd8801b477407084b3000e06c4030800d0d32021c059869f0eea1abc2dd80610b4e33bc66783652161003607084b3019e030c030800d1b4e351421b8ce7198e089c043836502e6446459a46999abe169c69c45b5800e06c46838699238a16d467b4699800e341c178844901c212cc0d88cf50b4e1a6426591908d33001c03082c322c6325a33fc61d0c22099413783828bb30bb469c44678866119687c86868567001c056864b0c9233f46a9808d056510f600380ad0c96192468082b31aad10de00380ad0c9619246818d59056744fc0da41a38166425c34d400d80c2022433f920a800f001c06f80e101ba003466a4109863a0342006c1a3000e038400685f90c9619245908dac801b001c06f800d0be635b2006c00701c2037c2f78d68800f001c084800902120034259908e8213003400381a30ca2192c326864905661194084830323d90426232800d016212cc08480ad00c201c43258437087a36042ba8d13203a14e42958cdf19da04148f886ab0f0a1a1c03a803b0bb110f621b8465087a001c0d180ad0ca2192c30e86110c9a40741f5845f16860e241e5913d1a2d10de2328437001a04240d1864b0976119c6c18d1321ba405c652845503722602233c00d02121b843614465886e00342598109034602b4325861d0c2236148548d4708ca43f48bf836507122ba2232c00d096642a408484bb0dc2368221ec00d096642a40038d63021235a421b81a3015a1944325861d0c22193421e8d65203a44f41f5838908bf4634691443d801a042400384bb0dc2359a21bc00d000e068c328864b0c9a192491682b384f60acc6d884bf097a40746ce83eb21de13246c183cb1a450ace00681090c9619246d684bf097a36742648da084f744e46b7400f89661c42006c007001a003c00441a980c209ea007c00d02121924182800f240e351c085c4d32151003e159800f05be02b40068041860a0f1c1b183c307920184020400f801a0c1415981090bda02b41e3836307860f2403086491ab6023c55a87c30556351c156822105c2413a006c2b30212001c0d18085015a0184233810b238a435c059869d0f0e1b043778733086e10f4007845f21ae119c042864b0c922e5c41181a90fea0034081810505260ab415882af233211948fe85b9227a365a007c43d086e0424233808500c20acc003810b238a435c059869f0eea1c9434e87870dde1b040d180ad0c9619245cb8b9b104606a4007800d02060a4c15682b1055e1fd426284650bae442c21c4465999e32d469b805722d110f608591c51aa210f408591c50212356c6a984670566001c86b81a3015a1944325864d08ca4634691901d07d511968e280850c960d8c1b98cd90aea041491a443d8216471408484c51ab510de0848467010a018415980070216471486b80b30d3a1e1c37786c1086e0c0c08481a3010a192c3248823035200340818293055a0ac41579207199232bc69990a900ae02f405044378606471432492071ab5042e084846705660214030810b0cde02cc34d869d0d3e1e143c387750d0e1b0437786e508ca10f421b45d9a03e35fa21ec1a30212117c3378467010a192c3248b970352003414982b1233210f42ddc7671a9910f60848467010a068c0d4800301fe192c40f8b9b015a0184864914b00ea0d8c2ec816f02ca47fa21bcd871a9611940848467010a0184085866f01660acc00386490b76023c21b80c7019e36c46979137055a10f401782a88bb3192c32485d7172d16ee232810b1abe440c2299236886f023c1598649086d11960848467010a0184085866f01661a743c386ef0d821a6c3c286870566001c21487f508ca068c042864b0c922e5c5cd882303522e5400681030bae0a4c66791d5055a0ac402c916919691196085866f0212119c159808500c219242328d3f1aa6362404785a7076e139611082a9055a44da232cd4b034604240858467010a018433780b30d3e1dd4372869b0f0a1bdc159864908ca023c89b8317055a4634154836304420962232c64b08ca357a21bc2ab086e0a9a233c1d10392344a085c4670bda001c8ef82b30212068c328864b0c3a18443268d471b0a089c0e8810b055e34cc141838107d246345a144678bda0acc08486491a8e356c6c282ed011e0bfc15582a703a210de11082ad02150ace0038d6c8213068c056864b0c3a18443248109096612dc25c84b52172363c8478437099244f46c182b31a8910de25b84b50966068c32586491b2e024424183fb1b1a112c5ab42b38712339c1b28ae8838f192c324913482131354003864d0212)))) (q (q (q (ReplayFast.packedGroup 6 0x340e3825f05a60a0469e41c79a7634e46a386510c9e0b5c2568c9d09120ac44f840fb801602b491781d1010a1944032800d01f63574113825f055a0b4c0e3829305021bd43a786a31aee12d4653425f81e245920e3c65105a606d61408d6081f7134c32585750a5648bc328864f0c920b5c2568d5d01f635a465782b113f627cc22c89f081f732cc25a80f100d2036c24490b713e20ac415a8cdb1a4e06140268080816302cc34e87870dde0a4c1569164815f12d405980e701ca343a056d22f03a202140038c7b191631f463f806501ce12d411380b30d3a1e1c3778293055a0ac41578c6f18f2022c029800d01d60282006c64f0c9619342698d148017192400680bf0196002c8ec919b23d1002e00580ad000e32241438d74815b17bc337800d0c3a1844057838903b602b415f82c305160214003864b0c9231ec6398c9118ee31e4637806506ca12f401f81b901ae254c8b68459129d02b630e8611015e0e242f780ac815f0794006400b800e002a056c28b000e02bc63e400da35e001c005808501620034324808f05e60aac01082a7055a0b0c15f81d1036a03ec1458007015a322207dc0fb09860342056c007192212f463d8065015906d60068649011e0bcc1558021057e0b0c15382ad016202140e8828b197645440038c89015a06c607d9160816300342698649011e0bcc1558021195502b60038c7b191631e463782ed007e122406d8041a2d60262006c649001a48ac8f481d1039e360c69f8d531b12337c89e85b9243e3602006c007008248ac8f480ad0362002c30e8611071200343258649016235146738da700ca089c082836515ea2bc42eb825f099e15d4374852b0e9e1acc0ab40b18c3a184405841b1800e002c308922b0c3a01041c481b11a8a339c6d3915b06ca2bba0d8c0ad24561874308804101630e2405841a992920ebc4ab40b1851602be003864918f631cc8c38c90815b48ac8f4861d0c2201041c4800d000e192c63e8d531ab234e466c8065020a0d9405684cf0aea14ac0ab86b10ed21b9c13e8d2504460962056cd5f0c92355c34c85b316650106020922b0516001c3248c7b191232442dc913d243e321a055c00718ee03946454041800e31f41438d50801b003417482e71a7d00362ec8d5280170a2c6414007815a002c058800706020f1c1bb800d21e216ec898400d801a001c0d8800a801b16ec00391c5021616d2003c5bb036a024400680b1015602bc0058007015a192c3248cf519f2010467b82fd07860f1c15583c906c600bc0d48482808300340038cf919ea002c00480b1015602bc00580ad008106d62dd800d016202ac057800b000e02b4030864919ea33e40da808f0f860bf415582ad07860f1c11090d4836b001c05880ab015e002c05685b5008233da0d8c1c7046102c605690cf015a002c0d885bb01620034005800719ea33e417084e5001102c605690cf001602c405681b186020f1c1b7800719f502c605885bb01be03740058007218a33c2058c0ad0162433c00580ad05ba0f0c0038cf505c243a467c40b18b76003400583a9000e33e46818cf5016212f425a90d11a0902c60038d030112002c05680610166434c34f85b519ee1dd418286e5230a0f1a006c00b000e02b430e861105ee0f0c1e383d70ce60e12005c007001616ec67e400b801a001c05680610c9619240d880910992002c8e282b3038e06d405580b1039a132c2ba8571221a120423d852b07e20fec24290c31a0233c422a858708663414390902709c106d6324864b0992024400380ad0c9a16dc68081b5005a119c24145b7815a433c2db44e1889213822dbc007015a01843258cf91a52341c06f84bf01661a7c3ba87250b6e44341f883fb19fe111c88584328b6f1934233c4c10bf5071e26690a88017192432581b10992001c0568061001602ac05884cb0aea443423d852b07e20fec8618cff1a02115401d846700f1002e006922f0c92192c0d884c90122114c00380ad0016071c6808d4301be430c0da810f0b6d002e00681b10c92192c04880ad001606d4016903a801748bc2728453000e01846838cf919ea460c25f80df099644341fd8cff088e346c33e800b04b51396324864b0992001c0568061099a3424886802d07f642b467f8cf91a0234a401d844701be01e434387850d3602cc25b85ed1a0906c60d886c3036219bc00686ab0b76001c0568d070b6a33e46818d0119ea022425e84e503a644f466844e581be023c00380610c9202cc34f87750dca1b84668836509ca0962370c0ad22791aae0d886ab0d8747142dd85b4886f10dc67746c19ace353c2dc8d6e8d5706c4006866f0b7610a465d80070c9619346838d0319ea1aac0e690af19e11aae2d38089000e33e406f8061076e088c8d68cf28363134c05690cf036119fe1b281568b6f339433f8cc48363001c68180070e2233dc2db81b08cff0d940b990e488f702b421ec64b0c22186c29e85748567477c86b8d4e801b001c0d880ad0c9619242f7800d19fa362404681b5005a0acc2dc903b1b050ace00682b305e6354a006c5ef015a193c3258649001a11ec8e282f5219e10f42da84d5012212042419219228511ee0068007015a192c324867f08f6024426484831a0200b40da447b8cfe17bc00680ad219e001c05686491a0216d4037808f05e611ea33fc5ef0cde) (ReplayFast.packedGroup 6 0x2b600580ab0c9a19441f58279238a001c63f810b036902ae0058007015e002c00380ad0162002c8e28d2904e207448e291f5000e19246488c7d097a16e441a84570f0e1a7405985f9015502c600582f522bd02be1388c82815b09c4644400fa22a0a62005c00b19f6001c1468c74801b013c80c400b8016001c641828d1ae1002e006800b0c9a192c857800e810301a4040400f8016194430e86110c9a0fac00780ad1a8a359c68c83cb03ca0e24673836515bd02b600780cb017e1934328800b07d60034003864903ca02b41538297055a1874308838908be48bc0e88085015e0f2c071884f08ba16cc6a68065218102be30e8611071234ec6b791d304f60c2c57a85d715dd02b630e86110712193432883eb245e192405680af1a16462c68640af88be074404283cb01c6213c22e843700c602cc35087690e2616cc0e88d4d06ca0ed2056c6490d824732007c64d0ca2002c1f5800d245e074404280070c96003c6448d451ace369c68c80650796038c05780ad016215c414986d90ed21bf48ed40b189660aca056cd671a32038c042864b0c9232b405681b9019e25f44bc85710bb615dc82640af9a32001c64480690c9a19441f5830701f602c2007c64d0ca2002c1f5800d000e003c101825f015e0a5e63b828d1a2109ee2d9884e815f48bc0e88085000e192c1e580e304f6353463d8675015e15c414986d90ed21a84059806322a244f466b40af8c9a02ba13dc0e307960744042864b00ca09ec25e80b30d361e14369829705660a4c2b842b380ca023c32480cf054e0ab4860429783a202140718065097a02cc34f87750e4a0f2c003864b052e15d429590b718e644f48a28c86852f023c0038649019e131415382ad223509ee03280e30796074404280070c96324413d85710aea14ac14986d70db21dd43b486af0d4202cc25d8d9f020a19fa149c57701d20124034820502de020213dc065011e19240678d31054e0ab485e425fa45e0744042864b015a033c2b885750aee14ac12f8d0b1a4243bc64c806501b202cc85b869f19a61dd489e8725228a345a12fc1d1010a0f2c071827b193a06e43e8825e84f70744042806504be06e465a84bd216e02cc64a869f22fa1dd41fb85a70e4a10e212fc64b0c920aca101c64d245e0744042864f0c9634ec687827b1ade0194101825f0ae215d4295858f05260a5c89e8cdb23a604148738156852f184430d8d650a7a169c8a4915504b50a4e04786490442088c15482c71a4d096e032825a84bf0194687808f0c92033c26284cf055635a46b2822101ca488a101c06503a202143258ca101ae02cc34f87750e4a02b406785750a5642dc66d913d228d02b604786510c9243fc153400f8c9a194400583eb001a0c1c00781b500d202b407dc08b01d20344057c4c50bf502b6005800d0c9a19441f5800f05ae080c07d864d0ca2002c1f5922f0c9602bc26285710aea15dc05640af80160034326865107d6003c32782030c9634541138065245e074404284b3099e097c3c3869d015e0a5c6cc425f810a1bbc22b8293056232d2101c65105ae19246868c9f079606e449085cd12f106d60038649192231f463b85b9232d003e917861d0c2219243608d3b1a9e09ec6b78835176a2d2c1d7845706161e1c1c486e3227a43cc6b2400d801e192400682ff2281003e328800b0c92003404782ff054e0aac11682db001e03ac0109036801f002c324800d05fe45043288649011e0bfc15382ab045a0b6c01082ad245e07440428007001e134c06880e918fe001c63d8c7722f601941e590c0801b192400680cb228103ee685920319390036005922f03a202140038651001a32246a28d5900ca089c07d81b504be0b4c1408d74836b35646b386510c9e192c16b8cad0562036414986ef0f0e1a74059901d1b4212b44f884d713dd03ee6ac8d45044e001c64480691ace48bc0e880850ca2192c326864907d634641e580e3169602c4074804909a615c42bb808102de081436c87690de63652058cd591ace1944902400d8c96003480e800d098e002c91781d1010a001c328864b0c9a19241f580b118f634ec685806901ea0f2c071880d16962d0c22e80b30d3615c43c285770da6080c10281b7037205bc65e8c9d00a20202058c64d0ca2002c1f5800d098e48bc042864b00ca15c42ba8577015a03bc6ae822701f60afc0da836f058602c41f8830d1a220a4c37887750dca09641d789ff05020b4a161c61d0c22192425d845d0586345a1b7c64907960f5a15fc007191d03ee005800d00ca48bc326865107d6131c32585750ae215dc0568d5d01de001c63f8d0f00d201240da836f057e0fc40fd81f71ac2474407d8cda87e319241ebcb4b08b213b459e436f8c3a184432484bb08ba3594161cb4b227a0e2418542bf800e31fc058c22700ca074404280b0836b012430e861108be0e240af9018815b14ac03281d1010a194432482d7057e089c0da80ad0586326415880d913f60a4c22e911485870b0c05686490796038c8a68b4b12ae0ac4696845d1926013485b8c9503024062161c00718ee480c63741b5800e31fc6878ca10372247c15a81b51a4d0afe0e880850c9619246a78c9f1a1a06e406c83cb0567080c4bc89730db2117468f41c78d4202ca07dc189010102b63258b4313e60f2c1588c98801b002c32880ad01f6)) (q (ReplayFast.packedGroup 6 0x73c08281a4998f1bbc34a4cc5a382025265ecf8f1f4e037c25e8cae9977023c17e80d0996b037c03a4cb387ea14a43444caf80c64482656c1cf034a473c0a94cab8562089c8d84ca780b600c2652c3f507e63f02161c2df061e0b0c8d84ca1899e11020aac1cb224a055264fd0090cc132762bd8c9b8cde1e4a64cc32107dd325e1268358992b04e41cc835a9927155c32f4c918aae11ea41bc62d106d051e08781ac8283051c00c8140884f1004822441d883a00742134c8f80aa12741fd841e9917154c28084d6991314042334c718c9231c2643c39906c1321631f838299070cbc1014c8189fe120263fc337075e0da263ec55718f713fc26b4c798742197a63bc33d06b931d61d0835a98e718fc0af838298e3199c32f474d8ea615e239fc73f0e9931be33490de972f0bf41e14b958cd2197a599d0bb079d070e09581c2964b0c841f441c1810a020c0fc81c096431d343bd8644956b022425e867e93f3022c07580d093031974254494f8aaa12ca490c05501451c561668b6f07f640b2232c0f90e2910d621a846500f11a468898690909f3f0c41dc4471f7d20d641a8de501aa38f241ac0dd01ae36ea411c0490145207e00f90aa8a97077408a81ac823b152c08e4747812a1d1c100411b823606b2173c1d306ca054214ac0df05ce089c14a480d833a05923fac10f03aa06b2391c3f90e451f468a986b286df16641b7478d8b3618923c4c0cb04291e1e20284030c49003e04382e9001d1e1602580808efb156425447758986411226fc36509bd1dce27f847a8ee3088c65b90e104b11dbe19e83588edb03b488b476b80d6078c068421d8b0e08723b4c18302791d9e0f2816489bf019405986b321b2137a058c06b01611d9606a803500e91d8e2ad865e8ebf07440d2473983ce1ce23acc13f028e04441ac47578bca03423a7c36309bd1d1e8c086d48e830ff42114723899e1c8a39cc305206d1a2e34586948e6f338410047338ab6135a398d04100251cbe26184f48e5b17d432f472781de12940514725805e108214ac2b1006a0a52391c53905251c862a787008e3f0fcc21a471d855a028238ac58704351c4e08681648e230b44050470f860a0f12384c02b022e0d6c12946f5820a072434a8697224616dc0a881ff06c61bc61e483bc8ddf328c03a43d7839206dc01b83d6814b03bc25180a48ddb0fe421146e9a2a61a3a14ac295241e01d2373c0f9042d1b962ac821a87fb0ffc1fe86248dc319bc2bc46df81b200fc15b86ca8dbb03e427a4387870e059a36dc0d90d26025236cc6f1218e137a1c3c63f07010dfe1bf8617070d1b46156848501491b3e02480e901010a5e00e82968d97020c8964041810601021dbc065076d1b0e06b916c8cfb019c33e46c18396444235fc40120791af617191da8d730bb485b40b3839602ca358c1cb23e11abe0e591e28d5712dc90646a98106484203cc06100f101d6030807480ef018403b41a5810a069212cc06504b102660418098852b021c14a41a7810a069a21ac06708690256041809488c70224231443980ce10e212ec06504b9055e031815682a7018c0a9415580c605520a8c06302a111860448460812f020c04b46a38efa1d1a350c77d0e591a7e3be870e8d3b1df435c469b8f121b2a34cc7750db91a2e3ba86a88cff1e148f245278f0a149a33dc7850ec919de38f871c8ceb1c7c38446738e3e1b42338c71f0d7919be3ac87568cdb1d643a0461b8eb21cc2303c7590d9d176e3b787628bb31dbc397454f8f1a153a2e3c78d0ebd171638a876c8b871c5439c45c18e9e1daa2ddc74f0dbd16de3b486d88a531e1c29445b58f0e1b6a2a7c7710c0d004e33b80128a5319c400945278cda004a1ebc0dd00c20f5a292c0610392037c0bb8037036e0f5a26fc06509bd0ed60e483b486170c2c4274523811e419a1a9c05706a51486037901488fb024423e40a9811602a2052c08b01490d76314835c86bf18a41af447f812211fa272c6490b85099603682648557023c15542a3811e0a8a152c08f05490a9e04782a689c3023c80942a9811e0aa226bc6270a45132632485c68967192c2a7416580d605920b5c06b02d505b6035816c8147022c05140a181160282053c08b014d05a6035816882cf01ac0b344838c4e14a2240c6270a4911ee313852088cf189c293445f8c92171222ec6490b810d6e314835a86c318a41b043598c520d6208ec08d023906b604681ac887f01bc21f444180de1102056c08f015910ee200843a88af01b48014455800e321a221c007190910de0038c7e8867001c63c43f1800e31da1f6c00718e10f9e0038c8287af470c03a417f83ae01ac0bf90ec876b021408181b703490dbe2cb8030861b1a2c3ba86fb062d0b1e06f89f885330b8c0718298858744a437742b381b2019411182b720a2096214cc3cb06290a5e0178252852701bc221427b8ae215cc283854e84bf195432e83e884070fb432b83e6836b1e1435f410b8106036415b803f0129002e8da800a81f7004c33d86e8816704040b88150815b19248d440ab800e3202005c007001602ac63a827519f502ae05680ab0016042c89940ad801609c405640b183ae0342056c00704de3202055c0ab0016001c64182751ae102ae326865101560fac0058649015a359c68c83cb169e2d2c0858da70bae2d22057c159023d) (ReplayFast.packedGroup 6 0x3afc74d8ed71c4e037c17081750396022425d8035221d0a96035806900be12fc15288351d2a39dc75d8e2302ea072c04180350b810a962d382ef097e031c035805f004202241fb84630b6216e41528e6f1c2e3acc744803501aa05d40e585c180ea328c2e04da7862a032406380b700de01b40108f971fb23f8422384f50bda3f4c2428fe3092a12fc17785a71fbe0fdc23185b10b720aac7d74da5a0c2191a1e0c4471fa10c5603783c1062a3f626d0c2831d4510d60de84349b3f367c78681bb1c75367e0de81b71c61367664584229b33063410b4d97804600542104d958c0a17fc2964315862a360e06480c50ae50c566c1831502de1e4c6b14d9382ea39e26bbc06f00d63b8c0b98e92862b360c22583c100de008c00a8d77062a364c2118ff29b2703240358069032a322c81f431588960f0426c84dd0f7e191c3bc877f0f021d742ed866f0af61eec18a87bc8f4b18b433043158f2e01bc035805f0c5e16442d785ab0b4232dc17785d10d0e1a3c36087a50cfe1bfc19281f1062a3bb26c6c47108b935de6c1844b0782136426e8d8d0f7e191c3bc87770f020c9c804866f0af6048428d8d770f61363e1b282ed02a935de295806f00da01ac77f8f9f1ab61f04315863f1aee19926c6c06f004600540c68ff31ece108c037806d1f3e01ac77f852b018e03146ad863f1aee36261ce8d87878a3fb26c1c3c11afb01a40378e088d7314042b643c1819203142b984db09b211246be85eb1b061ae41e0806d00d237ba1e0c52b0a7e01a42a68e0f0782382a673c7ef0c8d0f061fb8ce70782118235cc4dd09b211246be8669018a03242b9852b018e01b403580691baa37bc6ab8ddb0c7e1ae46c2c3c51c09360e06480c50ae135f6222844900d235f4703481f818a207a6c0c023002a108a6bec023002a108c22484d909ba01a46be8dfa9aff0a242fd4d7d80da01a46f7806b1baa189c6ba80c9018e031400f80151aae15cc2b8863f0a56322c2a9865f06aa04f40b7818d1bd235dc70283d387a60f126bbc05f06ca0bb43cc81549aeb0324062864b0ae135be381834a8d171a2c6e08db3037236fa345c68b1b6e06ec6eb468b837a06dc6da4435812e1a2c09640119aca37da002c011000a10d26b6c4311d8935a62aa8c789acf371c2228dc49acb11242258fcc9ac701bc03584491dfe05d47b34d6180de01a470785a71c11357e062806f00d63c0c7fc83650b4e3fc43878ffc9aaf0324062806f00d615cc6ab85709abb01b403580691bde3bac0ba8f449ab701bc0358d5989fe14f26abc5070a7935560348dfa9aa705c46e64d519aa205d40bb8e709aa33a340b98ee08f27031405b82168dc31b843c94d4f875e41ec1e687fd8cee1e523e2c7c50ff91ebe3de87af08621ed26a6c63f0f0d19f633e825a9a97187c311823c9a8f088c6a2c2ef04b5350e268904496bb0c045ae4d41817a02ec2f4473587f611f22e0c2e501b24572231c4630bc2170439a4157839e04140ab4d3f81d6028269ec5091a7710243124d399666191a558c4cd0b7a102423f48b191622ac4448812913292ac6092812b11ed22c6458893f024e2ac23fec7a10f6204ac3d347c58ffa1f1409487d28ffb049c09287fc9a6f13fc699c63f0c49342e33590488bfb17f42ff8d0a9a63076465d4d2f88e212ba696c34102660d7a695c031200a135c09882149a530ebc1e74d279faa37f42238fda9a4b1f84045808f0642093416a4d03849a0d823f0cd030fc114be3a2852e9a47049c8494d218fe6174443c4d1f87420d6268dc2b71c9534661fb90f48fff15643ff4d1784220fba68ac091011600a400b8d148fab174c3ea4d139d1a39fc0dc8e1a8fcb344c3f24d15884612ba689c5cf0fd134461d18d049a1f0cdc092834c9a071744417485f869a19d43c190068fff024404584ed09591f562e8885e8f8f13ec28b47b3812202342a98d028f531f1c3ea87a902561eca3eac127024a1ffa3e3c7a30f8e04a43ea4d0d8c4e197a685c5171a0f0d3433a87429a0b022c04782d69a0714042594d018116023c16c4cff874a33fa440c3a30116023c68047eb910217343f54d0186420b5a67fc24d05b133e6045808d19ef33e467b4cfd9d9606ec7314cf999fa3a3c0dd8e3899ef34047854c798c5231e267ac091011a1f3e28384b284f7023413d436986d21f3a403c1bd036e38ca1b4c0bf01820f1c1b4471987463262386c65d07dd0ef672f81b91ead0da61b48cf919060da4045808d02fe33d21b4c8431a061fec4038337004a02fc0b281490182022c0468633073a0ef44088cf706d21c3434f87030e320d341e781b719fd340e01280bf07360592680ce8119ff06f47174cfd836e06e470e4cfb8376390267bc81119ee201a67cc811100e02fc06083bd19f2204440380bf01820ef4045808d02fe21241d78f231caa06ec7604cf9811633e467b8e5503723d3a67cc08d1e4633de1d7884899eb3b2479481bb1cbd33ce871815099e3057c27f847b19df14f4676c4cf0add08e611c823b0c4933a63a9857a8e7b021c16f873c8a4f0194111852699cf12f41fb85a708713396111824499c304d41b04cdf8b620a9266ec1d901a1336e07b81db01a133667e9844b1fc1335e268844099ab08b41514cd3809a02023c5c78b0eed33465999006999f3adc2dc8eda99930b841728eb0834b))) (q (q (ReplayFast.packedGroup 6 0x37401b82270dde1b5a113c5771afa041c0bb80dd018a01bc00f8201044e1eee0d68d9e844f05dc037806908aa02dc00a80a30946126411387bb1b1640823ddc0b7002a028c2518559024201ac034819509061ec420a87ba844f02dc00a80a1036e05dc06e8037018a01bc036806b00be007c16482d1035a3cc47898f1b1e5a3c5c76e83f5196e0404113868890ef06f443b4227810e089c294487781ae025a439c0c5003e06b2352c023002a155c352461b8c82186c227486f8ab613fc233486d9bc2379c2228de290d311146e946af86ca1aba39bc73700e9219e15b8098900339cc0ba8e908f3b088c12c472b8d06191a37cc7430cea0d3a1aacdc31d8a112476342958bf20a460378d55048b3f64115c4491fc1041e14a822b0522041c224844706aa09142fc82891fc1113600f8015074a04f21e9c2891fa50d5637c85811fe90916148810708920a541158667048a0f4c7f083550b1d0f4e1158291020e091422380c7018a01b40358587089a3d847e98efb1f3620ec06e817503961abc170923106c60f4c7f4444d8f3a365a122c4470572199c12242b98dc23642122c0070cbd041e14a822b0522199c083806f000e3f647fc8d9b08963fcc37c8800820f0a44035806f1dfe08ac2c38f6702ea03747ec8107048a3fcc01d807500d601bc77f85871ece072c0ba80dd00da3e7c06380c50d1a16dc10283c905123f0c35783cb06c6361a122c06b00de3bfc11582910b0e3d9c0ba80dd00da3e7c7ec84d5081a0a0c2268f870e5600e41118cb70e061a242da82891f861abc83982b90489218e31f8cf090c3037c037806d1ede391c01c82b7198e1aa22c2c4490b0a16947f048358cd6031c062806b0b1216147b58f030d5e0d8c1b283c51fe1207e0e99230852308ac14a806f00d20a447048d5500d210f46468e0d088a381c37c866710011e2e3c590829003163c32f8355831a007c00a835502791be601180150a3e1a962ac841e852308ac3ce82908b8b0c4c2da86f888c30adc89b42918192161c062806f00da01ac034805f004638246ea8def1bd2072c3dc8dbd0106035c6cb8e0707e617e42f68df31ac2383c17084bf22ba471c35291590522171421c85e10a5616c42ba847f0a7e382c24584608f7302dc00a80a2887b0324062806f00d610f23cec4ed04551c3e31991a320e51b8601180150c4e108a35ccf5508923d4a2d4cf5d08923d7a115c6b9020e1b843878449045621b406480b700da10c42d488631f4a356c27a84950bda21cc309845d1f4e175c437470f8d72041c03680691bde21b42d4c8710b52169c3208777193e21ca370c10700d221843708d810f3a381a370c10710e21ae422388610dc2191a115c447089201b47cd822b0b451ae6083806f0e1e1ae44308ff30f3b105443446b980de01a4704870f0192031405b806f1fe6112c7fc84f50ab61ae2387c1070f3a0a54062806f00d601a440087af1c123f6477f828301c23e1c1448fc305c220d47b38d6303961abc36087b924620d8c25c839d1fda1c3c7fd4801804600542118107052a21c46cb881f094210346ba806f0c4e3f64226872b0bb21cb4381877f06aa190440085ff0699207e0378ff88f5f01bc0368f9e8dc31de4193851a852b01bc14a8ed2854b128c05142958dc2111c3d787ed054a01a41f682948fdb112476c47af8dc2111c22487ed1db201ac03485871cf23a640ca81750f5d1fb663e855f1db201a40358023002a161c7678e791d32065420f81750946207c7128e8703721e82115c5a710d908a611582290a9d1e7e320854f0eed1b860348dca820f15dc083806f00d21b8470447218c3e184c29e46e1820e1b842f6831500da01a47078def0b4e1fb230dc61b0f011ae623d84ff0d711b8618a80691c19041e18a8da5020d170617692308b4b0a247e3425b84b60d8c6af410790ee111c2e08da7062a008c00a88830862041c43385a30846356c442862b0dc219822d1cff50bda3fda083c4bf0baa1e7c2238d75019202dc03684310b4e168c2d28d491f4a3e6c27a85f50bf2128424a865f1f1e3e8c1aa82e51006041c3df87931ab9041e0368f8f01be01ac775805f02de06347a281cb02aa32f419b81070e420d3243bcda70b820c5406280b700de3fe42f685f91ff63f0c6d288771b323d9a43bc06f00da3e7c06f82ef00d63bfc06380c502ea072c35787bf24620d8c6c44835831a1e4a3f6cda511051a86381834e8b83369c18a85c10d411b0e2ad8c7a8d431b0c6d288770af21d54350859f08991b0e0378da08b830c546ba8447054a0a5476c42a580460054313842319850a5606480b709ea17b414a806d1d563b442d382ef097e12140638021054a3b341fb84630b6216e41558eb4854b01b475585f91d72037c76882ef090a031c010849709321cb470f80830d860a8c75a82b122e645dc3544295890a17e424a84a309421cb42e08ed5018e008404484bb0d860a8c152879302de3af47128ccf052a3ada361c0c5016e017c00f82ad074606b410d87ed1d16386475f8e7d006a0bbc36147ed80d6017c06f82e1226e0c4c37c91810d52384c0e58e108b83031405b806d00d6017c00f8ea91cda3ab470a80df199212ec01a85c1055a0e8c02081ad0436073c0e58f068b8301b47588ead018e0084151845f1d4e0ac42dc87ec854b01ac02f82a51cf6) (ReplayFast.packedGroup 6 0x1f043db84fb0a2a1cec3a485410a8612ec1fb81cf02a61ab435a91070a521ca421c863504520ed47a2414f820e04b40b9809700d20484035821f032a1e5c223806d00be10b40a78f9b07a63d8441d80dd039610d20a7c097085a10c4083812d02e601a4090806b043e06543cb802300da017c15282911c823d1406a82891e9a0b1c1708687221219fc0a7825c852305cc4398069024201ac0ca87a1044f06f40db8e34843f161c0e3c097038e21c4096810702e611240808023024201b403580690f7e06540f4857d0eb619dc10f82271f4a0e7442882891f8e0b1c343911305ce0f3a113c4470572001c06480b709ea1cb4036822709420f641c98f9b1fd20d94405421f818a02dc1ef821a838f071c083812d02e6025c2248447020201b42fc821f10763e6c2d182c705c212fc2d38687222619ec173878b0bc5087e06480b7038e13d40838121018a12846c08c8b18f615b20e3c107025a025c224844702423fd46c080c9018a322c2b8412d820e025c090806b00d204b410f8195038e10bc3de41c7825a01a4083812100d6087c0ca87971bd201b46f7802305220d8c1b28e05039601b40348def02020324062805f051237cc17080e3038e32bc2db852b0ae6031c06285770de20812148c797039601a4080805f07c6447c0718294843f04b40118097020e01a410f8e0d088a12dc70383e305220f84207810100d2017c88f8083011236f4705849d0f71103e03481cf10e6376a148c069012e087c7068023020e040409684b7052201b46f780c7018a0d8c1b28d8487c701b40348def05c20a521f0c06901ce0a561448df2852301b40348def00be0f841ec8df31c0a0b84073836503a6447c3cb83930f31087e0348c8d00da37bc15f8023020e032405b858709ea087c33483d907be38143c9865f06ca0e4c1cc855b10121f2409587f6825b01a40118097020e031405b816f02e237a40968e07088a383410a81210f26162c2418512825b01a408381711bd205bc06280b7025a085a122c6150c460e22096c107004601a40b88de9191a0afc352812d07c60f7c32f412d80d2041c0b781711bd2031405b82148047041c0348023025a05cc6fd412d80d63bca011c0691bf6008c06f80d5012e112422382951f6e3ecc1528e4e8047041c01b8075052204b4122802284af094c147424580d2041c090806b081d008e34391130d12041c01b8097024201b4035806900be064c3cb82571eae3bcc7cb80230166072c0808fdf09760fdc122425780d2041c090806b03261e5c34391130d12025c224803700da017c7aa8ef11f2a02cc0e5810102a610ac21682458a52095c33f412d812e111c0368f9108923f4434786ff0d0e19ec88480c700de01a401085ed0bf2349c7d984bf0b4e0b9418991730bc20ab466f8fac812f35f4083806b00de04b404b806902420914207c1990b0e1e4a096c06f05123f0c20781071afa037c353817308aa1ebc17082c70d1e1bfc09640238046005424a90171916107a22ac6a702e6037c01b806f0f5e0b1c3438689222646041418e670046005422a84850841115603780210132219c15682b108aa148c7b946a780de01ac77f42a5816e00541524095856e088c17086df012a0f2434a8699218e339412c834906c60e7a04ac2b701291156037806b1dce3e0c08082e6881f025c6be806f08aa103a289c211072e1f1222ac06f1b360a2410f83d907be01bc0348455018a02dc2c6821702de213c06f806f00da01ac77f8f9f1fda0b8440f421f8b0e087a207cff308963fe2113c0c5016e1b9204bc06f044e3d4c04b82891e950c560e985c0812f041c03782271ea635f4062801f012e1eec0838d7d044e01bc0908d7700da3d0c163868f0dfe0b8406f812d816e005438e409780de01ac7718101024235dc0368f43058e1a1c34486a72302037c01b812d0a260c547b286bd1eba104420780971c760a0c79f852701121e6c24c8f628d7b01bc0118015083e121425180971c750c560378023002a135422584230b51089e037806b044e1af418a81cb1dfd0c560378ff91afa041c0bb80dd006e1cdc2bb83148d7b089c08380c500de007c0db86bd035a3cca35ec01f018a041c6be844b035a1af2370c55509591af60db817701ba01bc05b806d00d6017c00a8d9f1e2e3c9476e8f2d0146072c24e8f310512022425a8f1f086b0b1c17090be844f0314037806b003e089c0e581c9035a3b72113cd7d020e05dc06e80370192031405b806f003e089c27a84850d7a1ebc43084350e22156c2aa84a12156367c3e987d7018e0314037806b1cca3bdc796887702021bd434a8fe522460b9a21ac06f00d61b846718d8b195204040de84350faf10543eb4861819202dc27a806f094a366c388c06f00d2115439646ef894a1cb235ec0c9016e089c27a84851afa041c0bb806f00da1bbc2fc86bd1f263e3414188608d7b17e40bb80dd006e031c062806f00d6017c03a86870d121a3c88991810dfe21dc7148e5101661af4170831706c61bc473046ef819202dc11384f51afa041c0bb80dd006e0054251849900ea1a1c34786ff0e2202dc00a86ef064a0282377c0dd006e01bc036805f0bda1bbc4418f9d1f420b9455a488381ba02dc00a82e10e3b1c7418946ef80de3f04044806f00da01ac7c68eed1f7a3de40808ca50a4d089e6be810702ee)) (q (ReplayFast.packedGroup 6 0x1e7a725ce2f06b1391e1d783cc9c73105c71c4e3d84da0e1271dc0bd0ae938e620a8be49487174452144e789de139c0684e3383d21fba551c5cf1545289e2e78a268347106423340e581ca068a718c66923551d6e3ad91b88a5f14bc3bb4e2f849609440184e29873a31ba708c63f1c21389e2e68bd894b329442e68c6485bf17442e48a58825b0b7c096479f8c661e7a520c5d10b92290264ecc9d0cc9388e265856c9c3f14f426785709c3b02f42b94e1b819a13d270cc11902d1385e28486249c2b132c23f4e1389aa15e2708c3952141383e2ea83d29bfb1044852825c9bef1b140094ad78c5e2b5a6f2c4cb0ae5378627884ac9baf18b4319862f16691a8e35187549ba718cc3188af8995b32b4257474d8e9a40022a1d0850a85371e27b86051b8d373626882929b8f42242334caf995e0d3a6e0c5cf160d36fe0fc857a94171744505431d863a0a3a6ddc4db0af136de0fc87be9b6b154c280847b191636ce1fd8db180b210826d6c5010aa611ea60ec62d0c5e30726d5c0510961369e2e58b049b4b07e46944da18aa6140402d8d9980ae119a55acab50bf5362e2ea83090bf536268309082953f173c54f4d87948217446294d85882a14526c0c5d70c6a19823cfc3370f3d35f62e485cd147d35de0fc86809aeb319c2e78c209173049c45c4d079a0e146a6b0c4311ac219126b1c5c70eed35863bf85db0b5528b619b863d0a9d27562e889d48fef16542eb87f6925b24b451685d1186d28b62e6892d94561724516492b92561724496492b925626ea6afc1291115053e080814e99833304803492d8ba224b2495c5cd1255357604981c49aab0cbc1e94d459a8a35264ea85d115a119c63a1867102f1042619881089a8b17242e689d29a77135469bc5d50bf534be02980a8982f0cdc1a54a4f880e34ea511cd2f149e17442e78a22949f293c2e98c169a5f172c2e485cd1441349e09585fc99fb014c05147978b96172460145fd8bfa1e5a340c3af0d01332666489ba99f7172c2e48c1899e310242cd4ce5825617f442f4ce388fe337e26084cd0bf5336604982da999f04ac28cd0850a31307e2e78c1e9993173c4c64aa995a2173c5544cc78b92172c4c54cc1866e3302662c3050bf5330e2ad8495098211ec281850116dd32f61a6833715d932d60fc81f312091f4e1d187d290bf217c3224cafa132191a3dac7b512e932b65b784e9096132a606683c4912b07e444a4ca58af6417c3204c9f83e62fa264ac3fb08f531b61c8837e90b3008c42c4be9875e33425cac1df07851d363a5874c96bb00b400e814296430c241e84ab586121efa54cc32505b5198e31c83af0cc52216276866710c1220e26682ff055600bc5b7475b8eb61e423cbc6450ef21c0c19387968d031a0483948778ef2191a439c1f9038921c6140828705b5219e09581291131218619285fa90bf1a843bc48518a161892427c05b084520ee2e48974906b172457e47bf87a242ec32144f989f21efa411ccd91bf5207e2e48bce8ea31d243a8480d89d213341e9480b8afe202682f86468fef10c42d546a38d4614b23ebc41520b91f4e19082da8f7f04ac3df47c187462e523dfc631214d1ef619b812b10bd1eee0fc8cd08f730ca41e947b7a0d641ca0aac06302a91ed60fa88da8f5f04ac37cc6f90a351e860fc81be8f3708cc17d82aa83ab075410d479986460b6a3cbd0850a2d1e4e316863314dd1dc62e48a8c8eb71dec8414463897a118a3a3c0d70e8d1cf60f2880c801f07440074709821a1c22365c0d90d951cde07383168e4f00fc433471d8aaa34ba388c6271a6d1bd601c8ce48de3041465643d782ee0f5a372c2e92361071e0f081c68dbf00f443b46bd8cd21c6235ac5591a291aa60f18b5c8d4f0e8464a46a5875e41ea34cc0ef014511960ed84648167018c059469381aa1aa208ec1e102391a26028872689c30bec2704685859a11fc28083fb08cd1a0e210847a800b169c002467d89a60bfc068467b8d0606ba2f1cb21200117860868019005a108c36184208b6b188c1c245a581de029a002c0050cf9168e26981e70ae1161602b81448a2733f47954227844e33ec78844558aae135a21cc63b0c6218dc636443595322fa4095898485cf00d4173425984460bb412c442d81d2208a207c04b021a060409f43e383c2051a06dc0db0972010212dc62d04b50f861fc852087a719a42fd42e781aa331403a42c78b2e11bc22e42b9806e32d2152c5b50dc5041e02a80a0812f013c0404095842e342c10a405f8b4e3512011c0c9016e01b40358107012e008c02f82b9006e111c2248eeb1df63c0c15282891c563bbc06a809509ea17b42428f050b4e0a0c774886722ee351a04ac06b00da017c04b810700460ae4775806908923c0c2238efb05123bbc1528e2b01aa00dc0908587032a3b9414181bd012a3ba215cc06b00d2375214ac6950d32091a148c55b08cd097627d851484b71a1433042298d26219a10fc3af0f15071e2a690aa829f072c0718cae825b46c48e5873c80bf071c04b812d0892111c02f8ff50d4a01b47d281070046053c2c785a500da3e940b9810101be0b1c17086872226442414182e71f123fc43b8822307b2096a0a7c097089220d42c2405f838e041c0968173012e111c01b8101024201b4035806900be087c0ca8797029e1ed463e855f0f62) (q (ReplayFast.packedGroup 6 0xb428689b1129d406e16c80ed014540561d2824d05a5048e19d81230699404e32c86530b1d400e8e086929ffb03c46694ffb91021f826b7c75d1ade180c2d044a389462482516c59114593b9e0e98ee695270844714497f9ff62fb2472c8e5152604944bf46ed8c4e1bb27fdc12b130d3fde4cd812912892c262e78b089fb70e5c7184fd58c4e0e041c281e31d821c440b34fcd87c6253a392c01b0e493f0606f8cb69f7b01440544fb781e2085a428c85100613eb60308fac9bcf037c6f34fb386720d326f3c0e301ce379a7d6c06300ce37425eacbd5196d3ea627f8f129f23189c3258f90801f12f42dc800f169607ec4684f099dae0fec005476989fe31ec23d80590ed121e663e8557100b016423d44c38986201443c4e2d856e0364828476f871a1dba3bec4ed0ef9130e0de8878800b12fc0024441898611023fec7fd1a5138867168e209d07389474381b91d3138b674981b91d0521e671b81b71c5920160dd8f088dfb21e43f9824110090a5601f82b7052a1c9a2dbc5b70df93e9e6fd81751de53e8e6f981751ddd19fe033842f0cfd3e86015813c82a704140a94d0d8aae34327cec23905453e6e1c88c829c67132c39a4d978472148a5ead1eb061d1da60868768936f19ac7bc4977803225da4d8c1e1035925f60f2816a8587089415782c292ef00b42104971801a163a486c9b1112607f44bb41dd83ca406a08ac11503b92386025905291b305ac0b480b900320202446c8d903fa07e444648d991b207d44b8436b86d62f5447081f512f90dae1b589b703e624321b5c1fd03f22262032c06300ca0daa6c1c3a306420b4a6b4c6cf051d328e1d1839d1c61216e238894e90b304340b4485782be066a429c13906c11ba606f86e900f120fe33d905c9007016c12947e39d6200c4097835a8813187c25984091c291f7666f85e508b91f2632e84d68f83081c3d8c3bb040518ae1d0862a8f5717543dc47a787164232315c38b0edd0fae1d183290cd20faa023c64b1ad1000e02d8ef080030214000800321ed004e1fa804700250bee04782fb01a1069e08181c9034d08ee15382a3047611721eec3dd07aa197a297c0ef09821264051801d08f903267cb83651f9503168438706802b216400a880f018a215431586450f0219bc3bb90091b7e1f2435287dc818b0324062863f0ae5005600a8d82887b13546aa4143825641ca05bc52f035d005642c8615002a050c05b81ff8ab611ea05bc02310b6032405b84f510a6174c3f187b90397175412d41438c12365c011843d0ab6215c2e887c10fc501de3f7909e802b18ac42a806b00d2007c00a80771006050c0e587a6828718ac0358069003e005465281e9028a065203bc855107e07fc29583c90c5601ac034801f002a328c3d5819b02861ec465280231d9237ec779812b00ed1eae1ce87aa994707a43158ca483ff215441f862b00d601a400f801502de072e0a186451c66364a03bc0dd039607fc36b8ca3224601dc00181529f2b04ac28d4f938c42184c1c24855804621527c8c5530cbd3e3e05182da84b30e9419e838f06b503ee11180fb04b11cde17287369f0705c47c14e6187423982441c5bf11051c9e06c87269b1f01946c74f8d80c6447a7c1c1cb1dcd3de62ab858e992f0e9464b4f75874a197a7b9c31f0bf5107e02c841e82db05b47b8c34106b501fe03f80d09edf161c2fd4f63824a426a7afc28305b53d7617b8cc49e973b246fd81731de517066ed8f2b1e32170476f4f43811602442574f33811a024425947758d7e1dd42544f3182c21c82797c1611d8e14f2796c1610709214673b88509e4705641c24f1f8c2a185c08f4f1b8c42184c1c14f1784c208f2789c63f02be14f270bc3af14bd313631f8e16887310e46264dc39a8217ea6a9c2d905b60c6c15542f38bce0bcc2fd4d519aa2377c6a98dc2886f45e421b4f0d89aa3ffa503c25d140d346e7d48d1b1ee13c2e7d78fb90562397a778c0911de13bfe3258efe9e0f3c1c7d58e53056a3dea783cf07055e0adc7264f079c8a0ac47ba4f03875e276a77fce7705f134ce262857285f3141c69942f385e60be42724ef985e60a8a70dc0b91c353bde7c08e5f056e3ee20eec1dd02cd08b611682a89de30fec0184eed87f6337c23e4d939dc23a646c98dca9dcf04040a94ee19dc237540bb8ee49dc305c40b98de88a4b3d847038fbf1d9e14947974edd85fa0aaa76bd10d0015101e203847c9da30e141c081e302cd38ee05c8e3a9bcb37942594ecd9e420f2c7884ec7899e411263fc63918fd0e1e1c3837e8d731ae46ef4ec599be0b320a7c089097a053a740ce8116993b061c28ebf8232189275dc0bb01720f0a428c63f10a13ae626485e705453ad612e8a3c9d630cfc1a080309cef0d0c75840c780da031c73b40a580aa0292758c34500613ab626284f4846f08dc0054ea9870a3aa41c04eab89b615fa754c2fd03c60f0a753c63f0a160d143124ea389fa424274dc63f21413a560af837e9d1f37ec1738e5e9d170ebc5734e899f963ee41e58f569d030ebc5794e7f8222044c3124e7d83b20f0a73dc33715d539de03580c507860dfa626c62f18992b5e321908315ad373e77c8dcf08923bda738c7670a790f1605d80b9078939be13083849cdb0fe421f4e659bae1902730c39718dd39563358c789ca30534779479f8b3a) (ReplayFast.packedGroup 6 0x7c2191c3190646421200ac5071e6631ec2af87c1002a356a44ac89517a226cc0f989089117222c4b681fd1305382620884db0afe41dc7ca4d619876349c4df4d579e062eb26a3c9bd18d231745ed8d49165d32ae00a8d5695ab2b542e783a515512b66822853c95ab197464584851b6a43b2554ca7f16fa258c6938baa8c1f185c307861d0c463fd24d8c9b10965238627e852c90f318cc3168b1c8f8304c409b803087ef07241fb473785c232aa236c46d204108760ed821c8e5319a487741a38ab6068a38fc18111c1069e0db81a685f701b417d470987261f02375c4ff10f1128e07784a28dc70d1476046ab8c6235822e1c0190e110be632582f8887318b421c440387f2100c23343e188760f8425645a781d624822a6c54d1c4512e602b908087ef035c81343b785ea336a0f8c13d028201646d64153839e054a074c207040501e603c80e91cbd01e6111805f22121a1c177803f00f237ec716828b1f7103a6111805f0dd61ca42d3871f1fa603a45658fde81d3088c02f86eb0e52169c38f8fd300aa2b5486386fb0b861b8c17784bf00ce0fdc90586ab1bf63ee407486cf01ce1cdc25c8aa9076e07c47ab4ad58b4e20c2565c05507f612742104aa9a08606147648ef30086040429446ab8b4e351c37587290d560a2c6fd446181b211822dac6150b692a3e7068e091fe500460088fd6912b22540fa81fd12f1225644a88dc928704e463d48099012428a45ad0bb21051fbe3f788b5151e2aa456581f912852b460ac819293ab053486748b595a222d41ce87ef03d21af44ea47ef95b22aa43f78aca916b2b645548acb128622d40fa87ef80ee2b520d7c7ef035d42fe0ed90be9a9307e43fe467b824e19ec8494adb8c4e436a554cadb09da2aa256dc66715b617ec1928d4895b7175456c825b15b53fe62c885aa9c1338247fc4b25874619a45924a0b8b92282a88fc1cd0f1544762388fcd0a1e04fc02c80510e39446e1ca838d02810d1e1a38786a233425c1474a158b92285288bc1b70f8d4456106910aa223429c30f885aa21f0dbc264510b865a0fba881caad0b3641a400d813ca1ff14042388fcd08cd430631791a49567132c86046af9d963af473c8dcb1d321abc75742b181260ac468d48f9803600ac09f478981761e22459c0590e81224e44988f9024e04ac45948f991f2049455950fd81d6029a87cc0550e812dbe258855516de12aa161c0e307960b0a6fbc085044a37dc3af50f7898211f268cc0891a3143ce29c8fc2994f02d405f821a98db329c6364c998cce0e941cc82111931151e1cd85570272135c31185030a0a151a877c3a31f2143b61f187cea1d303ac873c051014543961b582191ead43862e985cf147d1d462bd87510a81437e01782a305520bfc16350dd8cce403a86dc6671925435e1278a98a1ab07cc66850d38c92197a3abc5e70ead0a4620d8290990f0e8464347a7874218ac02b87a6871f0cf41c7813506b931ce19e838f18e543460f98d38a19f191c0bc86bb0f01432619e838f1d35315e317862d18ad43161d2824d0edd0e2e16a82db0cba220c25641b387420cf4315838b03660fa2861c4b1095a43061fd8b6e955b00b400e813c932724f44c98125155924f609381291279388e0f08e22a17f411c2b950bd8c2a188c1c14e099c1a112c7044fa79f4e3d5a85cc3371ec542de32585551eeb18a47ba50b1a3260f0a857c5cf173942b623c845ca15317245ce50a788e21322852c4a9214345c42574cdd8c42184c1c048bb860a3372347c8bb11aa0ebc46240fb86ca03ea2ddc3a10f4d05460a890e3196d01e62248078848f088c01c8079048e16ec347406f80de034401490448e3f12dc222871e9ee719a47b95099872a080a84bc30104c9423e181826505260d8c29581569feb08e41554ebf8aae119a653c27104051bde3c3904489a30c146a184d100520342174c1171d7d021e04382e922b91b461fe8ca68cff07940b3407981c201e2002c0e705de112400244e38cfe1bda25cc0e70972138c3688312834b055c8e781a49c1b383470384491fe9383622284471c19421e1ac908d00ae04fa689c5cf1555227e44f88a50ba623b2513c5d1144d227e2e885cf113d221e6898886a02b0c9480a4d63a13e358c8434d138ba222c2261c4c31a2514ce299908f0ba22eb2847c5d11e072d1c29bc3af15d914ce4f68f0313fd08d62998537046942267408bb6a10f16442d749cd94a223fe2e78a249143219c47f489b9cee3212443c88711362494094891a9137049409389cc910f2284443812b1135265e8208012928301440a248b9a07a0b62376c0550dd9162e2c586dc9127224c4cb8129128115260f085492199219e43388b9128d1cfe27d873f0a81281e2e88415140d2bae1d78aeaa10b15c413d80d0a0cf03d43c2505f875e2b82508c5d10b9e2842829cbe70b9e2fea63ccc790281151e717835c8937126c2a38e32a09f02fc05a888104353a0e27d81270a2d33fe045808f19fd089e1138e82a09b009400b813ca07b005c013903ca09319a463c47fd8ffa1a9281fc7b3004a005c09f503d864a094a81dc091011612b281bc61f206509ee32580c3017e024413d4e9f8116023c32b82d89c430ad41588e9e9a3312ec68c4d9f9b3e3882819c091011e1322813c1b90401408e1d18b24868f00bc0168346a043)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1040368ed4838f0e940a740db932623d409588ae801f00542b290cd074a0504000852b0746197432b800f077e3aec1e182f706c6085416e83050b1e089c297814f1d323a1c73c8ebd1db63b5404281c9020a038c25e8310801f00542b290cd0ac60e940a080010a56197432d86510cae0ab4007858f012a034c07880eb01ee144c0a78e871cf23af406d82e31d5e0d943e88156829f071c14d88aa81b7196c3288e871cf23af476c8dcb1c4a074403182e3006a07bc76a806d01b601043498edb096e1a547699123046a1004847406d890a123c39a8ece801f005486683a5028214ac1d1901d044e022c29782c905a20b3c25180ef00da034416e82990606117c0a78e991d0e3b2c73c8edb1d4a3b5475b8063044a003a0a7c14f036e3da47a38f6d0b72071c468414f9e223b7c79b8f211e7605c40a74299853203ec7888edf1e563c7426f8f1881f702140db81031dca3d6c7b48f411ec23d1403183f5008603ea14cce991d9607ee7528eb705863af2036c14100d201b43e286ae838f04940938a76836313fc64841a58d621ab48c0848d0d25035632e86570362163c00a8565219a069400083a507460ab45a788d5173607cc0928f111d3206840a084ff1922405c00684a31ed237a472080d5006a071c2468849108e21145ba804105ba139a0e3c4bb203e3d9a0d8c0150aca43340d280010746197432d8651055a07a43c48587012a0f0c06980f101d603dc42288d5173604940e381a1036231f476c8dcb0a26389475e8b85006a0b8c39f81ef892212d402041b180020e940d288d5024a050455684ff19221bac82a81b10cea1e0c0f79007176d07be2b18af50c7e41146ac41b18ac641cc0d88af4838f06fc36686c920d61d242a141b18c7e071a0d2c3a5150900061d2893512d600041d4878b12d1000600a8565219a195c32e83a3074a25ac44482ed0b1e000427f8c910dd631f4006844d027a009408681110a56255c0d88f5b1e22069477241b1836238140ba8ef483630f2c1d78fa3129206c431f82f5071100062b290cd0a560504191895f12ae1f2c4ae829b053207bc0fd84fb0a2e3b2c743873f0a721d0c1d88ed30cea12ec1a68fb300020cec68c42ed802a159486683a3074a25ac444852b03d20bb40a0832392be257414d829909f6145c0a4867085db158c27f8c910dd631f482a856f1ab218fc1cf894912ae0ebc7e5429992ae0a6c73c8ecb1d0e06961d781a4838f15bc6ac41ad83e62cca0d3c127106d026e04d8ff7024e049455b409b91fa225c09588b6813318bc6b140218d22026200ac567004218fc283865d002a057c29e809b084e1f3a04dc5690ace18fc32d865102361bda00ac3a50042157c65585690ace005456a85070cba0c8c0d381c70d9e06b43e78c8f05321a7c2e486bf0136007423c8699151e2f8a04dc2c9074a00842af8cab0ad2141c32e8f330cb638541768eff09ca026c3ab42ed9c2a195c2cc8ab1006217ec04d8eac835b15a42b380210a0e0a640d641c78042069c2b3855f002a2b5428383a50746197414c82ed038e26c2176c2190282089c4ad42998c7e00b40b08ad8834f1974236855f074a008465585690ace0c8c1d18219002a050431f8ad50a0e14fc15690450a7a152c3e7885b0f2a0dc41b981a7044e0b241688c8f013a126484283070baa0a641b5825b0f210a6674c8f411ec2167c21a41a792b2126410c8141034e3a647b38f111e9a3d6c720889300ce10bc17181d1007a036402041a7843224340d38ebd1d5e3b2c7438ed301c60a6417681cd010a138a0d3c697034e3cac7908e351d9a0b8c01e86ca8d2f1b1c36286ff0d2e1b7c73182991ca51e5610c81411eae3ca476481a7036e1b14445869709321b7c72f44998d9e12646478a8e8f232e8c5a68bb717662ec46df8c9b1b011e3e6938c068ef72b2449f81f915191a7e4588c19180617f45534639903e2f421b3c1fd03e6258214dc29b12ba04a4444429b825604944654021874a00540108a5f12922b946938af280430d9c14d83a5055a14ac352878f0f221e54381877b0d3e19dc0108a81213e2a0a1b3c3a30c720d9c4ab463987460e9453845e18b922d2a1b3c29b07462b7c00a83a30c720cdc59f812b21362d3214dc3a3169e00541d283a3053617246ab8c3b137e2b4c598812b20e61c0c38b83cf03f2157c62f429b85360e9400a85070abe2ed442d819f12d60d9c56e8a6f159a18cc0fc8ca486cf2e1409583671cf63184631862f21350d9e0958d270f422ce43db86cc85372b545ba83a315aa2cf456a8ae315aa0e9414d89391a92157c552429b8a560ab414d86a50f221e5434f867700410a6e38090090d4901fe5be814312c5008619b83af18fe353c1e78367069a3e0c07182e10fa1005632e8015074a242200ac96d0ace197423685071e660e941d1807f073e31ec00a847b0abe43b40c7818d0042092424e84950ad20c8c07e82d50536034203fc96d0a0e01fc7e686c280ff25b403f84710ace197428383a5074611ec645855f03e2106c24e844d043200ac2f085690646356c7d3808101760aac14282d49ab70efc4d9c68f1f9501fe2b3865d08da141c79983a5002a11ec2af8021049212742b4832305aa08cc14d807f051d242664589090d7e43b24b6c65d1b6a141c87689b112ee119a484cc8b0a0e18fc7d4853d021a) (ReplayFast.packedGroup 6 0x2e12009c6570cba163c0f4801f12ae2b7c5388b4d066e18cc009401f803e2bd4579862d04b6362c3df401f8ffa2a145db896b066e18cc84d8121025631f45c24013a13604840958c7d167d001600a8565219a00147948001072a00540008565219a001400982cf1c6a0b2c78a803f02de15dc1d182ad077e3cac00f8f11039a1d1c06b82270306063c13785c0803f0e8c2324013802a00042b290cd000a004c1ca8f288027000400a8565219a0014790857707460efc7958f290026119476640138a560ab4171816f00263c440c6818703223a1c76f8ddb0572438c7734013839a00ca007c249049e00c2002c00f0026397c00080050b0e004c7ab81c90ac615940b78577002a0e941d182ad011614bc16482d1059e128c077801f00d2012406882dd006a25040cb815f077e3a240198ebd21e63eec7d58f7b1f7e040c02181b700ce0fcc6fb403585ba07240b7852b005a03fc0ad8197022201b41df8e8900663bbc03180868067038c18785b70409007e0cd819d02b62502009c00f0b0e158c2b28085000a00040b78577002a0e9400980610066007c7208e990a5e0b2416882cf1282128c7b48f471e823d3407f8f61044a00e46598fc0803f15dc00085650ac6161c0078013006605bc29581c901ba00d400f8e2b02a61acc891904121b21b5c34682050082394c1658cb71c8901061d18fc10796391473182c504d20efc726874f1c91007e2c38001002601c400785770aca158c0198035032a0184002816f002a14ac1d283a3055a022c29782c905a20b3c4a084a301de007c07f80d105ba021c02091a700c2021477a8fef1f623e147f4815307ea089401c8730810f02147d58f7b1f8a3efc7778225132e054a020c0dd03920f2c1028bd50dae3ba48918152806b0e8c0af8183077e389476582c905a20b3c0fd403380e205bc00a83a30242040c01b819500d6057c29c8369077e00d401986d5220e0ed201ac0851ece3d6c0e88e4100c214bc16482d1059e128c07780d105ba3da47a38f411e9a3d841fa84bb044a037c87a4033839206dc06e82008027003c2c3800102de15dc2958013008200d48208153006501062bb80010b0e003c0098103010a05bc00a852b07461b5c36a86d32246441c0a98041036e021c0af8189077e1d7c70240879baa38ac29782d109463c047748efb07ea010c29382751dd500d62bb80010b0e003c009816f006a00ce02081c9036e08040718033031238ac1678eee808337a40c48ee4806b1bcc090800f0b0e1594000816f0aee005429583a30292073c0ca8035008214bc16884a3072a09d41df80fb0de101060cf83a3055a3904113820101c6394c1608e4d0dca46dc7314035839e04840cf816f0aee00d472082270402038c72982c1059639341128e44806b04840a48195039e05bc2bb83a30a5e0b2416882cf09460e5413a83bf01f600d47a080951ef500d611282231f15004e0b780150a5601040a9912320821b5c0098035031e36f416482d11be208946f640359c4a0b241688eb7044a3a92009c0350082073c0828063010a05bc009818f1d32021c04ac0e30401004e6de852f05a2128c7058ded0026381a043c085033e089c29782d109463b5475280131d9d00d6019818f1c4a0b3c75e40339b7a0b3c6f9400f8b0e0014000816f0aee14ac156800f006606e40e483f70e8e1b5c01e80352246054c020c0410306063c6ea40419cf206246e540338b0e14ac2bb8093033e05bc01981531dca06240c18de9044e0b9a019c093033e05bc35680412302063c1438281044e3d340858f40801f05bc2958033001d01b631f90eb113500ce1d2816f055a056c7ab81b903921d1c019803d028a3b22002c00102de00541d283a30cba0ab463e81b107c6161c25180050ed206047948f571cbe06e474740058362405c2c38c7d07c615dc002818f1e5206c42bb8c7d0b0e405c002818f0946397c63e818f0b0e05bc2bb852b001f3bcc0a991230dae0fdc7ab4005894605bc2958005203e3ea41df800f0082054c6ea8ee503720b9a020d12320821b5c34683f70eca37a2007c0951f5a39047158e691b7a398c733815301ba12ec8918315010e392422b8e4c800b066c25183e31dbe3c4479b8e3501ae407c044816f0a563ea479a83bf09763cac6c782771e31000600a852b074a0e8c32e8657055a003c3758c7d036204f42268aad0056009407f810d021e000476f8005202e0034251901d1e6e376c71a81a51e21001603181b10dd6163c79c85650ac61e2469589f90786336c06980f11c6a3cac7908ddb05c6074c01a81ef1e6e1cd42428041096e411479a4001801e31f41d286eb027a0434012802b155a11340d880d5000200541d1865d00da1e2480e85650ac6336c69583c301e215bc0028d590baa18fc12d839f1d023f2a002c56318fa1bac09e810d005606c42b78d590c7e0e7c1328fe11bf63f647f18f97000a3ee204ac1d1039e3bd2036c1b10cba195c2c7901f0362163c2518c7d0dd604f40868d590c7e0e7c1de400f800200541d2865d0cae0ab40a085650ac643340078539038e3a1c769806700da163c1138e990a5e0b2416882cf03923b5475b8ea51d7a12ec11280e3025901b603390cd1d0e01ac1d1865d0cb6194415687890b0e025481c89f907863b6406980f71b96144c71284b71d7a00d40e882e303de)) (q (ReplayFast.packedGroup 6 0x15de32485638ab23dd20a9c15316750cce199906e8a930e74811448f884e135a245c0bb2055122605e80cd0429121e245848f0912121c72b448f9f9e123c72d448b9cba3f742458fd08a8f0f8c6af423591f20d7a011c0230469071e01181c68403008c10041fb804607ea112c023044908160118204837f008c0df4191804606420a2c023028912e601184b8801f008c007454380461f02020c0230081042601181088a5f008c88745298046151a293c0230ead134601184d08a2f008c893451380461b42001c0230005143e01188ba8a1b008c44d45078046421227dc0231ee5139e01187e289c7008c77844df80463ac225dc02309cd12de0118e768933008c7174491804634c2246c02319b5116e0118cba889b008c4fc443580461ce218fc023063d034601180d08063008c018442780464012204c27f0bf50fde2e788e287c704ac09388ac877b0f8c1de43f58ba6284a1f1c5cf07c50ef61de8be087e717245af42cb85962d6a17bc2f70ba228521f1c5c917c50ef62e58bf6876f0e8c1f7438b97da38e45fc43898aa61ecc204836f80460dba1b9c0231c950dc620b8bb8867710640ff415181be054219cc6d90e6d0c8e086816685d30ba40b343198ab2395218ac4471ec90c463118454861f154c64443018caa17ea011c02310250bfe7a283651dc903260648ef285f7199c7ba42e78c460d6a035c39d222901a609c839900d23494173406980d201ac0cc42e782721a9c31184d70ab60e6422a83a105cd0bde5fb85cd14250bd622e84c905fe3e72176c2fd0c1d0b9e7148e31041a3ab439c8d5485bf173c5ad42dd96da174c4fb42cb8ba227ba161c5cf055f17444f8429ba15e2daa0dcc29b037606e474b429b9c4a06dc71f42998ca6196c1f74287855e390a13ac0bf078509be318887884d3155c2414235a00a119a112cc4d10a108163e084808403192c31281fb8a1e143401841ef83b6163a0e9c4a71241074627985fa839f098414741cd8b320a7c27241c9874a340a0e3c08f0cf906a60d4896a837f165c2cc87c08343189c3b1419fa00e402c331418786ee425a0abd0371e6503767108e24806f00dc06e817700e901e67f18f811fc23f6403c8f96823b04741f1854909ad041e2568107095104160828c190ba62942082c5d111fd031616f8a58807f0a7c2cc8f16804317244e14015868a02ba009c5990479000600989690002004c5d18015002600fc5f88015002600fc08280210256061c0fc8157018a38246074157847e1be420a8c54818b008401f81050256061c0fc8013002a195c1928c55082a3e543a183270ce61d4c0e2857f012613540c1403f830e07e401f832719d100fe010810502561f1a010c01300422e0a01cc5cf181d008600a80131732061c082852b055a067c46980390c0a0cdc19c833b024a07e4062834f007e008438d403f824a07e4062834f107a210483c83d105c636fc3a987550d361a740df81c502f2068406c803f02ae0c44356875108b614a2010c6bb0c0e19bc0104039824a00e41a641a59756173c5b9419f8cba31ec0908013030e04144318af31aee2eda0c3c3a300262d32082c013074a2a0a07dc65d218503de6768fa8807303ec3834013800200e45ce85cf0b922dac0098ba081c3071417180498e4e44ac8b34013809213fc000803910aa20a408280f7074a197432d865118f611ec20d841901c239ec00981451d8e3cc2070d09b0c5e2e7a024c00101ee041401c85fd16f500e608280f7007201242fe812d12b9012601c810501ee0e8c2fe8b3e8073041407b83a3030e00e43878ade807303dc08286510cba0e8c0c38811101e255c29582ad06c62d24317885f0c8a426c3bc878100921a6c35d866f004223140c88599033d00860fa817d02f206fc0e2857f01c200e40ab84910041067e2f08b46832313fc63d8fa90f820fe423d418f967a173c5a341878002041407b865d025a061c1b38889031e1de4381834d066e218c4a4418f8c8a18bc4b24187830e03141a641878bfe32920c1c38b0bf5056e46485cf119d054e82f8b62820b0e941d1810514e105260f090cc828b39dc01885990e2104b60fc8ce681ef048432e8c7b01ed042e4ac8125118d04161d2800114fa0e9454083a5126a07e403b40f7874a2aa41d280f714ee005453d84fb14e63614336878115ad03de07b80150256257c27d89590e560e946c28aa881ef19741d183a501ee000432b8b7b12ba07e408283250bf613544054105874a175412d801e82071e0407dc66f1b7d03de090895714e204ac63d8b3e81af197432b80d70b1d038e266847c81af07a43fe40d581160b52069cf5d0785031e45a83ce812b33e43ed408790ce22844ce8125157101b614e845e80cf058408f4061803e0d3a024c335066e1c4456f40139d4e1c4409e80131ced010e62b909a806b3b1c390401387f23ea2002c5c90fdd00060098001072a00042b286570cba00142c78563041e004c1d18043006a057c0cc80610091018e85e83010b6901860af865704c60c64662837e80930f0c13c8e94808706c42b78fa88083030473b806c806b0e8c0c680c7074a00d487883c3172e0c0474d83451282161416a4035831a057c1d2865b0ca23c6c74a8ea705f605144a08585002e0edc16a4013800a0e941d180128067297c4a4812b15c9007e542896b0256) (ReplayFast.packedGroup 6 0x18e41234593829a0e7c2e488f7184a164c46c8e508b2739440b5885903ae1caa1b2c5c918910a9616982db08ae35a20a6c14d054a0bfe2e485cd13ed0a960a6817b93f617445d4414d829a0e7c0bd82190c723d5a0bdc14d064a0b7c0bd8af105fe0a942e583650b9222fa1b2c66704de3d8c5778ae315ce180c2768d370d550a963338a6b14da299c2c985cf0d560a9453142ff8b9225420bdc2df029a0e7c192826f05fe17140bd823f0b9219d453f417b82f623d412ac5c9119d05ee32085cb064a1e0435d877f0bb62a042ca85ad04aa0a3c0388771115607cc868836502f516b633385af0b5a10c42ea919f154117162e4896285ff199c320877f0bb61de438187ef120e1c3c4488901115a10c42e788ef1ff20a962768d36829b0c941568349049a40541d2845705b61b3c3d08219029a18e47a08f4d1e8a37a417086f5054a1e720a6c325074a405422b824d1a5a05a43d082db0d9e086415686391e823d347a28de91dca0b841b2814d1a7222d20a6c7a1043209341d28d2d02d209bc3208779202a0c941a484570b8a0b6c36782ff19fe0a3c0a680930d363b8431c81c4829b0e9416d86cf057e34b40b48cc710760d441af8121029a087c44c414d921217ac486814d13aa3c142eb836a921b267c4d3888d17d124261d281a1198d0bfe10c89090e6e0bfc69c49098b922f5a3d0c24d064a0e9416d86670aae2b6c1df800b0f4245ba2e2c2db0d9e0ab44848219112a3d047a68f451bd20b8437a80df0b89242656d830b077e0f9a123cf411ed63d5c13b828d1e8a37a4123844b08923d847368f66920f26ec4878d0f0fdd24064e08125122922464d1812512011ed64488cb50f6a2f3a428c62310a123fe325907083a3199c0e848e18c6e238245bc651116d1b7e33586de8633192418c48fd89da40b210ec0f90439068e28181a2815b194416d80ad05b123ee1708e2c91eb18cc85c42b186120ac2471c39118d922ee2aa90fe916f195c63c48b581be2f523e1c7c31b2d22be45885c9133118e644a85c9112232d43da8638912325d444881fd135d22b6092896691430144656489b80b21d62449c85902d20d0463a488b813e435a3ccc09d0f3121e600e809f00b232b242fc98d160e07cc69446e38876002a1a8c62306a2217a23fc6d90dc611fa1aec6230a0a140c24c835c88c310542098b6484eb020c23040c1818209d2433c25100b20d8242fc1a310a1215634e849906c1214619f869d0522137a424cc27029a23ea422c39b09be2112423c50306e52116273802b06e5067e2eb819e907b05a442c850508a920de32287bf0ef20c2434d8d5d05b5207e1288135190d15de1d183210aed204e0fa857e8dd30b8437446db85c21b6a407c7c72126310a33ac80f0cea1e0c408c6450c6618bc595480f982e2bb2405c01b04923e3a398c3a30e62360a402c14111623b223f1c90f0b9a22923edc623068239c23e8c7d113ca17244f347d18b9a17445964235867e08d23e5c12b1a0d1f1607582d68f831b6464547bb98fa2ab435847b7824207122f0c5e117f50eae80387830cee1e04337863320ea07e41d583ad0f7e15fc26e84d9226d1e867ba90151a12002a3cac55b1bc115a627f855b0676150c63d411b89fe154c25986d50ad2046a3c8c1fb0356253a3b4c73105a51d8e05d8eac8ebf27942e68b2c8eaf043433f47559cfe04fa3a9c09d09591d4628587388e9f109c2a184548e930e9c56d474789e613ac3b54227822a089a39fc15d06fd1ce631f8f2e8e6f24340f981f9120d1cd670d90948e6333f416b472b9bf63b240bb8f5689d313c427480d08e4f02f4066821a8e3741a473f43f587ea2f8237fca530ba6306a37cca2b0ba6300a37bc33d210e1bce8348ea68de31b5c08346e58aa2197a371c4cb0db108ee11d845e8dbf08447bc46d98a02154c087c9b1021e12ca36bc0b91c391b56313864b0a021892369c6b300611b4602584668d9b014416d469d82761a72365c55b0d96135c23d84190a851b2e2ad8503084e150c20d84828d9315cc0f084b28d8f12a487c84ac8d8b13ac06846b3900a135a358c6eb084206c234bca0b0d2d1abe0f380d08d5b0b8c374817c8d4f42c476b469f8c92051234ec13300610cb61098391065a080a34cc3451e451a5e7138a08844f04341134695821a0e12349c6e31da11a461dd80d0871f09441c7468d8cc6362c72346818426442a2dcc427067515de1ce858485bf054c5b040d782a62c046008bc101ae2fcc6a4898681af054c5e08b0117f2300416f8a9b0aee189c2ab85cf0b922f945ff84ed01ae31c22bbc97f0d02173c0f485c117c90b7e0a98bf90cce173c2e485d117ca2ffc2bb8a1682a7054c5708b6305be420c3c0866f0eee40245ad85b916b217444f7907b0af60ea433ec1e907d516e62ab86270cd217444f783a30b71105e10885c085bf054c5708b6312b2420c3c0866f0ef21d2c19387030cd22d6c5a9814314e617444f7841716b20b7c5a8804716ae19c683e91170af5105e3348c99118e049c741851b16ae105c85b8b508cb70e8c869465387423f6a2e0c6670ca5054e0a985c10cb61e2c4c48bc30f762fd232dc5c102a61e2c3338bfb178633440f485cf17ce194e27686078ab2163a2f0c9851776327c47345c182a61e2c58145b9a1a60fca2dbc5570c92342a2c2c66b1a2d))) (q (q (ReplayFast.packedGroup 6 0x944125824d073213341e98cd7151e0c641fb8f4b027e009429383c10dad0c66730823502da0c6485f44cd883a108c1fd82c70b2e3ae20b6c2351cc2081c1d0866900d62a4c197881f072e05b40978d25108a149c1b78d55058e1f7436e42f38c5619a432483a10c52347c1f4862103b20e6417983c684573f641158dfa85df139422f809106dd08d61d084cd046a39841cb904306c108d61d082ef099a08d43158669072e0cbc2f0471b80b21d52373cded1f1211247c3458d80b2108a266c2ef074213341408ffd18dd13361cb84cc87ef0fdc47344cd85de093415f832f1cc219a41d0862907d207641cc8251074219a41f482ef03b20afc6aa9049060a335c26685bb078d13362ea83a9027e42740168423151e35048ce9059099a414c806848717c90e662c686e685df0e641d082ef050a0d840c58c6e85df0e6433483a1065e0bbc3158d1f067e1782177c24d05ee398440f8669074201ac12680a104da2a4c103832f073205bc38d82ef19ae2a3c211841d08da4622177c32f07920bba38dc39902de0f2438d473b9efa11247bf416da11a05b238dc5ed05dd169e2d38f54862f37bc7cf84491f4901d606f831723d601d2385ccd7081505b60b68198859b12c416646f5805a007409f46978eb20d82340c0bb0196085a33dc3a111260cf42a846758896111c77e45e1a2320fa22d7ccd3010204ec1b043c18cd61a02008c0110b5e0f046fc45d790a20dca2e3c69d06b514c62988fd28b8b171c39d430d9206311c0fa89a485df3f8c6fd8fb91f2e397c17780df061a1d922d7cd65088a37d22d6c0cf22ad169e2258f508aa30d641ad8057205d14c66fd84471fb10d4644d836085f7156433384ed0efa07bc8a742bb83de46ca0cfcbad16b62e243fb8ba6825b11b425b406580ca067c596812d15fe173c5838b3721061e0c33b866709da17040f483d11b16096a096c065033e2ca44a9812d15fd070657b8dd3129619040958779064e2bdc8498af8833f01940cf82a50b9217040f4806515fa2cc46ab80c6833f01942e48afd164e191c3c0866f1b7e25420bdc2bb07a1019603282fb02f505362e889fa80cb0534032819f05f60d4417d8b4a80cb0bec5a580650fde0cdc319909b12ce04ac5c040658c66190c3bc87ef066e426c0908cc112ce019422a84f70a6101963f783370c66190c3bb870b00ca1de434d82ad05be07045d04531a3ae16745d442fb85f618cc29886430f0619dc2a885c103d20f3c2e48d568aa314c42e48d5719a2151e4b181f9173914de2ad894289b313fc0ff43ab811e022c45c82d686e3104c1b8435f80022b6c195c3bf00150c2e2d3819c85ff170484e88fc833f0e6c0cf861d192d0bee2e48594838307041d5419f8c520e940e4824d064a325c86e813505b6067c05142a58b92369a12ac64b0aa20bea0cfc0bb0656183c169414d833e095459687d1033e095457f88c10c8e1e04337814d0002254c868830b054a18a46df8b2921ba3702152c255033e23040a680010fde04941528cae84ab067c41a85c9117e2544598853721a1067e0cf825505fe0d7c31986410f0619dc3bb90091446199c276868d17690d7e0cf82ff06a318cc32087810cde259c6df8ba085ff1a5c12ac633033e19043c186770eee40240a6800104aa0bfc314824d06a20d7c33384d921ba13b4346902889b318cc32087830cee332426c85cf186e243c0f9854689b323bc42f8c20875b1c6c09f435f849a0004319889517d231044e28919024e20da1a8c2ff049a09540a68001064a3414319819f0f4222541d6824706a20d7c0908be9106e27121d6c633033e095417f87a1112a19043c186771a5235d217fc14d000218cc0cf86410ef21c0c3f78c17054b08fc26c42558c66067c3208779064e23744bc8bd904aa2f34093851b082a2efa12ac19f11ba18cc32087790e0625e468787ef0f4220245e8419f85fe0a9412685c90a62053400083ad033e151c0f982548a8f401c3c186770c6620dc69481271225067e4dc819f137d14c631985c90c821ddc8048bd71b022f7226cc39f048d0eb61d685c916f90eb629882ff0a8e172431986410f0619dc3c0866f049a0e941568629064a091c3d082db051a08643da83f10bc22fa41e88d3905c60eb42ca86ef1bce21f443d8c5f226e13642bf45958b962db22a3c5c90f4218cc3208975109a1e0433787790d3609341d28bcf0f6a2eec7558bc5064a091c16d835101261edc1af4531854a24b4152814d0d2e17242f08d450c6619043bb870b0ef21c0c19b907300ca048463e85cd12561f9c1d58a44854b053431986410ef21c0c1cf85c914fe000460b823f048f0c94152414d829a091c2988b1111822c6c33d89528a63091c5c5814d048e14c413786410ef20c9c2a388e90fae243a2a3c14d048e14c413786410ef20c9c69189668a6309bc32087770e8a309c5f58c3d109210c4298424784de19043bc8247029a0c9c2a385c9117e2c6469189508b27115c14745478b922c3a123c2470b26401c3bc83270b92173449588a51a4628d2123c5470c52164c80382ad074a093419282db0d9e0afc2ca90dd0dde172410c87b5048d16563bc83270b92172c66388ed1a46302a2a3c14d073e172440243e387c6151c49b4593829a24b42c98629029a0ab41d2824d064a0b6c36782bf0f2e437437782190b92) (ReplayFast.packedGroup 6 0x19b43c08e6481530af41a08c38812b01a41268325202a0b6c216859280d3025402383bf01ea0b9c31480690ffe437427680a9108a192c005806508d21c548448cb907cd01a602383bf00d2355c7e54069808e035c07a8095062210741df85330ba201a47e440a986220b9c17986b50152211412583618b2e11d21accb85167e0ebc572431182720c42173c25119c102a6324836106b204d431186170c420b9a04ac095015203120b6c5bb08da009427340a9812a02a4128824b01ea05b417984750b2e210c273416d820a025605482510496025402380f50c520194324816d05e611d431086130b2e0d6c45984e7011e022c22f85ed095505b60238065015209441258095077e03d42998473083a192402380d704a2092c314847520661afc42284790aba1cb4142816c88e7165c27382f58faa1f92054c359067e188430b861d0c4603d41b08135025e02a417a80c48683104420a8c1885eb04d41738104857b104c20a8c048153011c1df806508ea0b9c27180a90a663e147318fe9057a124c2cf8a2085cf18a417982f4812b011c1df80f50272214c1ad824b06820b9c844809510aa068c082440b8346154c2d789b108e61a1204acca701290b9e07a813910a6092c023806506b6188430b861d0c4618a4173875505e90da62e88a5c84cf07d40f98bd282ff24442e888a682d3187c819842681fb242c0fc88de81eb05a4133807b01ea0a1434b40f582d2099c07e80f5017a011c1e286cf059a2b6a0b4c169008e02fc05a821506d23e9c3d64169808e05a41df817f1e9626ca0bfc35b068205fc39e416982d21bd42c6840b008e05a437a83bf01fa13ac76b85810c521cb2205c04701ae2a3c0b486f51d8d05fe0eb817e878f192c3724169808e03f43d080fd02d20c46188835a82d303f42ab80470c5204cc09d84df08f6102c21083f9078e05a42ab83bf203a035c63880650b4f422427acff11c0a11247f643c781fa155c09984df08f6102c0238629078e20f47d38c7100ca194a26fc623108d0f1e09980fd0aae011c31481b10816137c7d38c7100ca0f1a26fc5650e25102e20c85d6848f111c7a940fd808e086407e80b50182099c123903f018602fc2b8424786d2022c0468d510d1e33dc3d141699b6a1b6207ec0fd008e01941df8fcb1d02439207ec0fd049a091a079c0f305b504468228d430d7e033c11d40fd8222094407e8169008e08641df82851f4e09fc136862a82d3192431485510b86188c30b862109be05a435887da81fb044414280fc863317ac22e42a38b4e377a07ec1110496094418c8597008e086406b867b08ea1d5423780a90496165c23a840108de011c06b802d04a2109c20580bb06620a8c07e85ed05dd102e1df8fa70d1e102a23aceb908b9102e2cb840b02da11d427a467b8b2e00b40b280cb01720334151839709921afc27a8755151d18ae74480c9117916be016855306a311e44d841118c92011c10c862906c20d6408886230c2e18841df85af0eb20d4402582f501ae18ac42c843b1f4e1a3c7f48e05088e3fb2315c67b1ce116be1ac8361067e1a7431586210c2e188c32480470c520bd423a846f0c520d6431186210c2e192417a902501ae15c405c8359067e18a431186210c2e192417a87550b5e13d400847879e0e3a2450185cf14111ac620082f48ca7245c2e588f08c5711e436c45bb88da155413d8030878f229c2e988f0874340cc112439788de13221c4c5cf1845099e669808100960d82023c3971cc2011c1d09043050a0d820d9c7870a7901a620984151435011e1c48047072e01a41d083c70c5606cc2c2862921ba18fc19e82670aa238f2133c1b107fa1ac20d9c069078e18fc023866b04ce0f6c0d94267878e011c335839700d20e843148c9310ae18fc19e862b074215441338384878f0e841cb8047065e161433583ef041618a41cc83a1008e0e5c33583ef04160fa466283c6808f0e5c0558046859b193c325864900163c241664389865e10dc329404780d2011c19e87a70b7618ac1c48397074219a473081a120621e5a023c3890cd2011c730865303b216b42b8467b8eb200747634389865e01a41c4867b0c5609b4864467b874219a41cb83ef07d207641e385ad060a1b742fd4389874219a41cb83e907de076482380690cf618ac2dd87a7067a18fc3fa8797206205841bb8fd5071215c23cbc63f1c7919ee1d08669072e0fa41f781d90d020f1a0bfc17f1ee2059233ac67b1cd505b633a816d088e112c7f546759fce37fc2248fe482eb05d433a456d886a0f4a0bac17510da05c43cb417582e605d42b647979ace37222b6ce91088e3a4a0bac17702ea39cc2238e74888b00b421142bf9be63f1c2248fc2854f0a9c11e4069872e01a20b6ce01088a380a034c16d00d20e8415f85af01e2398215fc16d00d20e8415f86490cd239843298adb1f220764823856c8ee307641e3475590ce02441fd83188cf7112473342bf857e05b41d08653065e10dc56d46759b9e19d44348dd0857f05b473080690ca60e8433482bf0342411c36e832f233a0f4a2e3c05b0841133634082028633137c2e342e785ce120211ac55b095d05b61d08629046a19241cb816d0632347c1b086170c42012c8218e290ea90c66142816c85e70244237884482db0e5c11a8649074218a40b6867b065e398432982f303b2)) (q (ReplayFast.packedGroup 6 0x23c1bcc08b01220bbc2f684ac86d318fc19e876f18ee18a447c839b06d20de42f688f90c7e1974324837d012216f4112871b1b550de613184e508be0c4427885170222058c390410f819205740bf876f0cba195c19e81fd18ee011c087813b026618ac08882a10dde0dbc130823d06f2220c2f785ed070f0a3c65c84ac86f319b42fc8078821f03240ae817f0ede197419e81fd18ee011c31488f906d2043c1cd861309ca17b42c0849308e612c2087c65d021e184c1bc85bd0bda0df632e8649095a2604028874086f3447418882f589da15aa087c6f5223a144447c83690c9211d4272862508760de41be85ed0b020bfc258821919721db47d38e89151e235a064c17f03fa31dc19e8649021e032409d81330e220bd41b740c982fe043c31f815d0ede0cf40fe8c77008e18a447c86f506d20e6c1c384e10bda179413186f5220a321420790450dea107c06444e188be43dc188438791f20da47de865d05f243b42b385bd070d0e6e19e838523920e6a1c3c65d19ea098c1889105190a058c084821d0f0d0a8663b813302760dbc19e80470a0216bc34e8261047a0a841c3410f82fe07f463b810f026604ec023815d0c560dbc19e876f0cba1924270802f04c23f5430a8682870f44141c381e506fd13860bf81fd18ee043c099813b008e0574315836f0ede19740b48031192a11d218ac25b02ab289c37f410f82ba05fc3b7833d03fa31dc02388f90dea0da420f810f0032012c18a826302aa17b427291050cfe3c6a18aced1051e184c2f784e482ab0c446e6818a821f07f40bf8c77021e0552188c6572425043e0bf81fd18ee0cf40ae813f021a23e41b48047021e17b427286131e360e141319104821f05fc3b781fd18ee057409f810d0cae011c087837f02db079c069410f82fe07f463b815d027e044c3b7865d021e132c37a843f021a009420f88f906d23ef432b804704c6441478d84e50baa096c0b68561042a163c08480f11e0e2a3c50c416da17e1b5c1b58081062905760bf876f0cba07f463b8121067a19240238629071e04e409782010d2e10e427086f906de1bbc1888261047a0a8438a84d509d245c4276815d0a560dfc25786410752114c3bc83270f16203c0b647158e2a220c21189808e2b197432b86490bf61db429584b08df300a42118f428ddf0dbc18880308d2f0e3c324833d008e18a463990c9018209841b7822489c307f4314804702fe0cf463b876f0cba0e3c09c812f0402055223cce3b0aea10d439f4155824210e40aa436989c2148c77c836906fd08060ab836f04021854087847908ee00c4130823d054244141bf840f02ba0424147468585de023c1b790ad006119b62fd9067051d18ae05f80c12066059c78d45638f924232299cb97070d0e6e19e8381008e31dc8db839a88db11b42cd82f887cf044c39c4351849607ec1a88498840308041308ea904790e6e1c28369881e0a3a1a0c65d0ca208d42cd80310c4a14747a142559c76085211ac419149e08d48b88980849b1ecc33641fd871a05fa0d6c4ed1afd06960fe81f3136905fe0d2804702fe1bbc034908900ca19240d4839b0d1e199c12a87a10ac60d64093834110ed0696023853302ff1bbc02383bf00d20e6c31481ad02fe09341d2832505b61b3c1f390dd0349063e34b868482ff06b40bf836918d105fe0d6817f165e17444f4417f82fe063c0d6862b125e17444de417f80d20e6c0bf81ad831e01a41cd878b0df2230c59a8955035a427a389c5d112611be646a90d512d5063e0238b4d008e019432486ef0cce1be42b1818e8df3011c5a385d113d91bbe034804707361bbc84486470dca1a3c3c0866f214606a2377c6f90dde2e8a37cc6ef008e2d345db8af31a9225a2378c5cf178d1bbe034804707361bbc3c5836b1a711bbe3c58b4e8dcb2e945758b448db3173c2e88a1e8dab36d43e0426784ce16a40fe89b48d6335040e8469799f6307a342ccfb18c919d633a80f50ba2173c12e8a1c8ceb03d412e86748cf713fc19d869d0d8519d68708c0c834f1ed42bf8905135e317c61981a718a105563218779064e055407a466d86de1b52180c301095116a646f826712f50c5604a886d0b52112c18a465386b2072441f90888c97134c2ba462b83e61ff207ec0fd112d185e2ad90d28baf3d847b5844b1bd1170e33a8dbc8b7717a42fd41118d7e044401783608b27268421889b88b031bd42c64069808e01a41df83a50a663f2a10ac1ef042a163a295c7410a5610722aecae3075e2cf2295c4230c260c42273c4710f2234cc37844df82d2119a25ac6d70101124e65c9067096111ce3b6828e848f377c1238f5088d3033c65443f58ba222a21a0c3271aae0d642e787c716d10cfe2cb8311a1be0e5a173c5c918b107260e48b8e857b0a1454741c99d162d020c5ca8f012905b661a8c290e9a30c20aac7c72126438460440f58df2173c2e88a1a8193004404aca1107e901a60348c970c3a18a406490dd0129035e80d82d2819301a40e4812101ea09344298c97067e185c311804705ce02540b68325202a035c15e80c90f360aac2b5828f0196060470f40c9a02a093419282db05ce325c19f861d0392011c1df816f0c520bcc14e8265051e1bbc0c581810ad614ac7dd8ff11fde3d6c7cc80c91dea039c1708089096a055215ec0471aae42241ac84150a36) (q (ReplayFast.packedGroup 6 0x164226860681a702a47e940cb845e1e32064c0bb06360bf43b482d7094a17ea060cc5d137a07e45ed409580aa354a02cc4bb2069000e082862902fe431419e80030182025402c824b04a203240ae817f067a0e341ad863f04da07f2064c6510cba1bcc37c82f680b305fc31f833d071a04143148c770ede0e6c328865d04c2098c06480cb075a1bd402c409582fe0304001838d218a0414087809506d10306060815702fd0306001817f071a431408286290c920304069835721ba077c0a240d38182000c082804702fe431419e838d0c521dbc32e80d3025e04d410086f90dde0dbc0178261047a0bd438a40d3800605fc06090c5020a44742b5858105fd03063248003020a05fc19e838d218a18a48468c770cba092c128852b0df21bbc08f84e70ad501a621888ea800705fc034818b0006034c3b7826d02fe1dbc125863f020a0cf41c680470702030433d40d3827604cc082853702fe18fc862833d071a18a432882bd046a009c0694003831604ec099810500d214dc0bf863f218a0cf41c680030c523484113418b85f201a60bf806902af43140c5406982fe4314082855b067a0e3402382fb026604ec09c80690c56055c1b7802f0496098411e83730cae0c1c33685f904aa15aa183c5ed0b7e17bc1c342fb82fe0e3463b824b04a20d8202cc0591141032e065817e85f31b0c08242f78cba089401886ef19e20ffc85242a786123362135c26b054e0202179c0b501010a86135837e80d301a428087b3027216bc0998499054107f6034833d07360e141ab8550820b07f403490c50209089e1b782f281a701a40699067044d09562ab8254815302a41c542f38c923f54312826102d10bbe2a38b46833f187c2cb842108cd062e00180c4820b000c082413f89ca117c2cb847c815f09e40084003800643140bf40a181ba3a72001c00302fe0cf40fe8047031602bc09f80a1004e00a405f80c30b361a9c38840a18a6e156c31f833d0c52067c09d81330142419c8b88227005e106415e84af0ede34f42fc826d086e0e02113c0310932098411340a1833e04cc09d855b0c7e0cf402380d3005e106415e84b10ede028413682a79d760e02069c63f067a011c018837304c2195c1c080d30709067e0d182a6827f02bc0c5800302fe07f40cf82ef1a2a04fa177c6290c9e197437b413f8c7e0cf4314813f211a31dc15382ef0ca2094469e83fd214104fe37a88f90b0211b41f38cad00a204fa177c63f067a18a484682a70ca234f436342a78c52423463b86510de612620cfc0af02ba05fa057c18b033e156c0018047015e199c27687ff0a52069a057c18b02fe07f40cf8003015e0a9c3d9856a854f0cf4177813b026612d417982611da2184c125831d054d0bce09d85b90d390bbe1ae8562857b18a409d8133068102be0bf81fd033e062c00184390c821ddc80480af029a1fac5d48d8110fd02be09c8c770496423432b81a3071e0cf402384270932056405782ef09e20af2177c4091a820af60ea82850325069e0d38214844f17e414741a786621ac20cfc00305ee24b40d387790efe0c9c2ed82270872067c5d442278b9217443eb8a36834f190484f863106ca312a0a6c5c90299062e0018a2281a7058c069415da192098c06540f5860e02c2065c047220a31ca064c2f919e243b2001c0c902fe07f4001809584da03d2001c00301960324128824b02fe07f4023809502d2055c099856282af18ac37740958872000c06580c904a219240bf833d0c5214ac08f8095028b44742b5409583fa011c3148251067a1924295811f0496423432b865d0129047e276906505f5025637c86ef0c821e0433780950bda41942b54095843209b420484d522e21c740d385d1012a089c48f40958b6a047c8ca837e800703241258251000605fc0fe81450196192419e80470222062c179835702662b6c04a8315057a175470d853305dd000e0fe817f0192051400180f584a2092c324833d008e18a431f83a1070a0e042cb816101821262001c0cb03fa05fc064814504960944001815706ae011c1428111067a04fc2a880f5004a0dfc1c28ebb0a46184c23a84e508ee17b42878a8f1f4e0fda0abc0c9028a032c0bf827f022203d40fe908d0cba055c125825100060a140ae835081eb05548418779064e03d21a8c24b03fa423432e82510006011c1a8837109ca33741d4878b02a90dc66978cd50a461e241bf8e890a96089c4ba852506e225ba07ac0f50cea0254208841516d90bce846865d09bd032e0648251049605fc0fe837d019605fc06481fd03bf0944125804704da077c1ab812f05e61bbc23a80c119b9077e846865d0df21bbc0ac86991e3e0dfc3098ebb03be148c29384e4819705fc08780c904a2092c0fe80cb06fb04e41b0c1690ac5062e210897709c60d82087c33d008e31cc864815f0d2e098c097850b172a047a065c0c90496094400180cb06fa062a065c10f025e0324128824b0d0a0bbc66a80cb019e15d21becdcd08760d82087c0c904a2092c08780030222062e142815d8bda062a001d05b084a000c1b0414584da0322087c17f03fa0324128826d021e0bbc27286130d31043e0bf80c904a207f4846826d0cba092c0478cd50a46032c067837f02b20d442ba40c98c9205fc19e81fd0c5231dc3b7865d02ba0324087863f06d204ec0998235028a) (ReplayFast.packedGroup 6 0x28dc52a90610d561354707423383ee0cfc2ad80db07920d6c31983370ba224c47b1864319821c3c3bf859f0b3a090c09085d9065e08cc63d815314ae10fc51d84310d56113c7da82e500e905fe1b281f709da0bbc3f086690ab6036c2e081ef0426041c265831f02fe2cdc52d833704824304635436581b61c4c17780db0ba2349c518435b8ba227aa177c0db0ba22762157cab90fae2af20a6c5d10e1e279a06dc5c9055e036c0a690830eee40243348329063a2e820a6c0db02990a762ea8d5481b7000c06d41fd923a278c4ef867113c1036e17782af01b607dc33483a3063619240d08329055e420c3bb90090ef20c9c14e8cc10b3e0c740fe429da1061ddc804831d12c2349c58640db83ee19a41d1864903420ca484187772012036c18e8aae81b719a40fb86490746068418d832921061ddc8048779064e1d7406d831d04ea2a5a06dc3a315862a542c884150b42036c11f8ca31c520a746c1431b91fe182c16e42ef8ba219a415781f721061ddc80487790e0618b419782ef06360d6c6608337028641cc2ce91d7024213dc399831d14510d6e334831d13c50d5e23887c086370cbc33490830eee402418e89d085df0cbc33482af21061ddc804831d12510b760e58d8c855f07dc27681cb1aa9031e0fc80c683ef000c0fb4275882a09720aec20b02b908a644087b9164a1af42f282130a1d07de2e7831b016e08fc6608ae282b71c94401415588a6150205bc0b716da048e00180b70246056c0aa82ef173a06bc5c4415b816e2eb42e580b71752048c0fb8229016e258c5c4878b07620ecc05b882f0c5a190c3bb87450ef21d2c381869b04b617540ad86d5172613f42a0845308ba187c0df845482b702dc4158a7f02b60d940f981251b2a1efc0e2834f097e09d2114c123016e0d6c53f41238006048c05b85cb1751048e0fb82af016e0e5c1d6822905ba2eb400080b702aa18b484187790d362e741778db706120b6c04981c502460d5a1d6c0b702aa0eb45988c5f137e07e46ab8cd0875b02dc0aa90830f0619dc4b18b9d1aae41d21cbc2af02aa19240f58ada855f08a415780b71a4e2df2157c0b714fd08a605b896283ef055405b8b4683d700041d340bb8176354a05bc003016e0eb2091c1211f5233b464040b7816e173c0aa908312b61e043378b3d1b7e2daa05bc3ad0b9e02dc06cc5c916e102de2e783c712b617441cb85570c4e0d8c0aa82af167a31c400083f514ea2d9c84187790e06048c40b874b01b207dc0f586d516d2096c3c5900109fa0bc425e8f8d016d0366841877720121de4381869b0c5a031c3df83b106120fdc090834f038a090c06c822887ef199c2ab8c8b08aa120c30f8eed0f4a175422e43f5a1061e0435d87790e061a6c31681f321a21efc1d88a75024a0d3c0be81c50486037c11443c78006173c1e389910f1e2aaa1f3c12b069e167c28c43c78b9e256c8418779064e1c0c53a8b65199e11845a84397872e0eb62e78b74872f05542e7855d0f1506660cc8ac886cb29fc4678f6312c5066648289af1a1e2c9a0aac155175a05541b2819918220dbc1a8cd8904b613543d54199872e0d941a8839d03310d4684187772012360c3e9832f0cd20d940aa800306a20e4418e8905135e2b2447a8b26872f0d940aa90830ba61e04522866f1b76284a1c6c207052908ce1ce83f483331f4c2168d83065e1af45928351051e43a4119819882ab0e341cb81550b9e0eb41b28c15074638a40f48c1d19490eb61b2899106420e8c47988f516161f4c16983a187220d420aac155072f420c3bb90090b9e0e5a1cdc3a90f150e5e197866906ca0c745b5438d80060d94689800321061ddc2e790090cd20cbc18e8aa486d30ea40f48c9c853b0a743b8436586ca0da416e836505860da619783910cd622046c183a320461af41e0880b0776124476e852709d61ee2187c557010225c4025830e86cb0dbc6c1838d0baa375c2bb83a30c820d941d483eb0416084c0e343658ef21c0c001900d06ca0da42e4902915b6021c8398af4871b0cbc3dc81d109d60e341c7c1e708b50e362c383ea8717135c359847b12ee04f21c3c5010b5d0e1601687508703189c30b43338cd20cca1bec65d116d0cee2cb839684e3140c19d42318c9242c4066919d046209c486580aa86e70ca4398437187921cda1b7c2c305b90da60018d1286cb244c4df8ad31a1e2cc2074c39d01d10d8636c8b9c86bb111c6c8435b92c62df427c8b8886af233c4048b9c86a31af4592904701d612421a0c6270b6d0c763d28d3b1b110c6e2e78a74862b169487e89b6860f19a486942ff82e63b8a05dc0510175081627f820485f7155c431824a85f3199c0f4813b1569036e28d825d127a036c4474199830e066217bc3911649088e197822285eb1f046458dad07f611fa15ec5731a660baa155c6df0f8248ea14ac4ff0c7e057c70f423589fe31ec359823484a31a0482386dd0b75092e63e86eb09fe08d655687390279089e1c985848447084484c4201864200220fecb9104ba2dea0efceb51451062e2068f0c82ff19ac1e9858f03de0576109852682af08e43e18ef9040505168018764827708241078526826b131c0834133852a3ee202fc22311f6017a05dc0d721ce02ec155412f8cd60f1a08fc9e50ba62c12087c3fd019504162f68a8e816f18c405b40598976))))) (q (q (q (ReplayFast.packedGroup 6 0xdc2086c10d1f4d07f682b8100820b185417c41018caa1c32069cef31bf60d8c7a58ec9057204046794053865a0f8402983910cd60eec1dc832f07de1974836839680a70cb41dd83b907c20e4410983db01a20fd402986cf1ffa410c040804f00320d640b380b70b6a3afc069405387c20cb41dd83b9042603441fa84eb00a6134c3dc405387b60e4414783bb0772084c06884eb19aa014c0fe85570ab2355420e84d1020a100a0feccd501a213ac0fe8ca102b60044201cf0b13dd0fd619683bb07c2084c1fa432d8722320c1f0820b065a0e4420180810032059c13c837e88070f84105832f0cd60e44811832d07ea0dfc147816707ef00ac00c825287eb098c06884d309d635521f0c3910cd20cbc1f083bb05790f8685f8202879b020404b86d0878f2b4401841b983723c3c0dc88071d090f0e32e82d1095d089625b8031044a46d403340878136403404343af87460f6c176c7c50ed106a617682d680c7018c0d443ad801e0b5218fc63f063d019e1a28066872f0344275856c80a7014c69f41ab8356150a1b2c253100636621aec9bf15a604ac61d435b945e04ac497435989d2203425540dd9c4a037415b8eb2867f2ab42014331925e04944534193865e064c335832d0406149c7b7431f868a3cb209ac0bd08d604d411d42e985d241a40b3431b955a068a0faca49114e07d4497430981a2149c66f823a807f0d0c01f424b8006092a117c50105de1acc36b90bf01023e9a009c64906860984117823900250be630f86230d250bbe08a81e503ed08ce3998421090101b6000806d04650bae21d83e1095d0abe2cb803484f7199c27582ea83ef154c0fb41fd89d203444068106807f092401f41c79b1a429c42d86d703c2071a0fbc5011bc906de0db870483ab015c12940678a16019a0e4c55b10c5017603e805c8327082c3d8415982b200540ea819280bb027c09b841b00b906ae20c82c708de1c2a0d4c3c32179035604780d482ff051472f414385062c92084c35d1b35031e00180c681b710342d040c783ee036c0a18109018e05fc2ad81a915ea18cc3878cc1066e190c090859d0ef2475c5cd8c7b09fa2e3a0d4c0db21061e0433781ab039236fc0d441c9a1061de431681f701b62b7c3878cc1066e04842ce831f23ad06ae06d81c8818f1e4c3218777201229c453e8a850356385c06341c98dca1e2a0e0cdbf128d05fe0bf81c101b6072469381a983521e2a0e4c3590f1505fe542810902861e4c06d86430ef229c43bb90090f0219bc193815302fe36fc0d5c1a920f624ca0bfcabf04ea2aba084c0db03ee019423887c103ee036c0328109028606ac0368dd70c861ddc8048779064e05fa036c4710aaa09ec2b387cf03c20724256809d0a0e149c03641c98be201b427441ab81b6050c03281f71bae190c3bb90090ef20c9c084855504f608cc000817f82a605fc0d581c1867e007c38741ab82fe06ac35280db03821f5c57241c1962e0724063894c8357036c0e08cc10b3e194c3c5417f81b60abc53c87d706b22abc54480c71275050e0fb81430212036c3338dd709da190c0bf81f701b601946eb86430eee40243248667034200040a68153035622142ea87a503fa33045c784fd0f3d07f658e8b350b221aaa0efc43111c106ae6eb86430f0619dc3bb900903ee13b433380db15d22d0c3468b9a82ff1e0c33b8777201229c452f868d1509050e6eb81ab01b607dc032866709da04240a6864302fe1e0c33b87770e8a40243bc832702a6050c13a835916ee13f40ef83cd061217ec2ea87a5212230fa0efcbcb145a2bda0a1c6430f0619dc3bb90090ef21c0c06d814315d21a341778c308357036c0fb80650cce13b4084814d0c8605fc0a9866703ee036c03284ed0212192400090dd064a17ec2ea86430ef20c9c0a687ff035609d41ac900d170906ae321877720121de4381806502862ba43878663010e0be4809414397922bec0a1897282ff1e0c33b877720121de4193817f035609d454e8a610d1a2a1a0d5c7830cee1ddc8048ab915121a34532417f8f0619dc3bb9009158e29a43468a8a829b1ffc27686670ab211c41199065095a015404e82cf059217ec888852f0356149a084c0db02fe042432187810cde05342e88a4b126236fc507414d829a05fc08485d101b6190c3c1867703be1e04337877703ee07f43878cc1066e04842ce833083fb278c48e8dbf13b9077e4e3891b139236944e8414d829a036c0bf81090c861e0c33b87810cde1de43a583270ba20c6c0fe81df140a28a46d2892483bf077c4e58d271245077e0ef83af140d077e20a8275140e077c0638926863707dc06d80650aaa11c418d9065095a0154211859705b90c6e06d806503ee17d41d3831a82ff18b4319835a821305fc08443318a9e0c7e27b873282ff07dc06d80650cce0e9c1c04109821205362e889d91462349c498410981b607dc0328109039613b433382c70bf606b4204843f04e601e2084c0db03ee01940e587ff09da199c2ac85fb0662041c23585650211036e00185c901b62ed40bf8627029a07dc2ad83a3060d05fe18f817e867f25546938b14863f036c5c282ef9a4e25aa119c55508e223fc306860b129e36340f085e70a4e13a43a9417f81b62a120a6c1f706ca156c177817f0466174452389e70c663304321814d0b3a048463d832f02a6) (ReplayFast.packedGroup 6 0xd0c1a2803118fa1884016863f09fe138c1fc845d0a7a058c8c440df81be0b84828822e84cf099c32487110b2e1664001863f0002189c64082af02c20e14680803100aa435a1c2c6490756144a157c649055e1c42133c63f0006192438885990b2e0e14192800109fe189c68285431a0a192455684b90d9a04f207ec26701f90cfe00181410a3e08d216ac25f02ce0402160c33113ad0a4e241804f091d0956241804b02250876383866f10250856211805505b5074683989da834f1cb45474025804a25da068ca6b0256254202cc3a30cba000432b86511eea122402c833f0525016632b83a30432000406887ff00b103461d1865701a2086400081d101a217b432b8651034e19747ba845d0c3e0e2a0e8c7c104a903ae82180f105220202068c1a701d616fc160829f0812024410a82770cae19441d187890912086432e8f7504ca074444280d1071508561d182190912069c2df82c9042a0b0414781ad1b6a069c2df86570ca20e8c24482190cba3dd40d684070715085632e80f1079a025c28088fd080d03ae10e840907460c9416a865701d6197410a821888130e8c0d3878904320b147fe82830b0e09b411582df1cfa337427285d5081108761d1821c834f195c1d182190cba161c0d342ab8dbe48ec1558cc305e91096184856f0bad009601580250d960542208c08b0d9610b21cfc08b12820fd487341b7836e15ea1cdc003073d0bfe467843705fe233c217841103260e6a208c2ff065219a4212877720122354469831d03550bfe21287810cde231417f8411035510de2e8889c85ff233c21287772012235446985d1113a0bfc3d285d5110910be06388d2883f107c467442591aa420c469441f8006235446990830f0219bc3bc88ab0ba222740008889018e0bcc465862705fe156c2e488d105f60c1c0d58dbf118910466df88888227044c241438788e20f82072c6310c821e04337857b04b6447c2ef85dd01ca15e202cc789091213b42ac81db0aea123410a805908e21ac2126c13702620e1c25b824c87c718c42f1402d8a0200b2135c0f907c502ce31780b2809b0134135440b89a611e2064c305019106ce28481b2835b199c0d6402d805a102a153c2a70e850ece60089891a4e2fba14ec39120450a6e39d8dea8357000c5d18a7d12c206ac6938b7a83570ecc5ce829b1746031c5ac829d119a156c2e881ab18f6068c5c38395173e10fc6b641ab853a233409b8b9d1746031c41489f521522e843238779035600fc21341ab853a233441490a9174206fc32489f50766000c5ce8a7d05362e8c0638703069a0cd4388803f03550ece5ce800314fa0a6c5d180c7053a23344b0812b16f617444fa88290b922e841b3c03f0d950a765d28b59173a000c53e8ba3053a2d1432387830cee1e0435d877f0bb6174441288270c5a25841b38b9f024a43441e8817d07660ec406f91370bba10bc7fc429d973a0a742e889f4853b2e745d180c707220a6c33488290e32408c5d281d907520ee4274829d2019048e24281228737172446842ff8b9e232217bc003115505de1cd82f682e305dc6f181711ba105de0bb82fe881f270c4d68459131d0d5620887ae8377192c91d85fa816718d431d8c4e80d301a405981bb06a910265b082b30eee40243d28b6281db03b46e1440384e21b4a1fac56906350fbe04d8ec88647468478d416783b23eda08cc32302ce046424043e98ab202da196c62f06590f8e2c38eac87c31b242b5416b8006014c0b54113828204f4089847a87b7000c09e43d7a1f60fa21e0c3e311c905160b9814485df0bbc6e542318c3a1844100800921620efc118828923790a9e0fc86770ce60f441538872876b156c011439787221c621b8c5d50879026e45880c701350d6e84480c71aad0cb631e86351671037626286ae81430374050430d80363e82184cf671bd211247b54223806212dc7374193865e088c0c983bb07720e4418483a304520f0436243098722088c0c983bb077219ac18483c109e6084c32e858e8447000c0138017065e344412987ff016e210a0c9c19304460e440018053011e009404880bf02ce3c6c264419387220cb41868192865b0e440af821111c6066a186c003004e0e443359023002e094c012824b0f5204f435a8ea1016e1bf217cc35b13ad0bce193870307cd0bbe3f68ed285bb005c17942b98b0e1b72159c643210618bc5fe423381d633f2117c2e10f39025602d809483e317ac32f41d7873a1c620dec43b088239b425441b98d8624820dac4970cbd06967b08f67088e37a20a8c019088904562138480820b1a2c0dc84491b3d034606880b103b242f207fcf4b03ae059c00c802d023208cc21140d3867e10fa059cdd91e4e112479240699cb236e42248e5c806f01a40698d79020a014c01b403d85c20aca01bcf97043200dc0a082191eae1ed401e838b0aa615aa01ec14104323d5c872855b0d6603fc2e48613112a0b742b540379eae3b2401b86cf05160a1472f8fb91dee00f40de86da806f3b247ab83631bf600dc3439113036a02cc7798115076a3ca207fcaad027a12dc34a40d380d209e4139826d00a63e047dc8dfb06c6086487280b71eae447c06981410ab615ac17781f1045e3bcc07f815081a73d5c7dc8dfb1d92034c08a83771e523a241eb406980a632847ec82191eae16a418681a500d2)) (q (ReplayFast.packedGroup 6 0x1a04188919f0571015e197805b00ae38c412f837d00cb413411a805280b7189c0a0405787aa0764055832f07ba19a41cc81410bf635040fe404f81560f72015c00d065e19a40b782990e32080c015830d03aa0a3c0c38fa6805702ac0b78d5103c600ac1bb837506f60a3c17482970a6a032a015c1e302ca00ac00c86a904ad0036197816f050a1b3c3e9805700b601ec6378101040619e400680b712d2013c03289fc801b0034027d0b50f0900363678095001a013c25680fb07f6367204ac6cf05ba12c480c801b05260fba03dc05b04f23e5c0b786cf050a0cbc078809701020074822807b20b212c42f68e5f1f023f647dc805f1fc501ee142816f0d9e1f4c078808100360aa404b904300ae0b7c19780b712d201944eb8a2514a20cc42098ec280cb02840928a8280b705bc02b8285017a025c03280cf019a1b3c16e832f06b219a47db84eb19be016a032c32f0b5a080a02bc32f00ae01ec03284d3019a0cbc04a8203042e13ac1e94095865e19a406782dd01ba17ea032c2850d9e1f4c197805700360aa403d82dd04f2019404a80bb87721a4204ac20301ea0dfa032c32f00ae013c00e86cf050a19a42f68b6f19c6016e24380b716e5015e16e9019010202e405e80f10406467427d40559b6211c47e6404d836200042ab86270abe31c455980c08043008402a8db3018200d4010804d00aa016c232904304320634115805680ab00840269043006a06c439a8219031a0154063882316b501566a3838916121bc406b87fc809b013402a8001064a3d7a026c021006a00043138f57009a147c04a80650175030601a835e817731c40c74065800231c40324095804236c41ff8db30a3e00d400086270182019418c90d2809b3d5c01080350362025405d804d0183030406bc5cf131e2f1c0fc8c12809b13fc23d864f1b5a04e401a80010c4e019405b804d07560a142a1819b0a6214ec1a340bb96b6031c5f9898703f22f0202bcb5b0b9e015a02dc3f91b61015e5ad80c717c9008663e8055006a000401081e503b6015c0cb80951ead015e1cd88710329008663e8c8b20963ab427f84d71902126c392897700aa00d400090ab043615c48c484cf00421c8422e80651aa60a0c02b4021991631f42b884cf006a11a48c4904b043632044bb90ab1d5a13fc26b849b00aa1d9c010842100b6013c05b85a705bd00861ff845d00ca015c0c48021130e2c045e08c011a922fca010c0650612041401080c080af130c2078987131e26d426d8fdc80ab01548738057036236b48254057806a439c1e280bd00023c2456d86d520950156216808b006a02ec1cd8c8100ae009439284a300aa0f1401883f905be13d414180b7211102ee63e842d006a02ec1858c80817710b410c80bb012a0b7c151824701de1cba05dc219085a022c4bb872509460154490803101720f141fc81651aa2231c34784f4812b03f406387b480af06e4640405186520bb435e404d805e166414f80e2808b4674100403580ae00d4028802d0c7e13fc3138095009a1c44065810f080a06c405d800322060a1410c82ad04da09fc7cb8639048e3d446ef8e8d1e92011437440bb850600d2026c63f05060134055409580ae011c17d80950c9a0e441cb829d02ce02aa04ac057006a0144016863f09fe189c388810f220600d4016800109fe119c4378655072e0e44190823307ad015e0288fa9099e189c43190450c9e353201ac09500ae00d40af80510c7e000427f8627190211ec09b864f1a02035c0d982390a85025607b803480af072401ac00100a200d401684ff064a0b4c16d86cf00ae193c055846707222b2c00582370461015e31f84ff0c4e1c4411c859b003a0ff40d184670146195407780ec806b015c02880950e2200d4028809500ae18fc31381b2812b015c04a84ff0c9e11ea04ac63f09fe33ba02bc33f005a36b402b81630ab621e202bc16107b5014604a8051068600b4000811b00ae057c26c839510ae104405d811504fa06a202bc11b067a0d141a1802d027a0d4c02b8163816e063a08dcc81012b0d1404a834309c6188431f811b032202541a1834502c6022c01884192096028a0c8c09506860d140b1808b00620fe47d48419067a1eea0b1c33d05f60d0c01680011aa60cf41a281630c3a18fc27f86270756003c19283f905ae14f47fa836d050a1d8c11583bc82c7000427f855b0806354c81e8d04812b0d0c016800101290146016834300a2058c02bc00109fe027c14880571aa5058e00e8017000202541028c8106a602ea028c61d0002189c0288c930322058c30e800100a20684016848b0e4e183c24682ec832318740008051034200b41c88f91071a1a0430783af2045058e827861d00023434028c5890002014425b8d0507ca329a028c6690caa0d0c0148191043100b6001826706860d14016805102c6024401884011f5204f20b1c00304ce18841a18345005a014427f84c9011e00c40b183f91e2604f20b1c2670c421324047845d005a18fc0d88163049a168c150839504da3a52150c16304ce1884264808f00a20d0c1a280310c7e00b412681b100060004825839f1531058e0018267068a00b4028813c822b0a041504051805a014408a402d805a058c02a8c8081c7139407184c882c700b408ac00121ad03ce36780f3010100b613386212066099c1a1811504ce) (ReplayFast.packedGroup 6 0xe40418a330f1606bc1d481e91f3501fe03f89f3010717445c9407f807601fc01c808517320e8c01a8881010608fc334832921a602dc3cc87d3094e127c25283010bca0e4405d8e3080ff000c01c8b99158217444e786470eee40245cd862d0722003403f88aa810b000c04287ef0b922b02042c039010a00d40434085973202142e48b92812b0a542b54043a022115201cc0950072010c4d68b2318aa30bc19b8057082a1f2a021c039012a031c58f89a918560cdc02140398072031c5c9403998aa290c17383a30cd20e0401c409580062b140638ac080eb07341d3405b80b60d8c0638b4680b7087c1b180c7175900ee01d828d1af1012617080488077323402d862701a200ec6b58d91083a1bb41fc8723090a32c42c6884f19d6332c0658d348077016c6b580d10d7e034402b844b1b52328429c8ceb0bda36bc172803b0c4e18a404a83c91d8e01d40b7817316ba332a04ac0d100ae112c6d485ed1b5e368c25e8ca10a7233ac1728d79050634d404a84651a39034602b862701a2107408440d180ae04246cd862702a2015c22486590c1218346d484c509da12541f0853d13620772065c2b7028903060688b0e81230b94024405b851235e202bc05707e62d6a02bcb6102a6015c060809100b62d6c2e78b5109da0b2c333886103962d8202dcb5b0b9e27bc4ac81ab16c2191c3c0866f1b7e2d8432387790006212c54382f3167e00d45aa805b177902465b08057143226245ad86470ef2000c54e82f317de03045e1885d0f0219bc2e78be70196199c04884ed118e03367bc813b1109032e6df8bf48183000c5ad86490cd20b2c1d180c10b9e2a741d981a117cd030616583a316c22d6c0c986690c8e1de400186490b9e030453e898317be0bcc0d08b7a81832d8416580c116aa1d6c1d4867d035d03065b0862d0596191c3bb9009005a01fc001814107820e44764407f87262c941d4866480db157c036403380fe00ca05fccc1023d02d65d58241150501ee68d807b050e393a058ce331921029e42782148143233c5768d0f12c5026e06380b7047e33041528b2c8133411c22681430fa5018632387810cde1de4381806114fa0704548405b80b6039204bc05b226d025602d86c081232d8c1f98091012a090c12082b30f0619dc3c086bb0eee40240c980970c5a02dc04c88850baa198204cca01124604940f990d10d5a0f4204bc23f0123025415980910ef102560018a72812305bc08586a0811b106c2134089817a42cc1664087948228fc2e68c52808704ac02140859356349c616408392be2de4095834f18ae468a03dcd1b05620ad47bb40698bba096a032c1ed0af5016e420805b0ef201ea02dc083010e0194416805b011a0254156855b00d221043bf85d9018e0d8c016881d0c6202142068815106206f42188fff0132186c26a832500e2037c15f408580d2156c3a58703010a022445d8dc7012102563a587030eba01a404280890696180c302882d0b42103445d80918a8a2082046c8170b9e20b202dc05b1035021e00187f880b7000c02d4083908201ee84f883080cb0194416405b8ff21a6c042808300b501a641685c9107101962e887de80b7070c3e640578ba22d6a028c00314f9013e84187810cde36ec015c7770e8a096c3c582f111c20f8c751842b08c5004e6a18174801b0cbc00680130326013c27584ed09e600ac59286bd09220dca027cffb0cd217ec0ae8203216a10d2015c00d0026064c16f816f065e19a42f684eb09da13cc015828504d6020400d80b70f0a029c1018523027e0c3c04d80a1139900ae197800d002604442f684eb09da00ac147815b0a6100ae0c9845709ca166484b82b90405004e009816f001a00ac02786691af2196c088832f00ca015c028808d004e005c045809105ba094c02d406587721332028c02b001a05bc02786691af2196c029823500a1016e11d85ed16c201a414d892f128a09044de4057809e19a46bc865b00ca0142009c16f001a00ac02786691af2196c0288065005605bc02b801300a60b74395401380ae05bc006802b009e19a46bc865b00a2192431f84ff02ae004c1b280b70522016c1bc86ee80b7058418f82791aa1015e0b7800d0056013c3348d790cb6014419790470d02015c31f84ff03b6004c10b844d06ca02d407c80b70bf60a440d187950b7a089202bc16f00a60b7404a40518282221c764404f8c920cbc334865d0cb2040412f9047075207641cc85fb0baa013c0a080871d91013e2a98570805705bc197802b009e097c85a81fc809f05bc00682df00560cbc0288d790cd2196c08880571ff6135c1c5804f061a0434201405782de13fc70c85310a3a3d2a028c2d500a2025c12a405181e242d4101402b82820fba006c05702de0034015805100b601ec04a8051065e19a43618250812b05bc02980ff017e04647a5407b80b605bc006802b00a2015c0b782fb01fe09a202dc16f001a00ac0288ec902de22ba02bc16f001a00ac02880570c4e026c65f405785be3fec0b7800d0056014402b820b1e9602ac0b5816518fa41a4285811702a2189429d853080af3fec0b7800d005601441978669208e1a047a580b104a217a419940518156015c02d83d500a1013e027805a80a30cbc334830d0282178476e81a100a2075202dc32f0cd238c4592830d03aa0a3c13280cf0606))) (q (q (ReplayFast.packedGroup 6 0x143bb87450e0617245c0802d02420d343029091175d00b664580d7018e191c00f802d006a00e402b84850b922e2c0158bb480471c7c2ad804b00460e5423d82790b69008e18d8022805b191c3bc832700ae00e413a801f0b922e02011c0f30d9e1974656401f81ae031c3238779000a00b411f86a1024235bc206803f049e008c1928057082a1c0c32483490eee4024156834b0bfe01b44ae801f00c202ec0328b7b0caa0c72030c23f07460f0c16882c508e223f403040659032191c3c186770f0219bc05d80e116f62cfc6db81f920ea01a403282e301ee15fa011c55b1e86008a036cb7f10660ed2027c7ff09da199c066402d80da192402b80050692031c06b832501aa00b41ca804f09da199c05d814d110a01bc0f58cd70276027c1648f790676102c21180ae809f031c01680d700da001402780d304f2031c002806d01ae0c9401686470efe176402780d300e2015c1ca8363055a3e5c7dc8f8105c208bc863859f0df61144073831281a70e5432387810cde034c09080ed0339034e0d585fd12ba36fc59f404f864a03541b3402d809e035c19280d500da19240028349018e034c0168035006d034e19280d2809f01b406b8325051a013c069c55909da199c0a680cf00dd013e06380d7064a01b42d88057000a0d2432387810cde00b41ab80350ab600e4069804f00de13542bc81aa80df0b6c32b8182809f156c10c809f0226128c18481ab06d6013c446406d8c92035c06383a301a2220419487d301c2360c3cc84a500da0e82030c0390692191c3bb90090ef21d2c38180610f4a0d2c2ea860502aa117a036c3d30e12149a033c28d07d900b60028349005a015602a82fe805b00143238779090a1a8417f85fd167e01bc4ae4005800600140728003018e191c3c0866f01ae00fc3fd802d08e205340368a7d00ce027c70986e080cf04b40fd885b038e152c8458613064500b60a480d7018e000c07287fb01f600044458649017600b401f810104b61e2c2ea83a9058e18fc01884b700ce058488d83828203191c3bc8039064e01845c2859f04b903ee00186470eee1d1402b8a8500722a040ef8a7881cb031c06b83a3064234141c880030cd238c400683bb07720bdc274806b1aaa149c00240d781ae031c32385c901f2174407d832f000619a43bb900902020c7407241018586040406b8669018e191c2e480f90ba203ec0018391001a0cbc3bb9009063a228a080c0d7018e19a42e485d101f60cbc07fc70903920af207dc19313f503e62e889fe81ef137404b40d78c8e035c2e889ed0206247a06bc1ab00060e9c16185590b92174405089fa80df191c3c186770ef21a6c86881f301ae0f42008c4b119720042031c03301da08441ca820f0412057c31f80630a7a133c07b8e9504c601ba07bc2110412160c2c4800303d642c402d40f58f3202da076c6470f0219bc0f4857b035503962e886470ef20c9c3818a7d16f60f9c49440e385060032070c66900b5037e361802081b708fc15340d787960382068c5590135033e15d858e807700ec0d340cb807607c2060c03b036902fe01d8306817700ec86e40a1807631c204dc03b1a15021e01d900e810700ec396405b8076197a02ac14f12ba04a449a4045828e07da021cabb024a2692019c0c70066016c5764033818e20443bc8083018e00cc38180a08067011404380330a02010c2af8c8b0ac209c46d680550555010e04380330a0201142aa80c70086026c05d8a530b9a319c1c380cf026902ee04d826f0356096c1b890628137031c04380330a0201142aa8043010631ec26c812108321c3c02a875e8067011c0638083013618cc8d180331979026e02380c701062c3c06085fc810f031c041809b017635840438d8906e2096a05dc4170089026e0228417008a156c041809b18f60484063870f15d9026e063808304de2bb401c80570e1e19143bc87770f021d2c3a2866f171213f42968593010b06dc0d54045816e08fc0638043017e020a021c08300ae010c02280b7047e031c04280b7047e031c84187790e06305c5938b0509b63622022c0c70086020c02380450136420c1a887790e06066204dcb31137e23d448940458086020c063839d008a358431680870d7a0da45924087818e2c9c4d787bd16f501161ce803b0ab60e8c3348b2521a606842d68044810b330459840438cd60e8c04180c7008e021459883370c66330484d823f02420d7402180b6810b021433583a30106031c023809b2022021c841870f0ef21c0c09084550065021e0638aec810b00ec33583a30106031c02b834121a604bc2ac83e9007208fc042862d010e26546fe898a810f00ec33583a321a60fa411f83410106031c6728cc1161d02164df8c3b06aa306a041c047018e29fa01cc039173101fe20a8056807300e4042895f1726191c04187788073000c03f8b930c8e1de401c80b7047e2a8c026c7030eba1a841a581210c06036c1344039972600e432385d10f0619dc03f855713e62d0c33384ed009a3de40f781e9164206ea03ac5c1027601d2042c00314f5020e1798b7880ff00e45a181ab1732191c3c0866f1b7e257a01cc07f0072020c51e85d118a100e60418d7d010600e40c98d8681072e645cd8177007101fe03f8b990c8e1e043378b9b0f16096c1d485d507d61ee40f484d50af901fe03f8b991736) (ReplayFast.packedGroup 6 0x88c3ff8ca6802b013400b80b70ab6007c03180070036106c69f82eb00660e5402b8015051e17e41154015809a005c05b8033003e156c03180070036106c69f84190c8e1dfc2ec8057000a0984139803f0a861d3c0468031007600542a687948037013400b80b70ab6006c0de8033072a14c402b401b802e02dc026855b000e32e403e82eb0035008e0268017016e00cc1ca80570ab6001c79e8863037a3d4c0118011048e17b42fc8cb904f23d647a48e3700be3e5a011c0171e7a015c091800700461ae465c8279051600aa011c0171e7a048c00385ed0bf202947ac8f49012238da00fc027000a007c3da821900463d5a015ce371e9201247cb4023809a005c05b80030636156c01187750046009c00f8219000a1ed402b828d0349008e013801f043200143da8017016e015c01184950d7e0a341844023809a005c05b8027003e086400287b500ae156c0038003051a0fc41d38083020e02f4212401f802e02dc0268007004e000c00f81ad004608dc3a44023809a005c05b80030636009c00f81ad09a6001c8868748803f013400b80b7006601b427680570ab6001c00f877d0876004200fc01f009a005c05b841b09da199c0038027000632e40408089074e021a00fc04d002e02dc019806d00060c6c21f805300ad005e00b80330006013417d8007052e10fc142828300ae08ac29884ed0b8d005e019823f04da015c00289630c8e1de43c18677002e1c0c0028007009a008c1a581250c0a0cd4016802b06c2316c48281c9003e3112016c007000a2934452801f1c2228d2015c1250c8e1e043378027009a00142e98dbf178a2f5c46d81c9003e2d02011c027000a000c3bd805100ee2b3a00bc7030d36009c002800700060d3c49f8a8d13a61dec028817b10e5001e02680070daa001c05b804d0c8e1de4381824f049208fc001802d02d2008c2ab8017033e04841a78060804701343238027000a001c01c87810cde015c01081ab1b7600ac60d40178c92001c0268adb009602c42644007809a00cc01a8007002e008c02b855b007a0a140de805389da08aa01ec283000d008e00280270f6a08641418f56802f01340038249000a20bc3654007809a156c029903b006600d42428005000e024c1758023002e0e543658f81044200de1458132804700cc1b1805704561b9c13b8289062e00f415f4017809a156c029903b002e008c01980350006020407980f10ca2163c1468036800f014c00b804d0c8e1dfc2ec80570ab6000c003806502261034227842900ba170c1468e5e80bb1b3c02e4065800e0134019801704e2156c029903b096e008c00183950d9635ec72f8dfb04c206841648d4b047a1ccc38f8f92800f01342ad80532076008c019803500e2001c0d08065059e01741ca81cf0d95019602b82eb0b850176026855b00a6008c019803500ae009c00280cf0f6a08640de830880a713b426a8647000a014c3c0866f004e1ed42bf81aa80a7005c0268271006600d4290801b0946103426a86470efe176402b8485055a05bc1ca817f08a1006e026827100ae00cc2ad80031e8607fc24181130c2a14141ca8223030214c200bc04d04e2008c019803500ae156c0138003000a006c00b801900ba106c04f86b304aa12c4257848305d602b426080c100b214c40d2827705121ed41d684ef0eae0e3c122403f9e86219481d818b10e9008e02680230836195c07a8e9f0c9a00cc01a855b037a00fc04083950d96098404185eb00f100fe026855b006600d40de8057007e0e54041822a807f01342ad8033006a06f402b8027000a020c56d87b504320c2201dc395004e0a3c13081590061008e32b8e9f0066008c01f804d03fe222c2134023809a156c3268657006600d40de8057000636b424180230075011628080388057191c02b80050056302a013c06900720134280805300660e440018669065e0034013804510b6078415e81c9083d01160198065004e000c1c8800d065e19a4029804d000a03fc3f14027800600cc1c8800d065e009c0298065009a02dc511889f052e0fdc6d0870919161a7c0224069800600cc1c8800d065e19a429f80530c8e1ddc804804d00d21c2404a4069800a241418e8912804f00cc1c8806500060014013808f002e022c12987e9065e01ea029c033032601342ab866b000601a436f81ef00da01bc17a85750186014a037c033009a01a436f806d00061ffc029406d84960132034c4ed00660e440c9836300ca013405b8315045a397c7d7826d04fe3e5c19c8fb880cb00cc032804d006a00145c48bad0eb60ea46514065800a20bc02680350006014a026c04d00ca0014693896280cb000c030c00514fd01360028b7c80970b1405b402b8eee40243bc874b005640042d987a4805b00142ca8ba8803f191c3bb8745212100162e780c7000a02dc11f86470ef217243c0866f0e96007c06b8035005a2cf43948039000629d44ad8b6716e21a841a08084805b00b40028b74805b00b432490830ef2007c00280d700962b6c1d280b714ea08fc026404b8356001484187810cde36fc4ad402d800a036200fc0570c8e1de4193875d000a000c05b823f08c2168400f86010a29007e6b78a9e800b012c2e4801f000a031c323877901ae00b401a82f3170100b62e4802d003e2e2a025c01f0b92259a016c6470ef20c9c02b87d7003e)) (q (ReplayFast.packedGroup 6 0x6b413d8ed7002e032a008c0010012004456d801780b21702008c6e31ae5003e2768667001a05b2003c003000a1744000800f0ab6003401986cb000e01d4050400f800e005c00080090022006c008800d00760bfc026806f03e60174000855b0026001431b80650b2213b400c86b70e2e1d840be8179079e0f442d5803902960ec400740198d361d2c0e28093095a114c8008026802f03e4002401380020024029802f00c90006000800a801f177404b400b80ee00b2000c0050b920054324800b0176015c0008065110a00940298591016600bc2ea807f20ba17142d5400b800a174401580050016014401281ab00fe000c025801f0086003c3d78f950002036a007c053006218dc0288025035607e464e801920fe0d6c00b804a8013015c005803d00ae000400480130042037c29b84d9083204c41d5800e8027002402b82490642000468286cb009100260248003001a001400485c9002a07ac36181210c92001401a80bb0356174400980228013002400680050042000468080df09b201042b440138ba2012c01d80371aee0132006c00500160152004c03d0026000c01e800b0012135400284ff001a01246aa805b051a00742e88062803b002c00e8d43008e377401f8f3e80b719a400583df008e06840758432801b003401ec003006a0e6c1ad83bf1ae207ac02d82190079016e05d87ba8013000c004403d80da3d3a004c03d0092002401a84d9092a0cac2ad81eb010500f6024855b0012001401e84d918f6125400584f10fc2172400a81bf08ba17cc29381e701d10106020807a807b0bfc0248009000a00d400584ed0ba2012c030803d009a08740e840419a020a7c0df82d9093a1322004c03500120d6c1df8ff080130104001839d1efe002402340418082002402bc00500ab1744015404780e200aa020c03507363f8201ac0030082156c01a836e8083001463d8035008e08d43b9815f1f5204dc1fc8395008244142e880330a19011e11a800518f618fc01a87730262057c7d4813707260fe42e880330445010e00f812b0049004e005836f001a0e44001800b035a1754032804b000a0cb402180130e0240242e88661006d004e009834c8087010c00180550aee0044034404380160dbc0908c7d0cd6105c02382ff0086016c00683df0702015a02dc41705fe04840d18c7d087e00341c8897d051a01940178170801b003417f4057802a000c00585cd00dd01261b78009004100fe2248056807301cc02b402f8862015a014c4b30071009e2388038803b00a4017400d8006003200cc12b20fd005e090812704b20bfa009c337004d002e33483291102002c00980d1233e005c880809d0869005e005801301a2002402383eb164a084402a814100cd004e005800900be107400983eb164a160c04d828d0885004e00583290cd2004c00b80b904260edc19486690bf60c1430c4017865219a400985fb0012107402f800b008e001444085c9002a0574293822903c615dc14682ff00aa05044008dc48027002c1d18881065213ac279876905fa12443a383290746002c279876909d6004c00480470aee0a3417f81411b25004e59284910d79002e023800b05fe00341c8800900ae0e8c194866900aa0504666805b00263b3c20e84a7014e0fe425087d305020bba009c04700aa0bfc02b8005082a01245bd803f002e41cc383866f2145002e33483a300d6152444084350f7208c406e80c900b500263948009006a15ac0048729008e0e8c19486690aae2b6c0508227001643ec36783910155002639480470746220419486690026155c56d80a10aee002c85a84350011002e0058ec519be0c6c76b401380fa0e8c334801303ae00643dc823100b606842d6858a8033004c33481d7040e0834440852700f1004e03e804700ae0e8c44083290cd20bfc00683d9010a0bf404087d30d9e00642fd8079017e0e042f290b50ed6074c05190e7003a004a00cc07d008e0bfc00680810fa61b3c1ec83a30cd217b4077823100b606843448e1b014600640b28d928103011c07182fe80fb0fac592807d073a1a0404040858506360a040cb2507d60e7404c407d83b60faa017c02f07e901ee2e4801480f300542e4800480ef173c002c0051755010e002804280e3001405a406f800a0b02036c00501f901a600282f880cb00145d84063800a07d2030c0050661017e00280a880bb00143f84053800a2e32028c00516990136002892e809700145414049800a2ada01fc005162500f60028a48807700145064037800a2972019c0050fe500c60028bb6805b00145b9402b800a27f2013c00515e500960028b82804700144f4401f800a25a200dc0051471005e002899a802b00145d94011800a17445d54007818a00160268017016e00cc2ad8007004e000c00f8395003602ac002828f0bee0e9c02d4005809a005c05b80110836106400d80150066007c1ca86470efe176402b855b000a09840e4803f0a860f1a008c04d002e02dc019801f0ab63d0c00882610d950046026801f002e02dc26c801b00660e5402b855b000e0a3c2fc81bd0021006e00f8007197200540268017016e00cc1ca8123000a170400d86cb04423e0401b8e5e8037007c00a8023004e00143ec884d03f221aa00ac04d002e02dc019801f072a156c01380630036106420d80152086061401284d70c2a) (q (ReplayFast.packedGroup 1 0x6ac3518dbe800f00340284005800201142ad80050b920054013811d0051000e0008003000e013c03c4003800e003c000855b0026000c18d8011064a) (ReplayFast.packedGroup 0 0x2c0008003003d0006000800900a5000e0038003000a004c27e80310c6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32265 : (runProg 6 (evenMask 217) (s32265,get4 s32265 0) p32265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s32265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4286,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z780,(R Z5235 u100 100),Z780,Z780⟩,⟨(R u65 Z1698 65),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2945 57),Z6849,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4696 u115 115),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1010 84),(R (R (R Z5335 u29 29) u93 93) u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1921,(R Z5992 u28 28),Z1921,Z1921⟩,⟨Z3333,Z7059,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),Z4872,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R (R Z5452 u100 100) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6268,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3563,(R (R Z7279 u44 44) u108 108),Z3563,Z3563⟩⟩,⟨⟨Z574,(R (R Z4994 u78 78) u100 100),Z574,Z574⟩,⟨Z1389,(R (R Z5547 u29 29) u93 93),Z1389,Z1389⟩,⟨(R u111 Z2482 111),Z6576,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3863,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4391 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R Z5262 u114 114),Z811,Z811⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5749 u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2962 121),Z6894,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4774,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1062,Z5364,Z1062,Z1062⟩,⟨Z1961,Z6060,Z1961,Z1961⟩,⟨Z3386,(R Z7085 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z440,(R Z4924 u78 78),Z440,Z440⟩,⟨(R u84 Z1219 84),Z5484,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2183 u108 108),Z6348,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3642,(R (R Z7349 u44 44) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z603,(R (R Z5023 u78 78) u114 114),Z603,Z603⟩,⟨(R u126 Z1539 126),(R (R Z5568 u29 29) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6656,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨(R Z3974 u78 78),Z7617,(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4415 u29 29) u93 93) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z882,Z5288,Z882,Z882⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5785 u127 127),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z6942 u44 44) u108 108),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4809,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1104,(R Z5391 u114 114),Z1104,Z1104⟩,⟨(R u71 Z2007 71),Z6136,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3443,(R Z7128 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4947 u78 78) u115 115),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z5512 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6420,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3713,(R (R Z7407 u44 44) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5047 u78 78) u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5596 u100 100) u124 124),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2766 u118 118),Z6733,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨(R Z4046 u127 127),Z7712,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4562,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R Z5315 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,(R (R Z5846 u115 115) u127 127),Z1893,Z1893⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7002,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4837 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z6204,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3498,(R Z7192 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z535,(R (R (R Z4972 u29 29) u78 78) u93 93),Z535,Z535⟩,⟨Z1340,(R (R (R (R Z5530 u29 29) u93 93) u100 100) u124 124),Z1340,Z1340⟩,⟨(R u111 Z2431 111),(R Z6496 u28 28),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3786,(R (R Z7464 u44 44) u108 108),Z3786,Z3786⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z5214,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1649,(R (R Z5657 u100 100) u114 114),Z1649,Z1649⟩,⟨(R Z2848 u56 56),Z6785,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4200 u29 29) u93 93),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R Z4200 u29 29) u93 93),(R (R Z4200 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4330,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z791,(R Z5241 u114 114),Z791,Z791⟩,⟨(R u65 Z1704 65),Z5717,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2949 121),(R (R Z6865 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4737 u29 29) u78 78) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5342,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1928,Z6008,Z1928,Z1928⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z404 1),Z4885,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1182,(R Z5462 u124 124),Z1182,Z1182⟩,⟨(R u121 Z2123 121),Z6296,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3570,(R Z7297 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z580,(R (R (R Z5001 u78 78) u100 100) u127 127),Z580,Z580⟩,⟨Z1393,(R (R (R Z5553 u29 29) u93 93) u114 114),Z1393,Z1393⟩,⟨(R u111 Z2490 111),Z6600,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3875,(R (R Z7557 u44 44) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4396 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z825 1),Z5270,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R Z5760 u127 127),Z1765,Z1765⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6910,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4783 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1074 u93 93),Z5369,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1971 u118 118),Z6074,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3415,Z7096,Z3415,Z3415⟩⟩,⟨⟨Z456,(R Z4930 u78 78),Z456,Z456⟩,⟨(R u120 Z1223 120),Z5490,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2188 u108 108),(R Z6364 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3651,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5030 u78 78) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1553,(R (R (R Z5573 u29 29) u93 93) u114 114),Z1553,Z1553⟩,⟨Z2633,(R (R Z6674 u44 44) u108 108),Z2633,Z2633⟩,⟨Z3988,(R Z7633 u28 28),Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4420 u29 29) u93 93) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),(R Z5296 u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,(R (R Z5802 u114 114) u115 115),Z1825,Z1825⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6967 u44 44) u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4815 u29 29) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1110,(R Z5397 u114 114),Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z6152,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3451,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z493,(R (R (R Z4952 u29 29) u78 78) u93 93),Z493,Z493⟩,⟨Z1288,(R (R (R Z5516 u29 29) u93 93) u115 115),Z1288,Z1288⟩,⟨(R u111 Z2325 111),(R (R Z6434 u44 44) u108 108),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3733,(R Z7434 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z707 7),Z5195,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5609,Z1606,Z1606⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6743,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨(R Z4062 u78 78),(R Z7733 u28 28),(R Z4062 u78 78),(R Z4062 u78 78)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4650 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),Z5319,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1898,(R (R (R Z5862 u114 114) u124 124) u127 127),Z1898,Z1898⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7023 u44 44) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4845 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R (R Z5423 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),Z6216,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3505,(R (R Z7211 u44 44) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z543,(R (R (R (R Z4977 u29 29) u78 78) u93 93) u124 124),Z543,Z543⟩,⟨(R Z1364 u28 28),(R (R Z5534 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2440 111),Z6516,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3823,(R (R Z7475 u44 44) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z758,(R Z5220 u124 124),Z758,Z758⟩,⟨Z1654,(R (R Z5666 u100 100) u114 114),Z1654,Z1654⟩,⟨(R (R Z2877 u115 115) u127 127),(R (R Z6789 u44 44) u108 108),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩,⟨(R Z4232 u114 114),(R (R Z7772 u44 44) u108 108),(R Z4232 u114 114),(R Z4232 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4372 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z803,(R Z5247 u100 100),Z803,Z803⟩,⟨Z1723,(R Z5732 u114 114),Z1723,Z1723⟩,⟨(R u121 Z2954 121),Z6884,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4745 u78 78) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z5351 u127 127),Z1023,Z1023⟩,⟨(R u54 Z1940 54),Z6028,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3372,Z7074,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4892 u114 114) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1204 u20 20) u56 56),Z5469,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2131,(R Z6312 u28 28),Z2131,Z2131⟩,⟨Z3609,(R (R Z7303 u44 44) u108 108),Z3609,Z3609⟩⟩,⟨⟨Z589,(R (R Z5011 u78 78) u127 127),Z589,Z589⟩,⟨(R u84 Z1425 84),(R (R Z5559 u29 29) u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2509 57),(R (R Z6614 u44 44) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3883,(R Z7589 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4403 u29 29) u93 93) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z847 65),(R Z5276 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z5767 u127 127),Z1773,Z1773⟩,⟨(R u57 Z3021 57),Z6925,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4793 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R Z5376 u114 114),Z1079,Z1079⟩,⟨(R Z1976 u118 118),(R (R Z6086 u44 44) u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3427,Z7106,Z3427,Z3427⟩⟩,⟨⟨Z470,(R (R Z4936 u78 78) u127 127),Z470,Z470⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z5498 u114 114) u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R Z2214 u44 44) u47 47),Z6380,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3658,Z7377,Z3658,Z3658⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5037 u78 78) u115 115),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1562,(R (R (R (R Z5579 u29 29) u93 93) u115 115) u124 124),Z1562,Z1562⟩,⟨Z2719,(R (R Z6700 u44 44) u108 108),Z2719,Z2719⟩,⟨Z4010,(R (R Z7656 u44 44) u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4462 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),(R (R Z5301 u114 114) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5817 u114 114),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u126 Z3199 126),Z6985,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4822 u29 29) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1119,(R Z5404 u114 114),Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6172,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3458,Z7151,Z3458,Z3458⟩⟩,⟨⟨Z514,(R (R Z4960 u78 78) u114 114),Z514,Z514⟩,⟨Z1317,(R (R (R Z5521 u29 29) u93 93) u100 100),Z1317,Z1317⟩,⟨(R u126 Z2377 126),(R Z6456 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3758,(R Z7445 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z719 7),Z5201,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5634,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6757,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4069 u78 78),(R Z7743 u28 28),(R Z4069 u78 78),(R Z4069 u78 78)⟩⟩⟩,⟨⟨⟨Z141,(R Z4666 u124 124),Z141,Z141⟩,⟨(R u84 Z1002 84),(R (R Z5327 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1905,Z5960,Z1905,Z1905⟩,⟨Z3319,(R Z7043 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),(R Z4857 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R Z5427 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2072 120),Z6236,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3521,(R Z7252 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z547,(R Z4982 u78 78),Z547,Z547⟩,⟨Z1373,(R (R Z5538 u29 29) u93 93),Z1373,Z1373⟩,⟨(R (R u111 Z2451 111) u127 127),(R Z6536 u28 28),(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3833,(R Z7502 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z768,(R (R Z5224 u29 29) u93 93),Z768,Z768⟩,⟨Z1659,(R (R Z5685 u100 100) u124 124),Z1659,Z1659⟩,⟨(R u120 Z2912 120),(R (R Z6825 u44 44) u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨(R Z4245 u124 124),(R (R Z7787 u44 44) u108 108),(R Z4245 u124 124),(R Z4245 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4381 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z807 u78 78),(R (R Z5257 u100 100) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1743,(R (R Z5741 u114 114) u124 124),Z1743,Z1743⟩,⟨(R u121 Z2958 121),Z6890,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z270,(R (R Z4750 u78 78) u127 127),Z270,Z270⟩,⟨(R Z1049 u29 29),(R (R Z5357 u100 100) u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1954,Z6044,Z1954,Z1954⟩,⟨Z3378,(R (R Z7078 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z428 65),(R Z4900 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z5475 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6328,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3616,(R (R Z7328 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R Z596 u108 108),(R Z5017 u78 78),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1432,(R (R (R Z5564 u29 29) u93 93) u124 124),Z1432,Z1432⟩,⟨(R u121 Z2551 121),Z6636,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3915,(R (R Z7601 u44 44) u108 108),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4407 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z5283 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R (R Z5777 u114 114) u124 124),Z1791,Z1791⟩,⟨(R u57 Z3031 57),Z6937,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4798 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u54 Z1089 54),(R Z5381 u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1987 7),Z6112,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3434,Z7120,Z3434,Z3434⟩⟩,⟨⟨Z482,(R Z4941 u78 78),Z482,Z482⟩,⟨(R u57 Z1244 57),(R (R Z5508 u124 124) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2233 111),Z6404,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3696,(R (R Z7388 u44 44) u108 108),Z3696,Z3696⟩⟩,⟨⟨Z654,(R (R (R Z5042 u78 78) u114 114) u115 115),Z654,Z654⟩,⟨Z1584,(R Z5588 u100 100),Z1584,Z1584⟩,⟨Z2735,(R Z6721 u28 28),Z2735,Z2735⟩,⟨Z4022,(R (R (R Z7693 u28 28) u44 44) u108 108),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4506 u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z5308 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1879,(R Z5833 u124 124),Z1879,Z1879⟩,⟨(R u126 Z3205 126),(R Z6994 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4829,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u118 118),(R Z5413 u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2035,Z6188,Z2035,Z2035⟩,⟨Z3472,(R (R Z7163 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z522,(R (R (R (R Z4967 u29 29) u78 78) u93 93) u100 100),Z522,Z522⟩,⟨Z1336,(R (R (R Z5525 u29 29) u93 93) u100 100),Z1336,Z1336⟩,⟨(R u126 Z2388 126),Z6472,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3763,(R Z7452 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u71 Z739 71),(R Z5207 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,(R Z5639 u114 114),Z1638,Z1638⟩,⟨Z2837,(R Z6769 u28 28),Z2837,Z2837⟩,⟨(R (R Z4100 u78 78) u114 114),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R Z4100 u78 78) u114 114),(R (R Z4100 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4688 u114 114) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5331 u29 29) u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1914,Z5976,Z1914,Z1914⟩,⟨Z3324,(R (R Z7049 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z369 71),(R Z4863 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z5434,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),Z6252,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3546,Z7267,Z3546,Z3546⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4987 u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1385,(R (R Z5543 u29 29) u93 93),Z1385,Z1385⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R Z6554 u28 28) u44 44) u108 108),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3859,Z7515,Z3859,Z3859⟩⟩,⟨⟨Z774,(R (R (R Z5230 u29 29) u93 93) u115 115),Z774,Z774⟩,⟨(R u65 Z1689 65),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6843 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,⟨(R (R Z4259 u29 29) u93 93),(R (R Z7823 u44 44) u108 108),(R (R Z4259 u29 29) u93 93),(R (R Z4259 u29 29) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4306 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z782,Z5236,Z782,Z782⟩,⟨(R u65 Z1700 65),(R Z5711 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2946 57),Z6851,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4702 u115 115) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5338 u29 29) u93 93) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1923,Z5996,Z1923,Z1923⟩,⟨Z3337,Z7061,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z392 1),(R Z4874 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R (R Z5453 u100 100) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6272,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3564,(R (R Z7283 u44 44) u108 108),Z3564,Z3564⟩⟩,⟨⟨Z575,(R (R Z4995 u78 78) u100 100),Z575,Z575⟩,⟨Z1390,(R (R (R Z5549 u29 29) u93 93) u124 124),Z1390,Z1390⟩,⟨(R u111 Z2484 111),Z6580,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3864,Z7532,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4392 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z5264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5752 u124 124) u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2963 121),Z6895,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4777,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1070 u93 93),Z5365,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1963,(R Z6064 u28 28),Z1963,Z1963⟩,⟨Z3388,Z7088,Z3388,Z3388⟩⟩,⟨⟨Z446,(R (R Z4925 u78 78) u100 100),Z446,Z446⟩,⟨(R u84 Z1220 84),(R Z5486 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2185 u108 108),Z6352,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3644,(R Z7353 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z606,(R Z5025 u78 78),Z606,Z606⟩,⟨(R u126 Z1541 126),(R (R (R Z5570 u29 29) u93 93) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2625,(R (R Z6658 u44 44) u108 108),Z2625,Z2625⟩,⟨(R Z3976 u78 78),(R (R Z7619 u44 44) u108 108),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4416 u29 29) u93 93) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z884,(R Z5290 u124 124),Z884,Z884⟩,⟨(R Z1817 u115 115),(R Z5795 u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6949 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4812 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,(R Z5392 u115 115),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6138,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3445,(R Z7129 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z490,(R Z4948 u78 78),Z490,Z490⟩,⟨(R u121 Z1276 121),(R (R Z5513 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6424,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3715,Z7416,Z3715,Z3715⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5052 u78 78) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5597 u100 100) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2767 u118 118),(R Z6738 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨(R Z4056 u78 78),(R (R Z7714 u44 44) u108 108),(R Z4056 u78 78),(R Z4056 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4594,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),Z5316,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1894,(R (R Z5852 u124 124) u127 127),Z1894,Z1894⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7005 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4838 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R Z5420 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),Z6206,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3500,Z7195,Z3500,Z3500⟩⟩,⟨⟨Z538,(R (R (R (R Z4973 u29 29) u78 78) u93 93) u114 114),Z538,Z538⟩,⟨Z1341,(R (R (R (R Z5531 u29 29) u93 93) u100 100) u127 127),Z1341,Z1341⟩,⟨(R u111 Z2432 111),Z6500,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3789,Z7468,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z748 71),Z5215,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,(R Z5659 u100 100),Z1651,Z1651⟩,⟨(R Z2850 u56 56),Z6786,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4206 u100 100),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4362 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z794,Z5243,Z794,Z794⟩,⟨Z1706,(R Z5719 u114 114),Z1706,Z1706⟩,⟨(R u121 Z2951 121),(R (R Z6870 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4739 u78 78) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5344,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,Z6012,Z1931,Z1931⟩,⟨Z3353,Z7071,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z405 1),(R Z4887 u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1184,(R Z5463 u127 127),Z1184,Z1184⟩,⟨(R u121 Z2125 121),Z6300,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨Z583,(R (R Z5006 u78 78) u114 114),Z583,Z583⟩,⟨Z1421,(R (R Z5555 u29 29) u93 93),Z1421,Z1421⟩,⟨Z2495,Z6602,Z2495,Z2495⟩,⟨Z3880,(R (R Z7574 u44 44) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4397 u29 29) u93 93) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R Z5271 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1767,(R Z5762 u114 114),Z1767,Z1767⟩,⟨Z3018,(R (R Z6913 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4785 u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1075 u93 93),(R Z5372 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z1973 u118 118),Z6076,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3422,Z7099,Z3422,Z3422⟩⟩,⟨⟨Z459,(R (R Z4931 u78 78) u114 114),Z459,Z459⟩,⟨(R u120 Z1224 120),(R (R Z5494 u114 114) u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨Z3653,(R (R Z7366 u44 44) u108 108),Z3653,Z3653⟩⟩,⟨⟨Z638,(R Z5032 u78 78),Z638,Z638⟩,⟨Z1558,(R (R (R (R Z5575 u29 29) u93 93) u114 114) u124 124),Z1558,Z1558⟩,⟨(R Z2634 u52 52),(R (R Z6676 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R (R Z3994 u29 29) u93 93),(R (R Z7639 u44 44) u108 108),(R (R Z3994 u29 29) u93 93),(R (R Z3994 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4421 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),(R Z5297 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1831,(R Z5807 u115 115),Z1831,Z1831⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6972 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4816 u29 29) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1113,Z5399,Z1113,Z1113⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z6154 u44 44) u108 108),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3452,(R (R Z7141 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z500,(R Z4953 u78 78),Z500,Z500⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5517 u29 29) u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2334 111),(R (R Z6436 u44 44) u108 108),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3735,Z7437,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z710 7),(R Z5196 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,(R Z5612 u115 115),Z1614,Z1614⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6744 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨(R (R (R Z4065 u29 29) u78 78) u93 93),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R (R Z4065 u29 29) u78 78) u93 93),(R (R (R Z4065 u29 29) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4652 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),(R Z5321 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1900,(R (R Z5865 u115 115) u127 127),Z1900,Z1900⟩,⟨(R u126 Z3306 126),(R (R Z7027 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4847 u100 100) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R (R Z5424 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2064 120),(R (R Z6218 u44 44) u108 108),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3506,(R (R Z7223 u44 44) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z544,(R (R (R (R Z4978 u29 29) u78 78) u93 93) u127 127),Z544,Z544⟩,⟨(R Z1365 u28 28),(R (R Z5535 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u111 Z2448 111) u127 127),(R (R Z6518 u44 44) u108 108),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3824,(R (R Z7479 u44 44) u108 108),Z3824,Z3824⟩⟩,⟨⟨Z761,(R Z5221 u127 127),Z761,Z761⟩,⟨Z1656,(R Z5668 u100 100),Z1656,Z1656⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6796 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨(R Z4236 u115 115),Z7777,(R Z4236 u115 115),(R Z4236 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4374 u29 29) u93 93) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z804,(R (R Z5252 u100 100) u114 114),Z804,Z804⟩,⟨Z1724,(R Z5736 u124 124),Z1724,Z1724⟩,⟨(R u121 Z2955 121),Z6886,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R (R Z4746 u78 78) u115 115),Z247,Z247⟩,⟨(R Z1044 u29 29),(R Z5353 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u54 Z1943 54),Z6032,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3373,Z7075,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4893 u114 114) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5471 u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2136,Z6316,Z2136,Z2136⟩,⟨Z3610,Z7313,Z3610,Z3610⟩⟩,⟨⟨Z593,(R Z5013 u78 78),Z593,Z593⟩,⟨Z1426,(R (R (R Z5560 u29 29) u93 93) u114 114),Z1426,Z1426⟩,⟨(R u57 Z2512 57),(R (R Z6616 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3885,(R Z7590 u28 28),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4404 u29 29) u93 93) u115 115),Z35,Z35⟩,⟨(R u65 Z849 65),Z5277,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5768 u114 114),Z1787,Z1787⟩,⟨(R u57 Z3022 57),Z6927,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4794 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1080 54),(R Z5377 u115 115),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1977,(R (R Z6088 u44 44) u108 108),Z1977,Z1977⟩,⟨Z3428,Z7107,Z3428,Z3428⟩⟩,⟨⟨Z476,(R Z4937 u78 78),Z476,Z476⟩,⟨(R u120 Z1228 120),(R Z5499 u115 115),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u111 Z2226 111),Z6384,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3663,Z7378,Z3663,Z3663⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5038 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1563,(R (R (R Z5582 u29 29) u93 93) u124 124),Z1563,Z1563⟩,⟨(R u54 Z2722 54),Z6713,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z4012,(R Z7689 u28 28),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4470 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u114 114),(R (R Z5302 u114 114) u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1871,(R Z5824 u114 114),Z1871,Z1871⟩,⟨(R u126 Z3200 126),(R (R Z6988 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z334,(R (R (R Z4824 u29 29) u93 93) u124 124),Z334,Z334⟩,⟨(R Z1124 u118 118),(R (R Z5407 u114 114) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6176,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3469,(R (R Z7154 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z515,(R Z4962 u78 78),Z515,Z515⟩,⟨Z1322,(R (R (R Z5522 u29 29) u93 93) u100 100),Z1322,Z1322⟩,⟨(R u126 Z2380 126),Z6460,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3759,(R Z7446 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z722 7),(R Z5202 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1633,(R Z5636 u124 124),Z1633,Z1633⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6759,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨(R Z4082 u78 78),(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z4082 u78 78),(R Z4082 u78 78)⟩⟩⟩,⟨⟨⟨Z159,(R Z4670 u127 127),Z159,Z159⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5328 u29 29) u93 93) u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1908,Z5964,Z1908,Z1908⟩,⟨Z3320,Z7045,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),(R Z4858 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5429 u29 29) u93 93) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2076 120),Z6240,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3522,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z548,(R Z4983 u78 78),Z548,Z548⟩,⟨Z1375,(R (R (R Z5540 u29 29) u93 93) u124 124),Z1375,Z1375⟩,⟨(R (R u111 Z2452 111) u127 127),(R Z6544 u28 28),(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3835,Z7505,Z3835,Z3835⟩⟩,⟨⟨Z770,(R (R Z5227 u29 29) u93 93),Z770,Z770⟩,⟨(R u1 Z1663 1),(R (R Z5691 u100 100) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2914 120),(R (R Z6835 u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨(R Z4248 u124 124),(R (R Z7799 u44 44) u108 108),(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4383 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z808 u78 78),Z5258,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1756,(R (R Z5742 u114 114) u127 127),Z1756,Z1756⟩,⟨(R u121 Z2959 121),(R Z6891 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z285,Z4768,Z285,Z285⟩,⟨Z1050,(R (R Z5361 u100 100) u124 124),Z1050,Z1050⟩,⟨Z1955,Z6048,Z1955,Z1955⟩,⟨Z3382,Z7081,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),(R Z4921 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),Z5477,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6332,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3618,Z7336,Z3618,Z3618⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z5019 u78 78) u124 124),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1434 84),(R (R (R Z5565 u29 29) u93 93) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2556 u114 114) u115 115),(R (R Z6638 u44 44) u108 108),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,⟨Z3931,(R (R Z7608 u44 44) u108 108),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4408 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z5284 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1813 u100 100),(R (R Z5778 u114 114) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z3032 57),Z6939,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4799 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1092 54),(R Z5388 u124 124),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u7 Z1990 7),Z6116,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3437,Z7122,Z3437,Z3437⟩⟩,⟨⟨Z486,(R Z4942 u78 78),Z486,Z486⟩,⟨(R u57 Z1245 57),(R (R (R Z5509 u29 29) u93 93) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨Z3707,(R (R Z7394 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z657,(R (R Z5043 u78 78) u114 114),Z657,Z657⟩,⟨Z1585,(R (R Z5592 u100 100) u114 114),Z1585,Z1585⟩,⟨Z2738,Z6725,Z2738,Z2738⟩,⟨(R Z4026 u114 114),(R (R Z7701 u44 44) u108 108),(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4510 u100 100) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R Z5309 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1882,(R (R Z5838 u114 114) u115 115),Z1882,Z1882⟩,⟨(R u126 Z3206 126),(R Z6995 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4832 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u118 118),(R Z5414 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,Z6192,Z2041,Z2041⟩,⟨Z3489,(R (R Z7169 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z523,(R (R (R Z4968 u29 29) u78 78) u93 93),Z523,Z523⟩,⟨Z1337,(R (R (R (R Z5526 u29 29) u93 93) u100 100) u114 114),Z1337,Z1337⟩,⟨(R u126 Z2391 126),Z6476,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3764,(R (R Z7457 u44 44) u108 108),Z3764,Z3764⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5208 u29 29) u93 93),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1640,(R (R Z5641 u114 114) u124 124),Z1640,Z1640⟩,⟨Z2839,(R (R Z6775 u44 44) u108 108),Z2839,Z2839⟩,⟨(R (R Z4116 u78 78) u124 124),(R Z7753 u28 28),(R (R Z4116 u78 78) u124 124),(R (R Z4116 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4689 u114 114) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1007 84),(R (R Z5332 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1918,Z5980,Z1918,Z1918⟩,⟨Z3325,Z7052,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z370 71),Z4864,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5435,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R Z6256 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3547,(R (R Z7268 u44 44) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4989 u78 78) u124 124),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1386,(R (R Z5544 u29 29) u93 93),Z1386,Z1386⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R Z6556 u28 28) u44 44) u108 108),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3860,(R (R Z7518 u44 44) u108 108),Z3860,Z3860⟩⟩,⟨⟨Z775,(R (R Z5231 u29 29) u93 93),Z775,Z775⟩,⟨(R u65 Z1692 65),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,⟨(R (R Z4260 u29 29) u93 93),(R (R Z7829 u44 44) u108 108),(R (R Z4260 u29 29) u93 93),(R (R Z4260 u29 29) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4308 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z783,Z5237,Z783,Z783⟩,⟨(R u65 Z1701 65),(R Z5715 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2947 57),(R (R Z6852 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4730 u124 124) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5339 u29 29) u93 93) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨Z3341,Z7063,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4883 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5458 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6276,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3566,(R (R Z7289 u44 44) u108 108),Z3566,Z3566⟩⟩,⟨⟨Z577,(R (R (R Z4996 u78 78) u100 100) u114 114),Z577,Z577⟩,⟨Z1391,(R (R (R Z5550 u29 29) u93 93) u127 127),Z1391,Z1391⟩,⟨(R u111 Z2488 111),Z6584,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3866,(R (R Z7535 u44 44) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4393 u29 29) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z5266 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u114 114),(R Z5755 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u121 Z2964 121),(R (R Z6897 u44 44) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z296,(R Z4778 u114 114),Z296,Z296⟩,⟨Z1072,Z5366,Z1072,Z1072⟩,⟨Z1965,Z6068,Z1965,Z1965⟩,⟨Z3390,(R (R Z7091 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z452,(R Z4927 u78 78),Z452,Z452⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5487 u127 127),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2186 u108 108),Z6356,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3645,(R Z7355 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5027 u78 78) u124 124),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1544 126),(R (R (R Z5571 u29 29) u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2630,(R (R Z6660 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3982,(R (R Z7623 u44 44) u108 108),Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4417 u29 29) u93 93) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z885 u20 20),(R Z5292 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1819,(R Z5796 u114 114),Z1819,Z1819⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6955 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4813 u29 29) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1107,(R Z5395 u124 124),Z1107,Z1107⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6144,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3446,(R Z7130 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4950 u78 78) u124 124),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5514 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6428,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3716,(R (R Z7419 u44 44) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5053 u78 78) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R Z5602 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2769 u118 118),Z6740,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨(R Z4058 u78 78),(R (R Z7719 u44 44) u108 108),(R Z4058 u78 78),(R Z4058 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4600 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u115 115),Z5317,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1895,(R (R Z5858 u114 114) u124 124),Z1895,Z1895⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7009,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4839 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R Z5421 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6208,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3501,(R (R Z7198 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z540,(R (R (R (R Z4974 u29 29) u78 78) u93 93) u115 115),Z540,Z540⟩,⟨Z1358,(R (R Z5532 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u111 Z2434 111),Z6508,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3818,Z7469,Z3818,Z3818⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5216 u114 114),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1652,(R (R Z5661 u100 100) u124 124),Z1652,Z1652⟩,⟨(R u120 Z2854 120),Z6787,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z4212,Z7769,Z4212,Z4212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4369 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z801,(R Z5245 u124 124),Z801,Z801⟩,⟨Z1712,(R Z5726 u114 114),Z1712,Z1712⟩,⟨(R u121 Z2952 121),(R (R Z6874 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4742 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5346 u114 114),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u54 Z1934 54),(R (R Z6014 u44 44) u108 108),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3355,(R Z7072 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z415 65),(R Z4888 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,Z5466,Z1196,Z1196⟩,⟨(R u121 Z2126 121),Z6304,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3574,Z7300,Z3574,Z3574⟩⟩,⟨⟨Z584,(R Z5008 u78 78),Z584,Z584⟩,⟨(R u84 Z1422 84),(R (R (R Z5557 u29 29) u93 93) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2500,Z6604,Z2500,Z2500⟩,⟨Z3881,Z7581,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4399 u29 29) u93 93) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z5273,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨(R u57 Z3019 57),(R Z6922 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4787 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨(R Z1974 u118 118),Z6080,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3424,Z7101,Z3424,Z3424⟩⟩,⟨⟨Z462,(R Z4933 u78 78),Z462,Z462⟩,⟨(R u84 Z1225 84),(R Z5495 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2210 u44 44) u47 47),Z6372,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3654,Z7370,Z3654,Z3654⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5034 u78 78) u124 124),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1559,(R (R (R (R Z5576 u29 29) u93 93) u114 114) u127 127),Z1559,Z1559⟩,⟨(R Z2635 u52 52),Z6688,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R (R Z3996 u29 29) u93 93),(R Z7644 u28 28),(R (R Z3996 u29 29) u93 93),(R (R Z3996 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4448 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R (R Z5298 u114 114) u115 115),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5810 u115 115) u127 127),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u126 Z3195 126),(R (R Z6978 u44 44) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4819 u29 29) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z5402 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R (R Z6156 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3454,Z7146,Z3454,Z3454⟩⟩,⟨⟨Z503,(R Z4957 u78 78),Z503,Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5519 u29 29) u93 93) u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2336 111),Z6448,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3737,(R (R Z7440 u44 44) u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z713 7),Z5198,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5613,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6754 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨(R (R (R Z4067 u29 29) u78 78) u93 93),(R Z7741 u28 28),(R (R (R Z4067 u29 29) u78 78) u93 93),(R (R (R Z4067 u29 29) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4654 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5322 u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1902,(R (R (R Z5868 u115 115) u124 124) u127 127),Z1902,Z1902⟩,⟨Z3317,Z7040,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R Z4853 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5425 u29 29) u93 93) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2070 120),(R (R Z6220 u44 44) u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3517,Z7241,Z3517,Z3517⟩⟩,⟨⟨Z545,(R (R Z4979 u78 78) u100 100),Z545,Z545⟩,⟨Z1370,(R (R (R Z5536 u29 29) u93 93) u114 114),Z1370,Z1370⟩,⟨(R u111 Z2449 111),(R (R Z6520 u44 44) u108 108),(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3825,(R (R Z7485 u44 44) u108 108),Z3825,Z3825⟩⟩,⟨⟨Z762,(R (R Z5222 u29 29) u93 93),Z762,Z762⟩,⟨Z1657,(R (R Z5670 u100 100) u124 124),Z1657,Z1657⟩,⟨(R u120 (R u116 Z2910 116) 120),(R (R Z6802 u44 44) u108 108),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z4238,(R (R Z7778 u44 44) u108 108),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z805 u78 78),(R Z5254 u100 100),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1726,(R Z5737 u127 127),Z1726,Z1726⟩,⟨(R u121 Z2956 121),Z6888,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,(R Z4747 u78 78),Z268,Z268⟩,⟨Z1046,(R Z5355 u100 100),Z1046,Z1046⟩,⟨Z1951,Z6036,Z1951,Z1951⟩,⟨Z3375,Z7076,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z424 65),(R Z4894 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1206 u56 56),(R Z5472 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6320,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3613,(R (R Z7316 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z5015 u78 78) u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1428 84),(R (R (R Z5561 u29 29) u93 93) u115 115),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2518 57),Z6628,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3886,(R Z7592 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4405 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),(R Z5279 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5773 u127 127),Z1788,Z1788⟩,⟨(R u57 Z3029 57),(R (R Z6928 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4795,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5378,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6100,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3430,Z7110,Z3430,Z3430⟩⟩,⟨⟨Z480,(R (R (R Z4938 u29 29) u78 78) u93 93),Z480,Z480⟩,⟨Z1235,(R (R Z5502 u115 115) u127 127),Z1235,Z1235⟩,⟨(R u111 Z2228 111),(R (R Z6386 u44 44) u108 108),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3668,(R (R Z7379 u44 44) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5040 u78 78) u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1574 u29 29),(R (R (R Z5583 u29 29) u93 93) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u54 Z2723 54),Z6715,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z4014,(R Z7690 u28 28),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4486 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z5303 u115 115),Z917,Z917⟩,⟨Z1873,(R (R Z5826 u114 114) u124 124),Z1873,Z1873⟩,⟨(R u126 Z3202 126),(R Z6992 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),(R Z5408 u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2030,Z6180,Z2030,Z2030⟩,⟨Z3470,(R (R Z7159 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z518,(R (R Z4965 u78 78) u127 127),Z518,Z518⟩,⟨Z1326,(R (R (R Z5523 u29 29) u93 93) u100 100),Z1326,Z1326⟩,⟨(R u126 Z2382 126),Z6464,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3760,(R Z7448 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z733 71),Z5204,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1635,(R Z5637 u127 127),Z1635,Z1635⟩,⟨Z2825,(R (R Z6760 u44 44) u108 108),Z2825,Z2825⟩,⟨(R Z4084 u78 78),(R Z7747 u28 28),(R Z4084 u78 78),(R Z4084 u78 78)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4676 u114 114) u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z5329 u29 29) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,Z5968,Z1909,Z1909⟩,⟨Z3322,Z7046,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z367 71),Z4860,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u100 100),Z6244,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3524,(R (R Z7261 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z551,(R (R Z4985 u78 78) u114 114),Z551,Z551⟩,⟨Z1379,(R (R (R Z5541 u29 29) u93 93) u127 127),Z1379,Z1379⟩,⟨(R (R u111 Z2453 111) u127 127),(R Z6548 u28 28),(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3854,(R (R Z7508 u44 44) u108 108),Z3854,Z3854⟩⟩,⟨⟨Z771,(R (R Z5228 u29 29) u93 93),Z771,Z771⟩,⟨(R u1 Z1666 1),(R (R Z5692 u100 100) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6840 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨(R Z4252 u127 127),(R (R Z7808 u44 44) u108 108),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4387 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z5260,Z809,Z809⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5746 u115 115) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2960 121),Z6892,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z289,(R (R Z4770 u29 29) u93 93),Z289,Z289⟩,⟨Z1053,(R (R Z5362 u100 100) u127 127),Z1053,Z1053⟩,⟨Z1957,Z6052,Z1957,Z1957⟩,⟨Z3384,Z7083,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),(R Z4922 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5480 u127 127),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z2171,(R (R Z6334 u44 44) u108 108),Z2171,Z2171⟩,⟨Z3619,(R (R Z7339 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5020 u78 78) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1437 84),(R (R (R Z5566 u29 29) u93 93) u114 114),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u54 Z2567 54),(R (R Z6640 u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3947,Z7612,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4413 u29 29) u93 93) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,Z5285,Z859,Z859⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5779 u115 115),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z3033 57),Z6940,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4800,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1095 54),(R Z5389 u127 127),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1993 7),Z6120,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3439,(R (R Z7124 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z487 u78 78),(R Z4944 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1265 121),(R (R Z5510 u29 29) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2239 u108 108),(R Z6412 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3708,(R Z7401 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z663,(R (R (R Z5045 u78 78) u114 114) u124 124),Z663,Z663⟩,⟨(R Z1600 u93 93),(R (R Z5593 u100 100) u115 115),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2757,(R (R Z6727 u44 44) u108 108),Z2757,Z2757⟩,⟨(R Z4030 u115 115),Z7705,(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4512 u100 100) u127 127),Z87,Z87⟩,⟨(R Z942 u20 20),(R (R Z5312 u124 124) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1885,(R (R Z5841 u114 114) u124 124),Z1885,Z1885⟩,⟨(R u126 Z3209 126),(R Z6996 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4834,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R (R Z5417 u124 124) u127 127),Z1129,Z1129⟩,⟨Z2048,(R Z6196 u28 28),Z2048,Z2048⟩,⟨Z3491,Z7181,Z3491,Z3491⟩⟩,⟨⟨Z525,(R (R (R Z4969 u29 29) u78 78) u93 93),Z525,Z525⟩,⟨Z1338,(R (R (R (R Z5527 u29 29) u93 93) u100 100) u115 115),Z1338,Z1338⟩,⟨(R Z2396 u78 78),(R (R Z6480 u44 44) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3776,Z7461,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z742 71),Z5209,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,(R (R Z5642 u114 114) u127 127),Z1642,Z1642⟩,⟨Z2842,Z6779,Z2842,Z2842⟩,⟨(R (R Z4118 u78 78) u127 127),(R Z7754 u28 28),(R (R Z4118 u78 78) u127 127),(R (R Z4118 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4691 u114 114) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1008 84),(R (R Z5333 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1919,Z5984,Z1919,Z1919⟩,⟨Z3326,Z7057,Z3326,Z3326⟩⟩,⟨⟨Z386,(R Z4866 u124 124),Z386,Z386⟩,⟨(R u71 Z1169 71),(R Z5437 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6260,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3548,Z7273,Z3548,Z3548⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4990 u78 78) u127 127),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1387,(R (R (R Z5545 u29 29) u93 93) u114 114),Z1387,Z1387⟩,⟨(R (R (R Z2479 u44 44) u47 47) u64 64),(R Z6568 u28 28),(R (R (R Z2479 u44 44) u47 47) u64 64),(R (R (R Z2479 u44 44) u47 47) u64 64)⟩,⟨Z3861,(R Z7524 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z777,(R (R (R Z5233 u29 29) u93 93) u124 124),Z777,Z777⟩,⟨(R u65 Z1694 65),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2940 57),(R Z6847 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4274,(R (R Z7845 u44 44) u108 108),Z4274,Z4274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4316 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z790,Z5239,Z790,Z790⟩,⟨(R u65 Z1703 65),(R Z5716 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6859 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4734 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5340 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,Z6004,Z1925,Z1925⟩,⟨Z3351,(R (R Z7064 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z402 1),(R Z4884 u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1177,Z5460,Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6292,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3569,Z7294,Z3569,Z3569⟩⟩,⟨⟨Z578,(R (R (R Z5000 u78 78) u100 100) u124 124),Z578,Z578⟩,⟨Z1392,(R (R Z5552 u29 29) u93 93),Z1392,Z1392⟩,⟨(R u111 Z2489 111),(R (R Z6588 u44 44) u108 108),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3868,(R (R Z7548 u44 44) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4395 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),(R Z5267 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5757,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6900,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4782 u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1073 u93 93),(R Z5367 u114 114),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1968,Z6072,Z1968,Z1968⟩,⟨Z3413,Z7095,Z3413,Z3413⟩⟩,⟨⟨Z453,(R Z4929 u78 78),Z453,Z453⟩,⟨Z1222,(R Z5488 u114 114),Z1222,Z1222⟩,⟨Z2187,Z6360,Z2187,Z2187⟩,⟨Z3649,(R Z7357 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z621,(R (R Z5028 u78 78) u127 127),Z621,Z621⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R (R (R Z5572 u29 29) u93 93) u114 114) u115 115),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2632,Z6672,Z2632,Z2632⟩,⟨Z3986,(R (R Z7629 u44 44) u108 108),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4418 u29 29) u93 93) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z887 u20 20),Z5294,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z5800 u124 124),Z1822,Z1822⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6964,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5396 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z6148,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3447,(R Z7132 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4951 u78 78) u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1282 u93 93),(R (R (R Z5515 u29 29) u93 93) u114 114),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u111 Z2323 111),Z6432,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3719,(R (R Z7430 u44 44) u108 108),Z3719,Z3719⟩⟩,⟨⟨Z705,Z5193,Z705,Z705⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5606 u124 124),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2770 u118 118),Z6741,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨(R Z4060 u78 78),(R (R Z7723 u44 44) u108 108),(R Z4060 u78 78),(R Z4060 u78 78)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4614 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),Z5318,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R (R Z5859 u114 114) u127 127),Z1897,Z1897⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7018 u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4843 u100 100) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z5422 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z6212,Z2058,Z2058⟩,⟨Z3503,Z7208,Z3503,Z3503⟩⟩,⟨⟨Z541,(R (R (R Z4975 u29 29) u78 78) u93 93),Z541,Z541⟩,⟨(R Z1363 u28 28),(R (R Z5533 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2438 111),Z6512,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3821,(R (R Z7470 u44 44) u108 108),Z3821,Z3821⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z5218,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1653,(R (R Z5662 u100 100) u127 127),Z1653,Z1653⟩,⟨(R u120 Z2855 120),Z6788,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z4231 u114 114),Z7771,(R Z4231 u114 114),(R Z4231 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4370 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,(R Z5246 u127 127),Z802,Z802⟩,⟨Z1714,(R Z5730 u124 124),Z1714,Z1714⟩,⟨(R u121 Z2953 121),(R (R Z6880 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4743 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),Z5348,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,(R (R Z6016 u44 44) u108 108),Z1937,Z1937⟩,⟨Z3357,Z7073,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z418 65),(R Z4890 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),(R Z5467 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z6308,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3575,Z7302,Z3575,Z3575⟩⟩,⟨⟨Z586,(R (R Z5010 u78 78) u124 124),Z586,Z586⟩,⟨Z1423,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1423,Z1423⟩,⟨(R Z2506 u108 108),Z6612,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3882,(R (R Z7584 u44 44) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4400 u29 29) u93 93) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z5275 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1771,(R Z5766 u124 124),Z1771,Z1771⟩,⟨(R u57 Z3020 57),Z6923,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4791,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,Z5375,Z1077,Z1077⟩,⟨(R Z1975 u118 118),Z6084,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3425,(R (R Z7103 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z469,(R (R Z4935 u78 78) u124 124),Z469,Z469⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z5497 u114 114) u124 124),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6376,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3656,(R (R Z7373 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5036 u78 78) u114 114),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1560,(R (R (R Z5577 u29 29) u93 93) u115 115),Z1560,Z1560⟩,⟨(R Z2637 u52 52),(R (R Z6698 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4002 u100 100),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4455,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),(R Z5299 u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5816 u124 124) u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u126 Z3198 126),(R Z6982 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4820 u29 29) u93 93) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1116,(R (R Z5403 u114 114) u115 115),Z1116,Z1116⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6168,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3456,(R (R Z7148 u44 44) u108 108),Z3456,Z3456⟩⟩,⟨⟨Z512,(R Z4958 u78 78),Z512,Z512⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5520 u29 29) u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2346,Z6452,Z2346,Z2346⟩,⟨Z3756,(R Z7444 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z716 7),Z5200,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5632 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6756,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R (R (R Z4068 u29 29) u78 78) u93 93),(R Z7742 u28 28),(R (R (R Z4068 u29 29) u78 78) u93 93),(R (R (R Z4068 u29 29) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4658,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5326 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1903,Z5956,Z1903,Z1903⟩,⟨Z3318,Z7041,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),Z4855,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5426 u29 29) u93 93) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z6232,Z2071,Z2071⟩,⟨Z3519,(R (R Z7244 u44 44) u108 108),Z3519,Z3519⟩⟩,⟨⟨Z546,(R Z4980 u78 78),Z546,Z546⟩,⟨Z1372,(R (R (R Z5537 u29 29) u93 93) u115 115),Z1372,Z1372⟩,⟨(R (R u111 Z2450 111) u127 127),Z6532,(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3830,Z7494,Z3830,Z3830⟩⟩,⟨⟨Z764,(R (R (R Z5223 u29 29) u93 93) u100 100),Z764,Z764⟩,⟨Z1658,(R (R Z5671 u100 100) u127 127),Z1658,Z1658⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z6814 u44 44) u108 108),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z4240,(R (R Z7783 u44 44) u108 108),Z4240,Z4240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4379 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z806 u78 78),(R (R Z5256 u100 100) u124 124),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1729,(R Z5739 u114 114),Z1729,Z1729⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z269,(R (R Z4749 u78 78) u124 124),Z269,Z269⟩,⟨(R Z1047 u29 29),(R Z5356 u100 100),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1952,Z6040,Z1952,Z1952⟩,⟨Z3376,Z7077,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z427 65),(R Z4899 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5474,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6324,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3615,Z7325,Z3615,Z3615⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5016 u78 78) u115 115),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1431 84),(R (R Z5562 u29 29) u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2550 121),Z6632,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3895,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4406 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z5281,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R Z5775 u114 114),Z1790,Z1790⟩,⟨(R u57 Z3030 57),(R Z6936 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4797 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5380 u124 124),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6108,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3433,(R (R Z7114 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z481,(R (R Z4940 u78 78) u100 100),Z481,Z481⟩,⟨(R u57 Z1239 57),(R Z5505 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2232 111),Z6400,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3689,(R (R Z7384 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨Z653,(R (R Z5041 u78 78) u127 127),Z653,Z653⟩,⟨(R Z1577 u29 29),(R (R (R (R Z5586 u29 29) u93 93) u124 124) u127 127),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u54 Z2729 54),Z6716,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z4018,(R Z7692 u28 28),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4490 u100 100) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z928,(R (R Z5306 u115 115) u127 127),Z928,Z928⟩,⟨Z1876,(R (R Z5831 u115 115) u127 127),Z1876,Z1876⟩,⟨(R u126 Z3203 126),(R Z6993 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4826 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u118 118),(R (R Z5411 u115 115) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2031,Z6184,Z2031,Z2031⟩,⟨Z3471,Z7162,Z3471,Z3471⟩⟩,⟨⟨Z519,(R (R (R Z4966 u29 29) u78 78) u93 93),Z519,Z519⟩,⟨Z1331,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1331,Z1331⟩,⟨(R u126 Z2386 126),Z6468,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3762,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z736 71),(R Z5206 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,(R (R Z5638 u114 114) u115 115),Z1637,Z1637⟩,⟨Z2836,Z6764,Z2836,Z2836⟩,⟨(R (R Z4098 u78 78) u114 114),(R Z7749 u28 28),(R (R Z4098 u78 78) u114 114),(R (R Z4098 u78 78) u114 114)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4686 u114 114) u124 124),Z163,Z163⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5330 u29 29) u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1911,Z5972,Z1911,Z1911⟩,⟨Z3323,Z7047,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z368 71),(R Z4862 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z5433,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z6248,Z2083,Z2083⟩,⟨Z3545,Z7265,Z3545,Z3545⟩⟩,⟨⟨Z557,(R (R Z4986 u78 78) u115 115),Z557,Z557⟩,⟨Z1384,(R (R Z5542 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2454,(R Z6552 u28 28),Z2454,Z2454⟩,⟨Z3858,(R Z7512 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z772,(R (R (R Z5229 u29 29) u93 93) u114 114),Z772,Z772⟩,⟨(R u1 Z1672 1),(R (R Z5694 u100 100) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6841 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,⟨Z4254,(R (R Z7814 u44 44) u108 108),Z4254,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4390 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z810 u78 78),Z5261,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1760 u100 100),(R Z5748 u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2961 121),Z6893,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z292,Z4773,Z292,Z292⟩,⟨Z1056,Z5363,Z1056,Z1056⟩,⟨Z1959,Z6056,Z1959,Z1959⟩,⟨Z3385,Z7084,Z3385,Z3385⟩⟩,⟨⟨Z436,(R (R (R Z4923 u29 29) u78 78) u93 93),Z436,Z436⟩,⟨(R u120 Z1217 120),(R Z5482 u114 114),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2180,(R (R Z6336 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3620,Z7346,Z3620,Z3620⟩⟩,⟨⟨Z599,(R Z5022 u78 78),Z599,Z599⟩,⟨(R Z1443 u124 124),(R (R (R Z5567 u29 29) u93 93) u115 115),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u54 Z2579 54),Z6652,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨(R Z3967 u124 124),(R (R Z7614 u44 44) u108 108),(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4414 u29 29) u93 93) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z5286 u114 114),Z864,Z864⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5782 u115 115) u127 127),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u121 Z3060 121),Z6941,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4807 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,Z5390,Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z6130 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3441,Z7127,Z3441,Z3441⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4946 u78 78) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z5511 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3710,Z7404,Z3710,Z3710⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5046 u78 78) u114 114) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5594 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2761,Z6732,Z2761,Z2761⟩,⟨(R Z4042 u124 124),(R (R Z7708 u44 44) u108 108),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨Z88,(R Z4532 u114 114),Z88,Z88⟩,⟨Z943,(R (R Z5313 u29 29) u93 93),Z943,Z943⟩,⟨Z1888,(R (R Z5842 u114 114) u127 127),Z1888,Z1888⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4836 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R Z5418 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6200,Z2052,Z2052⟩,⟨Z3495,(R (R Z7184 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z529,(R (R (R Z4971 u29 29) u78 78) u93 93),Z529,Z529⟩,⟨Z1339,(R (R (R Z5528 u29 29) u93 93) u100 100),Z1339,Z1339⟩,⟨(R u111 Z2428 111),Z6492,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3784,Z7463,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z745 71),Z5212,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R Z5656 u100 100),Z1644,Z1644⟩,⟨Z2843,(R Z6783 u28 28),Z2843,Z2843⟩,⟨(R (R Z4199 u29 29) u93 93),(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R Z4199 u29 29) u93 93),(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4692 u114 114) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5334 u29 29) u93 93) u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1920,Z5988,Z1920,Z1920⟩,⟨Z3328,(R Z7058 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z387,(R Z4867 u127 127),Z387,Z387⟩,⟨(R u71 Z1171 71),Z5439,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6264,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3550,(R (R Z7274 u44 44) u108 108),Z3550,Z3550⟩⟩,⟨⟨Z573,(R (R Z4992 u78 78) u100 100),Z573,Z573⟩,⟨Z1388,(R (R (R Z5546 u29 29) u93 93) u115 115),Z1388,Z1388⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6572,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3862,(R Z7526 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z779,(R (R (R Z5234 u29 29) u93 93) u127 127),Z779,Z779⟩,⟨(R u65 Z1695 65),(R (R Z5703 u100 100) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2941 57),Z6848,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32265 ok32265)
