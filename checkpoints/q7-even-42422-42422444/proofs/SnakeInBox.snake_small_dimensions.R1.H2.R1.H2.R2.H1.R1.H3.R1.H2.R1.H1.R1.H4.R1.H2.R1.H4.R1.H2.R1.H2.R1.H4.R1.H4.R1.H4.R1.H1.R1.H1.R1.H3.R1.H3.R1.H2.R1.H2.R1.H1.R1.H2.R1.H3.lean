import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s25618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83571944439832) (lf 57349) (lf 57349)) (node (lf 12148121765) (lf 8633977045384704884788) (lf 12148121765) (lf 12148121765)) (node (lf 110514207752328) (lf 101164197412872) (lf 110514207752328) (lf 110514207752328)) (lf 1080995317913796782)) (node (node (lf 13490135177) (lf 125351037075463) (lf 13490135177) (lf 13490135177)) (node (lf 1062946280693907620) (lf 1053947873035206720) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353681) (lf 999883785980543002) (lf 132506252353681) (lf 132506252353681)) (lf 17248952513)) (node (node (lf 10268876947) (lf 136348502573176) (lf 10268876947) (lf 10268876947)) (node (lf 16577454231) (lf 119852807929932) (lf 16577454231) (lf 16577454231)) (node (lf 69825364418639) (lf 999913478834339920) (lf 69825364418639) (lf 69825364418639)) (lf 3195179)) (node (node (lf 2080595991) (lf 8855464059666025971736) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 8486529214475047567450) (lf 14161600707) (lf 14161600707)) (lf 61029808136231) (lf 3342687))) (node (node (node (lf 1597573) (lf 900818886352863243) (lf 1597573) (lf 1597573)) (node (lf 1433767) (lf 1080962874132316212) (lf 1433767) (lf 1433767)) (node (lf 128657491845314) (lf 999873891047030792) (lf 128657491845314) (lf 128657491845314)) (lf 132507191877809)) (node (node (lf 647185) (lf 126450683002891) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 9150620994035402981440) (lf 12819243183) (lf 12819243183)) (node (lf 1720516) (lf 101166076330020) (lf 1720516) (lf 1720516)) (lf 3227913)) (node (node (lf 10671562903) (lf 8855247886883911794712) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 1035951066443415628) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018385) (lf 936857581124190278) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 1318945) (lf 900814488574951468) (lf 1318945) (lf 1318945)) (node (lf 13490495621) (lf 8855464099248444571744) (lf 13490495621) (lf 13490495621)) (lf 62129454243913) (lf 3539307))) (node (node (node (lf 4630683653) (lf 105558888153099) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275464) (lf 8634112153373526245428) (lf 101166882275464) (lf 101166882275464)) (node (lf 5302214727) (lf 675621313871790100) (lf 5302214727) (lf 5302214727)) (lf 16510632146)) (node (node (lf 2214731789) (lf 119855223881735) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 1035937872303800392) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882121) (lf 936849888703545382) (lf 66526426882121) (lf 66526426882121)) (lf 3178773)) (node (node (lf 88520954929289) (lf 8855337958876459368472) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581247) (lf 128651317035084) (lf 1581247) (lf 1581247)) (lf 1859683) (lf 3342661)) (node (node (lf 15100813465) (lf 94566456328236) (lf 15100813465) (lf 15100813465)) (node (lf 1035937878814244998) (lf 9150666050922397696102) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1071986469458690218) (lf 3424633))) (node (node (node (lf 319495) (lf 109960223096904) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 8855337980866691924032) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 891813891356016662) (lf 53331750395977) (lf 53331750395977)) (lf 17181909238)) (node (node (lf 11879587985) (lf 1117018060974129252) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 9150593976835685220424) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 8781541988576371720240) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 14698143899) (lf 1080947480969527320) (lf 14698143899) (lf 14698143899)) (node (lf 141300197744801) (lf 123153758814294) (lf 141300197744801) (lf 141300197744801)) (lf 57731139018789) (lf 3211601)) (node (node (lf 15235063971) (lf 8634112148975479734316) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 675614717875765256) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574799) (lf 9060401163)))) (node (node (node (node (lf 548869) (lf 900814492534374444) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 98961818484788) (lf 15369412773) (lf 15369412773)) (node (lf 50033081294923) (lf 882780299661443080) (lf 50033081294923) (lf 50033081294923)) (lf 1974385)) (node (node (lf 352267) (lf 128649974611979) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 8412697187890150195264) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 936849888300892192) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3187075)) (node (node (lf 10268876933) (lf 774702703892070424) (lf 10268876933) (lf 10268876933)) (node (lf 135252682408086) (lf 128649974693964) (lf 135252682408086) (lf 135252682408086)) (node (lf 105785658228184424395685918) (lf 12348883032) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375405)) (node (node (lf 6375596055) (lf 9150620972045170425880) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 1026940570264436826) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214782563847118569510) (lf 3391845))) (node (node (node (lf 1335443) (lf 1008905281637974068) (lf 1335443) (lf 1335443)) (node (lf 11879637157) (lf 8486484157588052852788) (lf 11879637157) (lf 11879637157)) (node (lf 5167996997) (lf 693631315408535564) (lf 5167996997) (lf 5167996997)) (lf 1153054011731837104)) (node (node (lf 1302673) (lf 8456421387) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 109956934762568) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 891802893152731172) (lf 52232775721031) (lf 52232775721031)) (lf 3178765)) (node (node (lf 13745439023113) (lf 864774697110732824) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 123153758814284) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 999907975907491910) (lf 6510223393) (lf 6510223393)) (lf 3309887)) (node (node (lf 53330676293649) (lf 8486403088396713525292) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 1035951068054077536) (lf 1630279) (lf 1630279)) (lf 66527500738633) (lf 3375473))) (node (node (node (lf 11074084997) (lf 1008911876090232843) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8855491096656953032756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 720657311219318804) (lf 7449731143) (lf 7449731143)) (lf 8121147479)) (node (node (lf 3288473609) (lf 1035951068658057312) (lf 3288473609) (lf 3288473609)) (node (lf 12953460909) (lf 109959619199048) (lf 12953460909) (lf 12953460909)) (node (lf 53332287234073) (lf 1071957877524906022) (lf 53332287234073) (lf 53332287234073)) (lf 3326229)) (node (node (lf 828750302635278484) (lf 981868287690899480) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953575583) (lf 1008926169741606998) (lf 12953575583) (lf 12953575583)) (lf 7181492323) (lf 3260743)) (node (node (lf 123708011454617) (lf 8265123224305089069100) (lf 123708011454617) (lf 123708011454617)) (node (lf 44535120453701) (lf 1117021358905032810) (lf 44535120453701) (lf 44535120453701)) (lf 16175177963) (lf 3539321))) (node (node (node (lf 1368199) (lf 1026930675263766600) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458404) (lf 981890277923455040) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192777) (lf 101165136936982) (lf 62128917192777) (lf 62128917192777)) (lf 17181909176)) (node (node (lf 1543675923) (lf 1053968763756265483) (lf 1543675923) (lf 1543675923)) (node (lf 12349513892) (lf 9150611991234194735176) (lf 12349513892) (lf 12349513892)) (node (lf 120410617757850) (lf 104465953521726) (lf 120410617757850) (lf 120410617757850)) (lf 3211553)) (node (node (lf 10403094669) (lf 8412697165899917639704) (lf 10403094669) (lf 10403094669)) (node (lf 1153027620231119008) (lf 1080990361923141718) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1603336999258325028) (lf 3342673)) (node (node (lf 55528894275619) (lf 8855491092258906521644) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333810761) (lf 720650713075810312) (lf 57730333810761) (lf 57730333810761)) (lf 69826438324303) (lf 864774700399067160)))) (node (node (node (node (lf 548875) (lf 1008900883591462956) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 1053941275965358132) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 891787498916200456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129454063665)) (node (node (lf 9887652990688889487364) (lf 136347495530507) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449485359) (lf 981890280339488832) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 891800693055733792) (lf 6107619411) (lf 6107619411)) (lf 3318163)) (node (node (lf 10268876933) (lf 7084360455804573614104) (lf 10268876933) (lf 10268876933)) (node (lf 1515701) (lf 1008926169741606988) (lf 1515701) (lf 1515701)) (node (lf 1008928926708908190) (lf 130854232637544) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522861)) (node (node (lf 12819112095) (lf 1080947481909264408) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 1035947769519194202) (lf 55530505183301) (lf 55530505183301)) (lf 1071983720075411622) (lf 3359079))) (node (node (node (lf 872488965) (lf 1053941275965161483) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 981883683269722164) (lf 12416589989) (lf 12416589989)) (node (lf 5436448781) (lf 828753600296828940) (lf 5436448781) (lf 5436448781)) (lf 974947)) (node (node (lf 1433735) (lf 1035947767908483083) (lf 1433735) (lf 1433735)) (node (lf 62125695688749) (lf 1035937872303718472) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232641372183) (lf 828755801064947750) (lf 52232641372183) (lf 52232641372183)) (lf 3293453)) (node (node (lf 48929945346057) (lf 8855301930079440338968) (lf 48929945346057) (lf 48929945346057)) (node (lf 1556634) (lf 1117018059967332428) (lf 1556634) (lf 1556634)) (node (lf 123710025113761) (lf 122052770775128) (lf 123710025113761) (lf 123710025113761)) (lf 3440961)) (node (node (lf 10625756967207516225552) (lf 94563771973676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98530627489893313900199942) (lf 1117015861346893920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630363545429098570) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1035933474257109003) (lf 13221601413) (lf 13221601413)) (node (lf 11611234467) (lf 1080962875072053300) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 999880487445659668) (lf 16040730831) (lf 16040730831)) (lf 16712130791)) (node (node (lf 5436219409) (lf 1117015861950873696) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 8634058121173113978952) (lf 12953460881) (lf 12953460881)) (node (lf 103972048137830297584074776) (lf 91266445148198) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3277079)) (node (node (lf 1269787) (lf 1053925882802569240) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 1080983764853276758) (lf 35738356162593) (lf 35738356162593)) (lf 15369789635) (lf 3490121)) (node (node (lf 2885984291) (lf 8855419034664868462636) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 7674512142180183867400) (lf 48933703852103) (lf 48933703852103)) (lf 16175177901) (lf 3359103))) (node (node (node (lf 79791760533807327459983364) (lf 1080973870792310856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 1053947873035124800) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 999881586957287446) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1720444884563640414)) (node (node (lf 10403094675) (lf 1117019159478976523) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 9150620998433449492552) (lf 12819308711) (lf 12819308711)) (node (lf 191321466421324) (lf 936857586492899398) (lf 191321466421324) (lf 191321466421324)) (lf 3195173)) (node (node (lf 10738679948) (lf 9150566928849641881624) (lf 10738679948) (lf 10738679948)) (node (lf 4765294659) (lf 131949851967574) (lf 4765294659) (lf 4765294659)) (lf 129757741858980) (lf 3227993)) (node (node (lf 10773348923200854310916) (lf 864790089602433076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485877828) (lf 747672310840082440) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132507192090855) (lf 981868287690473479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936877918584843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 981883680853770292) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 129207314768067) (lf 936823496263729160) (lf 129207314768067) (lf 129207314768067)) (lf 1657386792259289136)) (node (node (lf 11611021453) (lf 119855827861590) (lf 11611021453) (lf 11611021453)) (node (lf 4228243495) (lf 8486529200181396406336) (lf 4228243495) (lf 4228243495)) (node (lf 1728659) (lf 87967910264864) (lf 1728659) (lf 1728659)) (lf 3514795)) (node (node (lf 10256524826167014998022) (lf 8043591147639215128600) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16711688377) (lf 1080983764853276748) (lf 16711688377) (lf 16711688377)) (node (lf 122610177917086) (lf 1071964470836527172) (lf 122610177917086) (lf 122610177917086)) (lf 3375413)) (node (node (lf 14966579355) (lf 8043591158634331406380) (lf 14966579355) (lf 14966579355)) (node (lf 13490495683) (lf 9150666044325327929434) (lf 13490495683) (lf 13490495683)) (lf 62129454243941) (lf 3391851))) (node (node (node (lf 1409392645) (lf 98964502642699) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 1008905281033994292) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465227) (lf 999900281742016524) (lf 5436465227) (lf 5436465227)) (lf 1666396739890462770)) (node (node (lf 1695919) (lf 1080983764853276683) (lf 1695919) (lf 1695919)) (node (lf 62125695672337) (lf 109959619117128) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215052822) (lf 855785095410728998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244303)) (node (node (lf 48930482233353) (lf 8265042148516679974936) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956079) (lf 1117019159478976588) (lf 69823350956079) (lf 69823350956079)) (lf 123709957996704) (lf 3178821)) (node (node (lf 106113677910169) (lf 1035922479140929580) (lf 106113677910169) (lf 106113677910169)) (node (lf 127007083520195) (lf 9150666049822886068324) (lf 127007083520195) (lf 127007083520195)) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 7231862348606289805445) (lf 1116998269764829248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772016811) (lf 8043681241621995257920) (lf 15772016811) (lf 15772016811)) (node (lf 14966972615) (lf 738672808166719510) (lf 14966972615) (lf 14966972615)) (lf 1693419988264484952)) (node (node (lf 14026940557) (lf 1035953265466703883) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 8412724213885960978504) (lf 3557187619) (lf 3557187619)) (node (lf 6107521051) (lf 909820590197129258) (lf 6107521051) (lf 6107521051)) (lf 3490073)) (node (node (lf 14698143899) (lf 1008889885857857560) (lf 14698143899) (lf 14698143899)) (node (lf 1441187619047604256) (lf 1035951066443415638) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15504007331) (lf 3375437)) (node (node (lf 6644097059) (lf 9150593961442522431532) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964745) (lf 828744803935240200) (lf 48933166964745) (lf 48933166964745)) (lf 62129856929895) (lf 3473791))) (node (node (node (lf 10268778629) (lf 119855827861580) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 981890277923536960) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353743) (lf 7453250302382673575962) (lf 132506252353743) (lf 132506252353743)) (lf 17249018097)) (node (node (lf 1220629) (lf 1117021358502264843) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 1053952272424058952) (lf 16577405095) (lf 16577405095)) (node (lf 69825498701911) (lf 1071965575314260038) (lf 69825498701911) (lf 69825498701911)) (lf 3227943)) (node (node (lf 2214846491) (lf 8855446045267516456984) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 8634085152666482901082) (lf 13624713411) (lf 13624713411)) (lf 1892455) (lf 3277149)) (node (node (lf 15369281699) (lf 900818887292551220) (lf 15369281699) (lf 15369281699)) (node (lf 114912455614601) (lf 891813890416492552) (lf 114912455614601) (lf 114912455614601)) (lf 132507192058031) (lf 1035911486239457304))))) (node (node (node (node (node (lf 90117) (lf 810742494416699403) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 8855337974269622157364) (lf 11611185285) (lf 11611185285)) (node (lf 114362699792520) (lf 1071957875511640072) (lf 114362699792520) (lf 114362699792520)) (lf 1080995317913600174)) (node (node (lf 7379382255801213173892) (lf 125351037075467) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693907596) (lf 1080969471202082880) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670280) (lf 828753601639006240) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17248821441)) (node (node (lf 10268876947) (lf 136347898544139) (lf 10268876947) (lf 10268876947)) (node (lf 16577257623) (lf 123151745466444) (lf 16577257623) (lf 16577257623)) (node (lf 69825364418591) (lf 114361558171728) (lf 69825364418591) (lf 69825364418591)) (lf 3244331)) (node (node (lf 4228112411) (lf 9150611964845915668504) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 8634103167064992415834) (lf 15235342531) (lf 15235342531)) (lf 108203214782563847118798918) (lf 3490145))) (node (node (node (lf 1204359) (lf 98961147199499) (lf 1204359) (lf 1204359)) (node (lf 1892519) (lf 98964502921268) (lf 1892519) (lf 1892519)) (node (lf 44535388921925) (lf 1071931485487693832) (lf 44535388921925) (lf 44535388921925)) (lf 132507057660081)) (node (node (lf 647199) (lf 131950455947350) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 1035933475868033088) (lf 16040468655) (lf 16040468655)) (node (lf 1720468) (lf 999900283352629284) (lf 1720468) (lf 1720468)) (lf 3260681)) (node (node (lf 711652314142883974) (lf 9150395792063801491480) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622837) (lf 1053965465221333068) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 999907975236354118) (lf 53332690018337) (lf 53332690018337)) (lf 3162431)) (node (node (lf 35736342749209) (lf 900814489246040108) (lf 35736342749209) (lf 35736342749209)) (node (lf 125907571875973) (lf 1026943868799320160) (lf 125907571875973) (lf 125907571875973)) (lf 66527500755017) (lf 3244399))) (node (node (node (lf 4630814725) (lf 981890280943468608) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 8855473082258443518004) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989323) (lf 8191029990041315360788) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 3288473613) (lf 119855828156506) (lf 3288473613) (lf 3288473613)) (node (lf 11879702701) (lf 1053952271081717832) (lf 11879702701) (lf 11879702701)) (node (lf 48934106505241) (lf 101166210547750) (lf 48934106505241) (lf 48934106505241)) (lf 3195157)) (node (node (lf 88520954912905) (lf 9150485864056349065240) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953575599) (lf 1117024657037197388) (lf 12953575599) (lf 12953575599)) (lf 6913040483) (lf 3162439)) (node (node (lf 12953329809) (lf 981879282807259180) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177416278150) (lf 1080990362862747750) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1071986469458493610) (lf 3449251))) (node (node (node (lf 581639) (lf 109960223178824) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 9150485886046581620800) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 936849887629803542) (lf 62127843418185) (lf 62127843418185)) (lf 140754200477880)) (node (node (lf 14027071633) (lf 1117018059967332363) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856916) (lf 1008916276150272072) (lf 169328347856916) (lf 169328347856916)) (node (lf 122060489244874) (lf 96764003287088) (lf 122060489244874) (lf 122060489244874)) (lf 3293467)) (node (node (lf 14698111123) (lf 1116976278525362200) (lf 14698111123) (lf 14698111123)) (node (lf 141300197630113) (lf 1035953265466703958) (lf 141300197630113) (lf 141300197630113)) (lf 1603338648727339076) (lf 3244369)) (node (node (lf 11476983971) (lf 8855473077860397006892) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 7305604282303086018568) (lf 57730333745221) (lf 57730333745221)) (lf 69826572574767) (lf 123154362793995)))) (node (node (node (node (lf 155655) (lf 900814488306286603) (lf 155655) (lf 155655)) (node (lf 15369281669) (lf 981883680853688372) (lf 15369281669) (lf 15369281669)) (node (lf 58829979623499) (lf 882780300735184904) (lf 58829979623499) (lf 58829979623499)) (lf 62129856913489)) (node (node (lf 614411) (lf 131948912148491) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 8634058116775067467840) (lf 3288719403) (lf 3288719403)) (node (lf 8855446076609906933904) (lf 101165807894560) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3195139)) (node (node (lf 12147957909) (lf 774702704563159064) (lf 12147957909) (lf 12147957909)) (node (lf 135252279607446) (lf 131948912230476) (lf 135252279607446) (lf 135252279607446)) (node (lf 123710025195727) (lf 130854232637528) (lf 123710025195727) (lf 123710025195727)) (lf 3391789)) (node (node (lf 6375858207) (lf 1035911485635477528) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 8634112174264247173210) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 3424613))) (node (node (node (lf 1597587) (lf 1008905279020367883) (lf 1597587) (lf 1597587)) (node (lf 12416508069) (lf 8634058110177997701172) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 8781343810401557757964) (lf 42336231399437) (lf 42336231399437)) (lf 1085498367919390896)) (node (node (lf 1433745) (lf 1008926172358901850) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 981894675969966152) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 909817290588504100) (lf 52232775720983) (lf 52232775720983)) (lf 3195149)) (node (node (lf 48929945346069) (lf 8265006119719660945432) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622809) (lf 1035953265466703948) (lf 16711622809) (lf 16711622809)) (node (lf 53332287299617) (lf 8781650087062056714310) (lf 53332287299617) (lf 53332287299617)) (lf 3350935)) (node (node (lf 10625612834976808763408) (lf 8633977040986658373676) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 47834058006599) (lf 1053965466563592288) (lf 47834058006599) (lf 47834058006599)) (lf 66528037642313) (lf 3408241))) (node (node (node (lf 13221568645) (lf 1026926277217255488) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 9150639001836842729524) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448523) (lf 828753600833699860) (lf 14027448523) (lf 14027448523)) (lf 8523800679)) (node (node (lf 5435957257) (lf 1035951066443415563) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 8265123239698251857992) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 891803991590617126) (lf 66526963769369) (lf 66526963769369)) (lf 3162391)) (node (node (lf 828746454143238280) (lf 1008889885857775640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564847) (lf 1026940568519524438) (lf 1564847) (lf 1564847)) (lf 6913024067) (lf 3293511)) (node (node (lf 8265006124671624741008) (lf 8412697176895033917484) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 48933166964805) (lf 1117024657439916144) (lf 48933166964805) (lf 48933166964805)) (lf 15906726117) (lf 3187075))) (node (node (node (lf 1630343) (lf 1035937874518523976) (lf 1630343) (lf 1630343)) (node (lf 1351106279510458380) (lf 1008911876090331200) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553310987325458780586000) (lf 891795195497594902) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105581)) (node (node (lf 1812111379) (lf 1080990363466727526) (lf 1812111379) (lf 1812111379)) (node (lf 12349513876) (lf 1026930674659786824) (lf 12349513876) (lf 12349513876)) (node (lf 794715) (lf 909834889216999492) (lf 794715) (lf 794715)) (lf 3244321)) (node (node (lf 10805747853) (lf 8486484142194890063896) (lf 10805747853) (lf 10805747853)) (node (lf 1153027620231053472) (lf 1117019159478976598) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1603338648727093284) (lf 3359063)) (node (node (lf 55528894341157) (lf 1053936879261270060) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 720650714149552136) (lf 48933703852041) (lf 48933703852041)) (lf 69826438291535) (lf 900803497418096664)))) (node (node (node (node (lf 286739) (lf 1008900880973791243) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1080962874132234292) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 8191246156226359771144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1657386792662138960)) (node (node (lf 9887797105876965343236) (lf 8456339463) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 5839151123) (lf 891800694129475616) (lf 5839151123) (lf 5839151123)) (lf 3326211)) (node (node (lf 1220741) (lf 7379508360984463310872) (lf 1220741) (lf 1220741)) (node (lf 12416622745) (lf 1026940568519524428) (lf 12416622745) (lf 12416622745)) (node (lf 123160269373598) (lf 891820484265033796) (lf 123160269373598) (lf 123160269373598)) (lf 3178801)) (node (node (lf 14966595743) (lf 1116976278928293912) (lf 14966595743) (lf 14966595743)) (node (lf 11953832472922519257092) (lf 8855491117547673960538) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1108012517094375590) (lf 3424615))) (node (node (node (lf 1409359877) (lf 1080962874132037643) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 8412724202890844700724) (lf 11879620745) (lf 11879620745)) (node (lf 5167947789) (lf 882806691430170636) (lf 5167947789) (lf 5167947789)) (lf 974899)) (node (node (lf 1695879) (lf 1053962166686400519) (lf 1695879) (lf 1695879)) (node (lf 62126769446959) (lf 1053952271081635912) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151174) (lf 765703203097755686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326221)) (node (node (lf 18143619751945) (lf 9150449835259330035736) (lf 18143619751945) (lf 18143619751945)) (node (lf 12752076954) (lf 125352782102604) (lf 12752076954) (lf 12752076954)) (node (lf 141302345490593) (lf 1071978764487606360) (lf 141302345490593) (lf 141302345490593)) (lf 3473729)) (node (node (lf 10625756967207516176400) (lf 981879282807177260) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 98531217785703672605851654) (lf 8855473108646722584676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1630363545429098538) (lf 3539313))) (node (node (node (lf 11074183301) (lf 1053947873035026443) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 1116991672091082804) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 828750302432985110) (lf 13893198023) (lf 13893198023)) (lf 2040055)) (node (node (lf 9731940489) (lf 1117015860944044043) (lf 9731940489) (lf 9731940489)) (node (lf 16174817457) (lf 8855419050058031251528) (lf 16174817457) (lf 16174817457)) (node (lf 12691900407449987383320) (lf 1071947978161979430) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293463)) (node (node (lf 1270031589404983306) (lf 1116976278525280280) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 175926223028272) (lf 1117012562409111638) (lf 175926223028272) (lf 175926223028272)) (lf 15369789603) (lf 3162443)) (node (node (lf 3422855203) (lf 9150566939844758159404) (lf 3422855203) (lf 3422855203)) (node (lf 57729796874311) (lf 666607517547266056) (lf 57729796874311) (lf 57729796874311)) (lf 15906676909) (lf 3383707))) (node (node (node (lf 9740205138888510980100) (lf 1117002667811340360) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577771) (lf 1080969471202000960) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461164236816) (lf 82470352125974) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1720444884563640382)) (node (node (lf 14161191059) (lf 126452897923174) (lf 14161191059) (lf 14161191059)) (node (lf 12819308695) (lf 1035937873914544200) (lf 12819308695) (lf 12819308695)) (node (lf 1826911) (lf 108863999901766) (lf 1826911) (lf 1826911)) (lf 3227941)) (node (node (lf 10335977612) (lf 981868290106933272) (lf 10335977612) (lf 10335977612)) (node (lf 5033730115) (lf 136347898544214) (lf 5033730115) (lf 5033730115)) (lf 125909249589412) (lf 3277145)) (node (node (lf 10773348927599370608644) (lf 8043645206227906461748) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 99135754527523827993837576) (lf 7305676339897124077576) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 132507192090831) (lf 981868290710913048)))) (node (node (node (node (lf 1106053) (lf 1116987274648551468) (lf 1106053) (lf 1106053)) (node (lf 1324114368627269638) (lf 1008905279020646452) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 119860593516738) (lf 999873890375893000) (lf 119860593516738) (lf 119860593516738)) (lf 132507192107185)) (node (node (lf 11610988677) (lf 123154362794070) (lf 11610988677) (lf 11610988677)) (node (lf 7449468967) (lf 8634103152771341254720) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 828753601907441700) (lf 14698569923) (lf 14698569923)) (lf 3383707)) (node (node (lf 84023517438318590189256710) (lf 8264952076524132401176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515673) (lf 1117012562409111628) (lf 1515673) (lf 1515673)) (node (lf 1843297) (lf 909835982286176326) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 12819095703) (lf 8633886968994110799916) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 1080983765792981082) (lf 125907571876035) (lf 125907571876035)) (lf 66527500755045) (lf 3441003))) (node (node (node (lf 2483134469) (lf 900825487650652224) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 8634103146174271488052) (lf 101166882275492) (lf 101166882275492)) (node (lf 5436465223) (lf 891789699013197836) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 927837191354318982) (lf 1117012562409111559) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62126769446929) (lf 981894675970048072) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348809) (lf 882806693175001126) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 10330573015638421454856) (lf 8412616101106624823320) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 69823350956063) (lf 126452293746764) (lf 69823350956063) (lf 69823350956063)) (lf 140752589668512) (lf 3195205)) (node (node (lf 123708011454623) (lf 1053936877918847020) (lf 123708011454623) (lf 123708011454623)) (node (lf 127007486189767) (lf 1080989263351119972) (lf 127007486189767) (lf 127007486189767)) (lf 131407411765419) (lf 3252619))) (node (node (node (lf 1105927) (lf 1116998268757737483) (lf 1105927) (lf 1105927)) (node (lf 15771984035) (lf 8412616123096857378880) (lf 15771984035) (lf 15771984035)) (node (lf 16040714439) (lf 828753600967917590) (lf 16040714439) (lf 16040714439)) (lf 206716307161192)) (node (node (lf 10805715081) (lf 1053967664244621323) (lf 10805715081) (lf 10805715081)) (node (lf 3557187603) (lf 8486511190180933402696) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1071957878195994672) (lf 52232909840411) (lf 52232909840411)) (lf 3162395)) (node (node (lf 1269907) (lf 1026904284635775000) (lf 1269907) (lf 1269907)) (node (lf 175926222913568) (lf 1053965465221333078) (lf 175926222913568) (lf 175926222913568)) (lf 15772442819) (lf 3391821)) (node (node (lf 3422904355) (lf 1008900882987483180) (lf 3422904355) (lf 3422904355)) (node (lf 57729259986953) (lf 7305586267904576503816) (lf 57729259986953) (lf 57729259986953)) (lf 69826572574827) (lf 3539327))) (node (node (node (lf 13490004101) (lf 119852807847947) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577741) (lf 1008911876090413120) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 909828290133966874) (lf 132506252353737) (lf 132506252353737)) (lf 17249018081)) (node (node (lf 29138736029715) (lf 128651317035019) (lf 29138736029715) (lf 29138736029715)) (node (lf 16577405079) (lf 9150666034429723279432) (lf 16577405079) (lf 16577405079)) (node (lf 52232909938767) (lf 936859785516154954) (lf 52232909938767) (lf 52232909938767)) (lf 3260711)) (node (node (lf 2214846487) (lf 9150593950447406153752) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 8855446081551400173658) (lf 14161584323) (lf 14161584323)) (lf 61029942616135) (lf 3211615)) (node (node (lf 99517413499043) (lf 8043681235024925491252) (lf 99517413499043) (lf 99517413499043)) (node (lf 114912455598217) (lf 936849886690279432) (lf 114912455598217) (lf 114912455598217)) (lf 131407411994831) (lf 1035911484024225803))))) (node (node (node (node (node (lf 155653) (lf 864785690750451723) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 9150485879449511854132) (lf 15369347237) (lf 15369347237)) (node (lf 114362699776136) (lf 7305766411889671651336) (lf 114362699776136) (lf 114362699776136)) (lf 1080995317645164718)) (node (node (lf 106507) (lf 126452897726540) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 105561572687936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322158224) (lf 747685504979615776) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1157561459784024256)) (node (node (lf 12147925139) (lf 6641602569237720039448) (lf 12147925139) (lf 12147925139)) (node (lf 104465954029718) (lf 125351037157452) (lf 104465954029718) (lf 104465954029718)) (node (lf 105784551419033653416149022) (lf 1071971072872398928) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260715)) (node (node (lf 6375596059) (lf 1026904286380720152) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 8855464095949909688410) (lf 14161633475) (lf 14161633475)) (lf 108203214782563847118798886) (lf 3514795))) (node (node (node (lf 1335431) (lf 98961818288139) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 8265123228703135580212) (lf 15503515811) (lf 15503515811)) (node (lf 5436448843) (lf 6272586616372495335436) (lf 5436448843) (lf 5436448843)) (lf 141303419117745)) (node (node (lf 81605370723245044590002182) (lf 136348502523990) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8855491103254022799424) (lf 11745452199) (lf 11745452199)) (node (lf 14094467220) (lf 101166076461092) (lf 14094467220) (lf 14094467220)) (lf 3293449)) (node (node (lf 1253401) (lf 810731504266543128) (lf 1253401) (lf 1253401)) (node (lf 136901614280857) (lf 1080987063388209228) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332689952801) (lf 108858631192646) (lf 53332689952801) (lf 53332689952801)) (lf 3244351)) (node (node (lf 35736342700049) (lf 8043681230626878980140) (lf 35736342700049) (lf 35736342700049)) (node (lf 15369543813) (lf 8855473106447699329120) (lf 15369543813) (lf 15369543813)) (lf 66528037642341) (lf 3285391))) (node (node (node (lf 9463472261) (lf 981890277923356683) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 9150620987438333214772) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 675621314945531924) (lf 7449731147) (lf 7449731147)) (lf 8523817079)) (node (node (lf 5435957261) (lf 1026943869403299936) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 1080973869248593992) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882073) (lf 999900283486847014) (lf 66526426882073) (lf 66526426882073)) (lf 3227925)) (node (node (lf 6789122479188201341064) (lf 900803496814116888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953575583) (lf 131949851967564) (lf 12953575583) (lf 12953575583)) (lf 7181475939) (lf 3211591)) (node (node (lf 15100813457) (lf 1008900880974135340) (lf 15100813457) (lf 15100813457)) (node (lf 1035941177349128326) (lf 1117019159881777254) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1062978719843958954) (lf 3473785))) (node (node (node (lf 1122439) (lf 981894678989979720) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 900825487046672448) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 101165136805910) (lf 62128917192781) (lf 62128917192781)) (lf 140754200477880)) (node (node (lf 14027202705) (lf 125353386295396) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 8486529204579442917448) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122060489244826) (lf 1071953475720249392) (lf 122060489244826) (lf 122060489244826)) (lf 3326235)) (node (node (lf 10805797013) (lf 83571340132376) (lf 10805797013) (lf 10805797013)) (node (lf 869299194036617376) (lf 1080989262411497558) (lf 869299194036617376) (lf 869299194036617376)) (lf 1603338648727339044) (lf 3260753)) (node (node (lf 1017906985415508131) (lf 9150620983040286703660) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 48933166948361) (lf 828750301493461000) (lf 48933166948361) (lf 48933166948361)) (lf 69826438324327) (lf 810731499300257799)))) (node (node (node (node (lf 548871) (lf 94563100622859) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 1008905279020564532) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 7453376393276635529224) (lf 58829979639883) (lf 58829979639883)) (lf 62129856913457)) (node (node (lf 1155085) (lf 136347495530503) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8855419045659984740416) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898621072) (lf 999900283084193824) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3227907)) (node (node (lf 1253525) (lf 8043555118842196099096) (lf 1253525) (lf 1253525)) (node (lf 135252682260630) (lf 136347495612492) (lf 135252682260630) (lf 135252682260630)) (node (lf 123710025195679) (lf 122058139566174) (lf 123710025195679) (lf 123710025195679)) (lf 3440941)) (node (node (lf 10805829787) (lf 9150638986443679940632) (lf 10805829787) (lf 10805829787)) (node (lf 55530236715075) (lf 8855473103149164445786) (lf 55530236715075) (lf 55530236715075)) (lf 1108016365720846534) (lf 3457381))) (node (node (node (lf 1597603) (lf 1026919677798285323) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 8855419039062914973748) (lf 11879637129) (lf 11879637129)) (node (lf 5436448837) (lf 7453223273088327909388) (lf 5436448837) (lf 5436448837)) (lf 1153054011731607728)) (node (node (lf 1695889) (lf 1008926169741606923) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1008916274136842312) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 936838888352776228) (lf 48934106488855) (lf 48934106488855)) (lf 3244301)) (node (node (lf 18143619768329) (lf 8412580072309605793816) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819194011) (lf 1053967664244621388) (lf 12819194011) (lf 12819194011)) (node (lf 12986944728738332016672) (lf 999913472794493008) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3375425)) (node (node (lf 10625756950164884619280) (lf 9150485875051465343020) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56630687899719) (lf 9150666047623862812768) (lf 56630687899719) (lf 56630687899719)) (lf 1925227) (lf 3441009))) (node (node (node (lf 10000375941) (lf 1026926274868150283) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 1053941277307781172) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 101165002588180) (lf 14027448519) (lf 14027448519)) (lf 8523800663)) (node (node (lf 3288604689) (lf 1053965465221333003) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 8412697192288196706376) (lf 16174686381) (lf 16174686381)) (node (lf 66526426767385) (lf 891803992664358950) (lf 66526426767385) (lf 66526426767385)) (lf 3211543)) (node (node (lf 828750302635278472) (lf 1026904284635693080) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564831) (lf 1035947767908483158) (lf 1564831) (lf 1564831)) (lf 15504023779) (lf 3342663)) (node (node (lf 1335331) (lf 8486484153190006341676) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 7305541231908302716936) (lf 57729259987013) (lf 57729259987013)) (lf 15906726061) (lf 3219847))) (node (node (node (lf 1122313) (lf 1035937872303685643) (lf 1122313) (lf 1122313)) (node (lf 1351104630041640972) (lf 1026926274868248640) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901283135817486237712) (lf 8191246163922941165590) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2097388)) (node (node (lf 1812127763) (lf 1080990361923141643) (lf 1812127763) (lf 1812127763)) (node (lf 101167217803412) (lf 8634112164368642523208) (lf 101167217803412) (lf 101167217803412)) (node (lf 745549) (lf 936856486981271620) (lf 745549) (lf 745549)) (lf 3277089)) (node (node (lf 87971266199692) (lf 8634058094784834912280) (lf 87971266199692) (lf 87971266199692)) (node (lf 1153027619828400288) (lf 126452293746774) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 125909316706469) (lf 3424599)) (node (node (lf 55528894275589) (lf 1080958477025542188) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874249) (lf 7305649318299359805448) (lf 57729796874249) (lf 57729796874249)) (lf 110620845065368920025317422) (lf 83571944030232)))) (node (node (node (node (lf 548883) (lf 1026915279751708683) (lf 548883) (lf 548883)) (node (lf 1324083581831888902) (lf 1116991671688069172) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 129206509461699) (lf 891787499989942280) (lf 129206509461699) (lf 129206509461699)) (lf 1657386792662138928)) (node (node (lf 81000834017446539126980612) (lf 9060728908) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243499) (lf 8634085138372831739968) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 909815091565248544) (lf 1794259) (lf 1794259)) (lf 3449251)) (node (node (lf 1482901) (lf 810731500911099928) (lf 1482901) (lf 1482901)) (node (lf 1581241) (lf 1035947767908483148) (lf 1581241) (lf 1581241)) (node (lf 1008928926708908190) (lf 891820485338775620) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211569)) (node (node (lf 10671579287) (lf 7379508371979579588652) (lf 10671579287) (lf 10671579287)) (node (lf 11953940559313576148996) (lf 9150639022727563657306) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1108016365720617126) (lf 3457383))) (node (node (node (lf 2483101701) (lf 1116991672695062580) (lf 2483101701) (lf 2483101701)) (node (lf 12416491657) (lf 8634085131775761973300) (lf 12416491657) (lf 12416491657)) (node (lf 12248998395249496195084) (lf 909828289194442764) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 811059)) (node (node (lf 1433759) (lf 1053962166686400523) (lf 1433759) (lf 1433759)) (node (lf 35737416605713) (lf 1080973869248512072) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511432038939215151126) (lf 828759099599880230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 48930482233365) (lf 900803493458673688) (lf 48930482233365) (lf 48930482233365)) (node (lf 1392794) (lf 1053968763756265548) (lf 1392794) (lf 1392794)) (node (lf 141302345375905) (lf 130849266532440) (lf 141302345375905) (lf 141302345375905)) (lf 3522881)) (node (node (lf 12953329823) (lf 1008900880974053420) (lf 12953329823) (lf 12953329823)) (node (lf 98531217821732469624815622) (lf 9150621013826612281444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1630363545428901930) (lf 3359091))) (node (node (node (lf 13221666949) (lf 1080969472745799744) (lf 13221666949) (lf 13221666949)) (node (lf 15772000427) (lf 900825483691229248) (lf 15772000427) (lf 15772000427)) (node (lf 14966972619) (lf 720658409657204758) (lf 14966972619) (lf 14966972619)) (lf 2023655)) (node (node (lf 10805715085) (lf 123154363039840) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 9150566955237920948296) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 1071947978162110502) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 10404368998033136959498) (lf 83571340050456) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 175926223028256) (lf 119855223881814) (lf 175926223028256) (lf 175926223028256)) (lf 15772475619) (lf 3195211)) (node (node (lf 2886000675) (lf 981879285223211052) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 666607518621007880) (lf 44535120453641) (lf 44535120453641)) (lf 1080994218402152620) (lf 3408255))) (node (node (node (lf 9740205143286557491204) (lf 109960223506504) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 1116998268757835840) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573321) (lf 738675007189975066) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884563509310)) (node (node (lf 10403111059) (lf 126452293746699) (lf 10403111059) (lf 10403111059)) (node (lf 16577454265) (lf 8855491107652069310536) (lf 16577454265) (lf 16577454265)) (node (lf 53332690034775) (lf 999907981276201030) (lf 53332690034775) (lf 53332690034775)) (lf 3162407)) (node (node (lf 10738630796) (lf 8412724187497681911832) (lf 10738630796) (lf 10738630796)) (node (lf 5033746499) (lf 8412724223781565628506) (lf 5033746499) (lf 5033746499)) (lf 1062975421309026468) (lf 3391835)) (node (node (lf 11611185315) (lf 864790092957876276) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614661) (lf 7305703361494888349704) (lf 114912455614661) (lf 114912455614661)) (lf 132507192090799) (lf 1008889888475185176)))) (node (node (node (node (lf 1204357) (lf 1116987273641295883) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 1026919677798563892) (lf 1368227) (lf 1368227)) (node (lf 128656686538946) (lf 74773770731528) (lf 128656686538946) (lf 128656686538946)) (lf 141303419363537)) (node (node (lf 94567664820356) (lf 125353386082390) (lf 94567664820356) (lf 94567664820356)) (node (lf 7449600047) (lf 1026926276613275712) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 747687704002871332) (lf 14698569875) (lf 14698569875)) (lf 3178761)) (node (node (lf 10256777031044682629126) (lf 8412526029114077249560) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2039993) (lf 119855223881804) (lf 2039993) (lf 2039993)) (node (lf 6510338129) (lf 909835983359918150) (lf 6510338129) (lf 6510338129)) (lf 3424565)) (node (node (lf 14966579351) (lf 7379562415175108132908) (lf 14966579351) (lf 14966579351)) (node (lf 15369543875) (lf 1117012562812010586) (lf 15369543875) (lf 15369543875)) (lf 57731273498697) (lf 3457387))) (node (node (node (lf 4630618117) (lf 105562176585792) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 8855464075059188760628) (lf 96768164659336) (lf 96768164659336)) (node (lf 6376005711) (lf 909804097522712588) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 1187857) (lf 1117012563415990362) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 1008916274136924232) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769431) (lf 891813892429758502) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 88520954929301) (lf 8486403077401597247512) (lf 88520954929301) (lf 88520954929301)) (node (lf 1432179870104141854) (lf 1080992560946430028) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 1153045214564843680) (lf 3227973)) (node (node (lf 10805780625) (lf 1080958476085723180) (lf 10805780625) (lf 10805780625)) (node (lf 927851487757353094) (lf 8855491124144743727206) (lf 927851487757353094) (lf 927851487757353094)) (lf 129207851638955) (lf 3375481))) (node (node (node (lf 73735) (lf 105562176995392) (lf 73735) (lf 73735)) (node (lf 1053937981860438178) (lf 8486403099391829803072) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16040845519) (lf 747680007421476886) (lf 16040845519) (lf 16040845519)) (lf 206716307161176)) (node (node (lf 11879456905) (lf 1080989263955099748) (lf 11879456905) (lf 11879456905)) (node (lf 1482805) (lf 8634085142770878251080) (lf 1482805) (lf 1482805)) (node (lf 12765570287405265141786) (lf 891809489148756016) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195163)) (node (node (lf 14698111123) (lf 1035911484024733720) (lf 14698111123) (lf 14698111123)) (node (lf 106115691323553) (lf 1080987063388209238) (lf 106115691323553) (lf 106115691323553)) (lf 15772442787) (lf 3490125)) (node (node (lf 11208532131) (lf 8634103141776224976940) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 675614716802023432) (lf 48933703852101) (lf 48933703852101)) (lf 69826572574823) (lf 83571943604235))) (node (node (node (lf 10268844169) (lf 123154362794060) (lf 10268844169) (lf 10268844169)) (node (lf 130303739076749) (lf 1026926274868330560) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085524113) (lf 101165405372442) (lf 123709085524113) (lf 123709085524113)) (lf 17249018049)) (node (node (lf 29138736029701) (lf 1117024658043895920) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819161239) (lf 1080973870188331080) (lf 12819161239) (lf 12819161239)) (node (lf 69825364451415) (lf 999910180299456586) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 4228128799) (lf 1008889887871205400) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 9150593986731289870426) (lf 15235326147) (lf 15235326147)) (lf 61029942616103) (lf 3244383)) (node (node (lf 125905692565667) (lf 8265042163909842763828) (lf 125905692565667) (lf 125905692565667)) (node (lf 114362699792580) (lf 101164197281800) (lf 114362699792580) (lf 114362699792580)) (lf 131407411994799) (lf 1080947482513244184))))) (node (node (node (node (node (lf 286725) (lf 900814488306286599) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 900818889976905780) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 7305793433487435923464) (lf 1663051) (lf 1663051)) (lf 1076488969238724782)) (node (node (lf 221195) (lf 126450682920971) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 8265123235300205346880) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080978823360086160) (lf 792721501253402656) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3162371)) (node (node (lf 1220755) (lf 7379472332187444281368) (lf 1220755) (lf 1220755)) (node (lf 135252682408102) (lf 126450683002956) (lf 135252682408102) (lf 135252682408102)) (node (lf 105785658228184424664121374) (lf 122058139484248) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309867)) (node (node (lf 4228112407) (lf 8855473066865280729112) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 9150612001129799385178) (lf 15235375299) (lf 15235375299)) (lf 108203214755541699262988326) (lf 3375461))) (node (node (node (lf 1597575) (lf 981883680853491723) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 8412697181293080428596) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 7453178237092054122508) (lf 44535388921869) (lf 44535388921869)) (lf 1153054011731837136)) (node (node (lf 1187975) (lf 9060728918) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1080969472141819968) (lf 12819226795) (lf 12819226795)) (node (lf 1605780) (lf 1071957877390688292) (lf 1605780) (lf 1605780)) (lf 3326217)) (node (node (lf 18143619768341) (lf 7379562404179991855128) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526425) (lf 1117015860944044108) (lf 12953526425) (lf 12953526425)) (node (lf 6510288977) (lf 1071965570348023878) (lf 6510288977) (lf 6510288977)) (lf 3277119)) (node (node (lf 53330676293657) (lf 8265042159511796252716) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026930679425286276) (lf 9150621011627589025888) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129454227529) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1008911878707740736) (lf 10000343173) (lf 10000343173)) (node (lf 10994466657705893576714) (lf 1035926878798266420) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 720657310145576980) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 2214731785) (lf 1026943867054456843) (lf 2214731785) (lf 2214731785)) (node (lf 16174686383) (lf 1117002666804428872) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769417) (lf 101166210678822) (lf 66526963769417) (lf 66526963769417)) (lf 3277077)) (node (node (lf 720660063086346376) (lf 83568655695896) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953575599) (lf 136347898544204) (lf 12953575599) (lf 12953575599)) (lf 6778806339) (lf 3227975)) (node (node (lf 15101075617) (lf 94566456410156) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 9150666053121420951658) (lf 1646665) (lf 1646665)) (lf 1071985919098699946) (lf 3506553))) (node (node (node (lf 1237127) (lf 1008916276754251848) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 105558888251456) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418129) (lf 999900282413105174) (lf 62127843418129) (lf 62127843418129)) (lf 16712122552)) (node (node (lf 1204243) (lf 125352782102539) (lf 1204243) (lf 1204243)) (node (lf 169328347742228) (lf 8855464086054305038408) (lf 169328347742228) (lf 169328347742228)) (node (lf 122060489179290) (lf 999903583229689918) (lf 122060489179290) (lf 122060489179290)) (lf 3178785)) (node (node (lf 10805797005) (lf 8265123213309972791320) (lf 10805797005) (lf 10805797005)) (node (lf 1153027620231119024) (lf 125352782102614) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 13134550210374361710628) (lf 3293521)) (node (node (lf 1351717) (lf 1035922480751755308) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 7305631303900850290696) (lf 57729259970569) (lf 57729259970569)) (lf 61030076833839) (lf 810731499300257803)))) (node (node (node (node (lf 155659) (lf 981879282806915083) (lf 155659) (lf 155659)) (node (lf 125906229436549) (lf 1035926877187440692) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 7674737322161552801800) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856716849)) (node (node (lf 42334217707533) (lf 136348502523980) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228259887) (lf 9150566950839874437184) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 101165808025632) (lf 1728595) (lf 1728595)) (lf 3260675)) (node (node (lf 99516071190661) (lf 9150359763266782461976) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526453) (lf 8456421452) (lf 12953526453) (lf 12953526453)) (node (lf 123160269373646) (lf 1071978769453793374) (lf 123160269373646) (lf 123160269373646)) (lf 3457325)) (node (node (lf 10805829783) (lf 9150666008041444212760) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 9150621008329054142554) (lf 55530505150531) (lf 55530505150531)) (lf 1108016365720846502) (lf 3539301))) (node (node (node (lf 873787397950718084) (lf 1035926877187244043) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416508041) (lf 9150566944242804670516) (lf 12416508041) (lf 12416508041)) (node (lf 44535388872717) (lf 738667310608580620) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011597390000)) (node (node (lf 1302663) (lf 1026940568519524363) (lf 1302663) (lf 1302663)) (node (lf 35737416622125) (lf 1026930672914759752) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 999889283538681892) (lf 47834326425623) (lf 47834326425623)) (lf 3260685)) (node (node (lf 48930482233367) (lf 8486367048604578218008) (lf 48930482233367) (lf 48930482233367)) (node (lf 1556650) (lf 1080989262411497548) (lf 1556650) (lf 1556650)) (node (lf 141302345490641) (lf 114356189331536) (lf 141302345490641) (lf 141302345490641)) (lf 3408193)) (node (node (lf 10625756967207516225560) (lf 900814491930394668) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 56630687883331) (lf 1080987064327864416) (lf 56630687883331) (lf 56630687883331)) (lf 61030076604459) (lf 3457393))) (node (node (node (lf 11074117765) (lf 1035933476472012864) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 9150666023434607001652) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 8191246162823429537812) (lf 14966989007) (lf 14966989007)) (lf 7986798679)) (node (node (lf 5436088337) (lf 1080987064931844192) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607917) (lf 8486484168583169130568) (lf 132504104607917) (lf 132504104607917)) (node (lf 12691792317210438467608) (lf 999890383050309670) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227927)) (node (node (lf 828750302635262088) (lf 1035911484024651800) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1581121) (lf 1053962166686400598) (lf 1581121) (lf 1581121)) (lf 15772459235) (lf 3457353)) (node (node (lf 2617548835) (lf 8634058105779951190060) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 828743704423596040) (lf 40136939708425) (lf 40136939708425)) (lf 16175177957) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 1053952273028038728) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351106279510409228) (lf 1035933474257207360) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901350691461298487312) (lf 891795196571336726) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 69826438225983)) (node (node (lf 10134659219) (lf 1117019160485757030) (lf 10134659219) (lf 10134659219)) (node (lf 12148048020) (lf 8855473093253559795784) (lf 12148048020) (lf 12148048020)) (node (lf 794701) (lf 107764488405060) (lf 794701) (lf 794701)) (lf 3326241)) (node (node (lf 10738679956) (lf 8855419023669752184856) (lf 10738679956) (lf 10738679956)) (node (lf 1597507) (lf 1080992560946430038) (lf 1597507) (lf 1597507)) (lf 129757741859012) (lf 3178841)) (node (node (lf 10773348927599370608674) (lf 7379562419573154644020) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57730333745161) (lf 828753600028393480) (lf 57730333745161) (lf 57730333745161)) (lf 110621361574202983892762670) (lf 83571944112152)))) (node (node (node (node (lf 548899) (lf 1035922479140667403) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 98964502839348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 936823495189987336) (lf 129207314800843) (lf 129207314800843)) (lf 1657386792661942320)) (node (node (lf 9887797121270329483274) (lf 119852807929863) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449468971) (lf 1008911878103760960) (lf 7449468971) (lf 7449468971)) (node (lf 1728707) (lf 999887084515426336) (lf 1728707) (lf 1728707)) (lf 3482023)) (node (node (lf 1237015) (lf 810731501582188568) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1053962166686400588) (lf 12953526425) (lf 12953526425)) (node (lf 123160269275294) (lf 107759119564868) (lf 123160269275294) (lf 123160269275294)) (lf 3260721)) (node (node (lf 12819095707) (lf 810742496027377708) (lf 12819095707) (lf 12819095707)) (node (lf 11953940561512800755716) (lf 1053962168028708954) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 9076870067985174806694) (lf 3359083))) (node (node (node (lf 4630585349) (lf 1116991671687872523) (lf 4630585349) (lf 4630585349)) (node (lf 12416589961) (lf 8855446060660679245876) (lf 12416589961) (lf 12416589961)) (node (lf 1695823) (lf 936849886958714892) (lf 1695823) (lf 1695823)) (lf 679987)) (node (node (lf 1695903) (lf 1080983764853276679) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 1117002666804346952) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 8781442903887011250214) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211535)) (node (node (lf 48929945329673) (lf 900803494129762328) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 1080990361923141708) (lf 1564735) (lf 1564735)) (lf 140752589668560) (lf 3547567)) (node (node (lf 15100813471) (lf 1026915279751970860) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 1035953267077333092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1630361895557480490) (lf 3391859))) (node (node (node (lf 13221798021) (lf 1080969471201902603) (lf 13221798021) (lf 13221798021)) (node (lf 11745452195) (lf 900825484362317888) (lf 11745452195) (lf 11745452195)) (node (lf 16040714443) (lf 720658410730946582) (lf 16040714443) (lf 16040714443)) (lf 2039929)) (node (node (lf 11879456909) (lf 1035953267681312868) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 981894678385999944) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087627) (lf 101166479114282) (lf 6376087627) (lf 6376087627)) (lf 3424537)) (node (node (lf 1302683) (lf 981868287690981400) (lf 1302683) (lf 1302683)) (node (lf 1441187619047604256) (lf 1026943867054456918) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15504007363) (lf 3244363)) (node (node (lf 3422871587) (lf 8486511174787770613804) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745223) (lf 6493929528659879837704) (lf 57730333745223) (lf 57730333745223)) (lf 1957999) (lf 3441023))) (node (node (node (lf 9740205143287027277830) (lf 119852807847943) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739125901) (lf 105561572606016) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595529) (lf 828753601236353050) (lf 132505178595529) (lf 132505178595529)) (lf 1720444884026638398)) (node (node (lf 14161207443) (lf 1080992560946429963) (lf 14161207443) (lf 14161207443)) (node (lf 12416508055) (lf 9150639012831959007304) (lf 12416508055) (lf 12416508055)) (node (lf 69825498701915) (lf 108864000032838) (lf 69825498701915) (lf 69825498701915)) (lf 3211559)) (node (node (lf 1302559) (lf 8634085116382599184408) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 8486511200076538052698) (lf 13356277955) (lf 13356277955)) (lf 129757741613220) (lf 3539291)) (node (node (lf 12148056227) (lf 900818886621462580) (lf 12148056227) (lf 12148056227)) (node (lf 110514274869385) (lf 792708307113869320) (lf 110514274869385) (lf 110514274869385)) (lf 132507192058063) (lf 1026904286984699928)))) (node (node (node (node (lf 1335429) (lf 864790088797028363) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 1053941275965440052) (lf 15503515811) (lf 15503515811)) (node (lf 128657491869899) (lf 1071931485487562760) (lf 128657491869899) (lf 128657491869899)) (lf 141303419363505)) (node (node (lf 253969) (lf 126452897726550) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 8634112159970596012096) (lf 11879702699) (lf 11879702699)) (node (lf 14161584277) (lf 792723700276658212) (lf 14161584277) (lf 14161584277)) (lf 3211529)) (node (node (lf 10268893331) (lf 8486313005409049673752) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 1026943867054456908) (lf 16711622809) (lf 16711622809)) (node (lf 6510338081) (lf 936857580050448454) (lf 6510338081) (lf 6510338081)) (lf 3473717)) (node (node (lf 14966841503) (lf 8043645201829859950636) (lf 14966841503) (lf 14966841503)) (node (lf 15369576645) (lf 8486529217773582450784) (lf 15369576645) (lf 15369576645)) (lf 66528037642343) (lf 3506539))) (node (node (node (lf 2483200005) (lf 105562176667712) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 1026919679543509044) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449747535) (lf 828744804740546580) (lf 7449747535) (lf 7449747535)) (lf 1859795)) (node (node (lf 1140957193) (lf 1117012562409111563) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 1026930672914841672) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287348761) (lf 909828290939273254) (lf 53332287348761) (lf 53332287348761)) (lf 3326223)) (node (node (lf 84122774184073) (lf 8633977029991542095896) (lf 84122774184073) (lf 84122774184073)) (node (lf 1432213954964602910) (lf 1117021358502264908) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 140752589553824) (lf 3260741)) (node (node (lf 12953329817) (lf 1116987273641558060) (lf 12953329817) (lf 12953329817)) (node (lf 8486430125394151096454) (lf 9150639029324633423974) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071986469458690250) (lf 3408249))) (node (node (node (lf 188423) (lf 105561572507659) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8633977051981774651456) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 792716003695263766) (lf 1712209) (lf 1712209)) (lf 206716307046488)) (node (node (lf 14026940553) (lf 1080989262411497483) (lf 14026940553) (lf 14026940553)) (node (lf 29140480991253) (lf 8855446071655795523656) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066955) (lf 891809490222497840) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 1794203) (lf 1053925882802651160) (lf 1794203) (lf 1794203)) (node (lf 141300197744817) (lf 1117015860944044118) (lf 141300197744817) (lf 141300197744817)) (lf 1876069) (lf 3178833)) (node (node (lf 11476967587) (lf 1026915281496997932) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 8191029983444245594120) (lf 57729796874309) (lf 57729796874309)) (lf 62129856897071) (lf 98965106622475))) (node (node (node (lf 13490069641) (lf 123151745384459) (lf 13490069641) (lf 13490069641)) (node (lf 792728653582860428) (lf 1035933474257289280) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178546321) (lf 8781559990880253329434) (lf 132505178546321) (lf 132505178546321)) (lf 17248952545)) (node (node (lf 1243006692703223812) (lf 1117024657037197323) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16577454247) (lf 1117002667207360584) (lf 16577454247) (lf 16577454247)) (node (lf 69825364451407) (lf 114361558040656) (lf 69825364451407) (lf 69825364451407)) (lf 3162411)) (node (node (lf 6375612447) (lf 8486529178191163850776) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1008926171754922074) (lf 13624729795) (lf 13624729795)) (lf 57731273252903) (lf 3318163)) (node (node (lf 125906229436579) (lf 8486403092794760036404) (lf 125906229436579) (lf 125906229436579)) (node (lf 936859236700815496) (lf 999900281473581064) (lf 936859236700815496) (lf 936859236700815496)) (lf 1080995317913796814) (lf 1116976279532273688))))))
set_option maxRecDepth 524288 in
private def p25618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c1d94091810a0242208c08b08210ec603183b0876f018c1db421980c2086210dc0610435047602f811c8237017c08d411980be0462207c08b081d024e0428092812f021404b424b8112092a209c08b08251b663e186d88f171f0c3c9476d8f861db236bc7c30dad1e163e1878a8eb71f3c3ad470b8f9e1c2a346c7bb0d191dc63dd87708de71eec37946c58f761b123a9c7cb1c191a1e3e586868e6f1f2c3a947358e6e1cd2390c7370e411c4639b87108f071e143c1475d8f0a1d723a8c7850ea11e463d8879c8f1b1ec43ca474f8f621d3a3c0c7b10f1918e63e986388eff1f4c3cb47798fa61e42395c72b0f011da639587688e831cac3a047738efe1e9a278c7a509e11cee3d287728ddb1e9437646f18f9a1cea349c7cd0de118e63da863889e31de427840198d260062347c68f00311a3634680188d0f1a1c00c41d580c207526f3c6510cc1083e035820e877f01ac1df408380ca020a091c06702450f0603583c0878701ac1e14d978ca2365a6b6c37f1ad9379609c81ac9b8315441c447158ab600ba361c69f0f9a1b0c07f470f8f621c3a380c0c91bc91b4e38a870089f713ec6f3811d09fe1b4c394833e89f713f427d8dc1067d0f1603583c48e531dfc3944e3189f2270a717c5dd17151b6e3e586da9c5b0214061826700760242715c1991c4103c6078802e9c53063c05d4d598096356210bc061042d1aee2d0848c814b1aec0524e2784be389602280d30139388e072844d01753886072844f0175387e16280ba8d8f1e943634e1d8c1e11b270dc3510355372e3a1869c8eab0c6c18341d5852607523a3c7cd0ea91ae60528dcb02351ad605286b50d721f2c3dd869d0e8e01c400483b09c330f842354e17889e146270ac0310129384e3af846c8d7f1afc0524e118cde0cfa6b1c5251ac5383e35087629c1b1ad40524daf9b5e085a6e0cdc101491ede3e787b70c71374602e8dd09c17031c03bc05d00ed374601a806e9b7b017401b83e700e10b061a882c08dfb149423846a580ba1a943bf86fd042a004c0038dbc8d4b017435286d31ba1370635d87278f4a1c9a36fc6cf0dbd1a2e00c80a51b821a2a383c77f0e0d382615186068e7b1eec39e474d8e561d3235bc6b70149358e05284711ac61ad2703cdfd06b5381602e80bf012201c4701c6a10d59091e04482469c031da439586b28d631c1c3bf86b09bff072429f4dfd8f821cc26fdc6450cb51dd63e787749bf3175c2c747c18f861f0235ec6bd014937de17180f9094537d66d082e09be7071c1b54df18c9a13e433a4def8b3635523e8c7d30fa2369a6f6c451017537ae22e85148dff1f2c37f46f98f761be26f4c6eb0d431eec3504de580c237926f3c05f014a372c08e4143808e050a6f2c03300dd368e6d1865a8d571f3435547138e260afa6f1cd470f0d37861c584a09bbf1f343804ddd838e0db26edc04f1b8f036404e49e7808a011c0b949e38896107a37ac9e70d23176c4f146898dea1bf434486910d3a1d2c6e34dd98d7202926e3cdc700e5375e05283b30d7237563dd87469ba71bf43bf874a9ba301bc00281189b9f1aac38ac7cd0e29373622580ba9b93372405246cf8f761b3a6e5c6cf0f761ae26e4c6bb1ae604626e3c00907651b2e3e586ca9b5b02946d6869c8dc31e943704dc587ea0e9a6dccdb90de9370e3e586f48dbb1f3436e47438f961d0a6e0c7cd0d6d36fe37381ac8da31b443d286fa9b7b04640378dbb8d9636e63e5869c9b6f1ba46dac7cd0d8536ce34886fc9b631f543ccc7cf0f3136be37e80a50d221af20eac1d504291c4e05287131b5b1f2c35a47af863a198a34bc6970f5d36ae32286731a93352432c4da988b214626a6c6451a991a6e34d87d09b4f191433a4da58cba368e1718da18f7e1c6e3e7871a8d2b1f0434a873106a51dae3b5869b8d361ef432e4d9f855a0d4a6cec64f075a12ca6cdc0f905c5366632987b89b2f19e43304d958c8a19726c9cd6f005d0c9608583249b23069c1aa4325864a0baa6c7c1bd021a05ba6c6c10d0945362e04084028f7319f419486648db31ee431c46998d321b626c4c1c70a7d361e3e9876a8e3b1f0c38e41a5857606941ad42a5854a09726c2c67b0cc11ce61c980190e721f2c343448d8ce2184c3e887d30f51120e24180ad0919360e19883351b03077c6bfc2a704b935861bf8d609afb35f46bf85990b4a2ce26bfcb430b362cda6becb31165e167c5954d799af2305c1e98c109af719ec3344d799aee30641eb8c0e8e471f2c3914d7787d20f4460a43bd80d60ef20a1c06501b6050c0414d7580120014000843b07a212b41d8811b0e9235ce3d286d09ae302cc0174d6f83c219026b6c06b08a60ef2627c45d0175310e6288c43095a313a6b5c67d0cd135a6328866688df10e42374d6781c20b5a6b2c46b0e86358e3e5875e9ac3114c20d45358a6a19b26afc52f0cd93576341866c9aaf0de46ab4513889a01ac1fa8377077d143e28980b70a1d356e0c98531089e14526acc06501be0fec0414d578896106a107c44d07f20ef20ffc20f03fe00ba6aac65b1aa715946a8c7bf0f131f3c3c44d4f88ea11f405d4d4d8cb6352e3398d498f7a351e3e987d09a8b1924262865c9a8719ec18f86649a83125c24c802e9a7f197431982e09a7b0adc30c4d3b856e09a269cc46308d22c9a69bc3ad07e1) (q (ReplayFast.packedGroup 6 0xb962d28f290f02159431886350cb636841724f298e3e1f1417286330cb53c9e3358df29e4b16c46d886709e47191432c4e6382e2398c0b74f218a9a15ba78fc5d90a9216c21d1c39b074600ba78ec367055a185278dccb1197e16bc6644f198f0a1eb2755ceab0f1d3c5e1cf84009e2b118c3094f139a8e19ca788c5cf0cd93c3e2478de09e1b1e0438f4f0b8a8a1592784c40b0b6d3c1e24a84e89c071a5c3094795806201c470187948db31b643eb4f0581120a2c35e4f0381ca1222780c08b08861d4a77fc2990316376277ec04d1df7035c138809c9df3192c3394ef781c23bd60c880ba9de70384778c193017534fe1aa872f0e621c6c3e08d3e9ddf01240414eed8b5216945774eeb8b3e168c2cd8ae69dd3177457d47d18fa21ef2773c5a50ad63b966a8865a9dc715142b44ee19d1616ca76fc6151dbb1a5c3e24e759cea0ec276dc031084e024a76cc4db081d1ac613180910d62091a72dc1811cb53b5e3e786ac9da7383c2364ed19c060242761c53109093a9e02080fe9d470a9c05d46c387ca1b0c03846b980be1ae2746c18102a61b7c08d4dcf80ae00ba63fc5570da7195432042bd85160af4369824698f30a2c0e8826104910ece224857b07650afe6e782be91eb11641e148f18b6623b619b88e9848a0cba13dc27b01ae027246cc341065d13fe27f85e90ce12146428836c9197072476b48519c4214fa40bc5430ac91fee2c287790f0d0c8e19182ea8eb3176c33946638cc63a8a332c4a10c7e15ba331c7fb11e2198c336867b1d4d198e63f88ed11ea0214044866b0cca23642e98ec30b96205c3d0879111d21c443ec85db04d623d43fd88f1055a0adc428832906ce198c19b86430ce5199663f88ed11ea021c04580890eb2173447485db1d1a232c24a86650942057c1cc8c7909ca3a16285841c905f12542504759902e3b2c07c8495022a1284417838b0eb131fe76587fb11e2021404486790cda17442e78e85102e23643d087111da209b263ccc7918fe0aa430048b18b9219b2332c7fb11e23b4c33d88cb0cca128424a84eb11613b5e29f853b06da38841b44ed58ba619b2769c665185a1fec33088f0985b18f425048878f0a1e6a436c6790cd91d66042808903d609b4386871d0f0a0b9431a85688ccb0e2c332886d0ff623c404580850112221c24f84ef09da232c458867b022a3b4c40b8c2d1daa1c243ac826b086a0ab422f846311da173c3174ed58ff623c433d877f1d8619b2616c817105e0154045808511b20e9c0f5802d06f20844274816918593b4e04580850cda174c2e885cd11b223b447484631d773a3c75d84349da307ac08a882e9d571c8417046659d9622c42518eab0c7a1fec478867b0cca1fec18e88f09d9f13f426e47fb8ff6221a766c49509491fee3fd84ed11623b2e24a84a29d8723d404580890b9e172c76188ec9d930e7c2534ec78cfe19b275ec67f08f614fa74cc77f0e1122860e085388ff73a64458849511ea191408687fb02be139427988a11a8a1ef46a38ebd0ce93b1612a83349d8723a42dac5db0b693b062a785be9d7f071c1b44ebd866e0cc275dc77f0eb13ae60af84e49d6f1a04169836c9d6b1bc43b04eb38d0219b2756cead05c53ac608984a49d5f154c2a8802e9d5b18cc32e4eab89d6232a754c49509c53a9e74688ca9d4b022c04485b49d473a644584ea18cba37f41aa4e9f838a06dc05d4e9d822a0bba74dc2b704d53a6627688869d2f0cdc1aa4e9584aa1702749c255065d3a460ef825c9d1f022c0448e829d1b13bc4434e8b8f821e6a744c7c10cb93a1e24080ba9d0b022c04485cf0b9223644748e838a8a16da740c08b088a1d4a73fc0d5017539f635587449cf70ecc6e580729cf315542df4e77806e0f3c1d98e759b9601c2739c0911c9a06b2738c187023139be1bb8e469c97172c7254e6d80a2027238ac55d0e2939ae15082d687070e0c1c086409cd303ac07f4e6786c619b26e8c27b013936e60e78dd11b7208526e9cdd30431399621e87529cc7013404e4e619c06024a72fc54f0add38a60338e288c4b1894311866c9cbb0a5c6ec4e5b81da054a72bc2950db61bfc72b80130495396606b804f04f2027272bc18302a539561a280ba9c430a840cf8e209ca7067c6274e518a5611aa727c371076117ce2f980ba877f15e41df4e4d8d561ba2180c3010c81313e1558c4e9c97153c2e24dd39ba60eda724c5550b25391e22c83bc9c8b10bc0494e43889a0ef2720c52b03591b4636882168d1f046c6b9868e9c7f11342424e3d84fa19b271dc02d074d38e66ac84a69b7f1d4c6df4e138ea6384a71bc56103e1041608281f7005d38d608d86df02a938ce1bb83c49c470dc43454d6f9ade084270cc6a100e51eee06483eb0f7538561b883b29c1b11ec3174e058ebe11aa6d7c0d5013935de01482eb04211f4e350806e8507173414147cf8d8a03fa3e6c73506a90df61be837b0c811f2e0c287528f87013c13e809c8f77183c21f846c8f6b19e4334421b84361ec66e983b289f7062c27d47a780c236ba344c0630d111e960658e188dfb10f437e42c1851e0b023cec0851c091e5e0358e228f2b021470a479387d635da039c05d00e501be02e806e80eb017403a407180ba01c20a9c08702a508560308214812b021404a4249811209220aac08702a90ed603183b48767) (ReplayFast.packedGroup 6 0x2f8c0b38bf2807f03e4765806500d6019c5ed812b01d2060408d86cd1b6a1b742978bcd01f202cc07f8155008200fc6038bed0d62303426d8c130f862fce0a387ee8f87029c3e180b3015e19b429985108a5f0194035806717b603a42978e8d17c514be01c806500d6019c5ed80e901fe1b0436286cb0d5a39c408d8c05013e0cb40488bf517e50f36032806b0a5e0f325f3c03901fd14be610806500d6019c5ed800501f231bc5f3812718de0194035806717b630440a384ab0982304c3ff852f0cc218f42514c6f80ca01ac0338bdb0a62304c2558c1098430194035806717b6304425584bb0982319c4684bf584c609945fa823117d9306633580b3014e3e4c2434c159dba184a607c2670129302e3e2865e97a3073c10a47518bba160a1f8c75107e11a96324865c800b00143c943cd9af23052002c067079a1a941ed83d918e60f1c5e88c21079a3e0435283cf07b60f646058d1719c63e8c0028535025a3262605c06919a11a961e6806b00d21a9466583ef19991a961e6806b00ce1a94604cc6b07de31ba352cc21079a01ac35288a399ba0fbc66f46a5879a3e041e3806b0d4a04c40968c910c3a14d2352c28d079a03245e881890d4918767d183e6800b111c02d818909621f84064828d0ea61ae434e800500dd0f3603580651f2a3e045e8806b00ca228c608806717ba12c40348bf1078e30741e6857f1812227c7d185910cda14d430e867b1831228e5e883c718163e8c4518535181d228e035806700ca2f6c60a866d095619ec33f88a2981701ac0328c0b07ae0f8c6034f9597f22ff41eb8c009a5f01ac7c24cf380d63e5467983d907aa33fa679ccf307d633c2610cc210f25344e03580651f4e3e72610c3c70166029c312848698332f440338065181e2f7460e84b11145303e033806507ae2fac5f0831b1ecd228e45185ab11490f9e1f38d1307de34521f3c3e507ce34923c9c06b00ca30843c98c191f42303a60cc3d707b23062610cc211a5e3e82610c06b00ca35e460e4bd198423e945e88f9f1f4e0f641ed83cf078e19b47d18d169f4f0f64697c3db07aa34ba7d2cc2100d6347c5e88c211f3e0f1c0358fa71a4a0f9c7d28d129f4f30841f783e517a23e7c1e3806b1a2a3e963368fa38166029c7be84869f3f01ac7cf8fa10a5e348c1f78d289f4301ac68f4f9f87aa0f6c1ec8d310a5e34ba610c06b00ca30846bc8c1500d601947cecd79183a01ac0328d7907a230627ccc7d11bf53e56035806517f22ff41e88bfa98432f4461083c70166029c0358065090e3e547ce83d707c63e646034f9d9f2a302c7cdc3c7014e02cc2438f999efa357a605c06b00ca30541e58c0a9f2f30241e68c1c9f2b029c1e380b3090e14bc032806b18220f1c3368c1d1efa0f346044f938036371c7c6c5d10cd93086032806b1826306c1eb8c209a43057c1984bd19a422f447c3c3d507b63e1a5e8cbd1016602bc44d851717bd34861e380b3014e01ac03284851f1a348468f8c0e9f1b0f1c05980a7090a01ac0328d1f1821348603580650f25347e68f83eb07da349268fcd1f07de34827c4cecb0a313dfe27086b083b307640eb86389ecf04bc25687ee97a30f1c05980a700ca146c7bf8f891ece12145e8400f8e9237546b98dd9001e046a7b3c51b1f12319c7bf8f8d078e01947b38c169f2315342b847518ea21f1a7c7c40f0e8e1bda7c6c4c7099204343ff4f87878e02cc05383d91f0d3e267bf83c700d63e247c683ef1ece347a7c6c3c70166029c03584851a413e2e75981ca9f130f641e383db0166029c7bf8f87890a34ba2cac71b05cd16462ca863b0b213e167c283ef07b233da7c2ccf307b634227c0c3c71ecd3dfe7c083ed07d63dfc0358d24988304b46204f838c8a19c27c0cc671f02131c25d88a49f033dfc032806b18211a260e786889eff0f541e983d100ca30727bec0270036173c1d3481b903620d40f588e09ef71c6c1704f798a86158a7bbc1eb0ad53b5e76b80929eeb172420e4f73863a3d8a73dc017000e39ea7b8c5cf0add39f673e80929edf1fd423487fc9cef0dc473b4f6d866e0c3267ac06900ce01945f88c5d025a3212633c31d18cd2f7e035806700ca306c5ef84ad1825319e7b68c66891b192c2ee848c98cf019c03580691a0e33d46338cc5095a199c328889f0afe34327b6c0b3015e145a7b5c51718cd3da65fe812f17b13d9e05980a709093d9627587f29ec701a4033865306153d8633a8f5f86a63d7639a87da9eb713bc3f64f5982be05ba7abc71b05c53d56156823c9913219c3f581a71075318e033806518c62fec0968c889ea7174c2bb47a78a9a164a344c28d0f4d085e34482169ea318fc0f24f4f86e20f2c1d84f4d8536085a70cc46b1c321d8a7a5c04501a6020a7a4c021004e00b47a3cd4109491d5e21c8423081e0e4c39e87568b1b17ec2aa858c8d630de420d415384c63d1c0a9800500261ac27a3c6e30dc21c1c3578247000e02427a2c4db02a938460c5829d1c211ac614586b0823b0604076811c9e87017c0c486bc9e830e1c3204f3f814e0de402a802e827b04f40914f3d89c2358279dc05508060e9a315c62b0cd618b279cc31506d13cde091830c9e6b019c03281c9028d3cce3df87890ac53cc632386589e5f129c24b83a68f5f194c3d74f2d8a8a158a795c31305d53ca61c885a90ac5))) (q (ReplayFast.packedGroup 6 0x1d4632587508eaf0dcc3ab406180c23bfa649c0c71bc9303e2e6869297cf03ac5f3403b8076303a637c59b1dd931b60628e44989f0a8477b4c2980720242610c4911d9d307e33f8e0c8dfb033c37e42c1819a0b023cec0310f390a9621c82a48a2b066428a452f807214ba09ec18f0279305e2cc8816982303646e8487b8b963b02085c10b1e55204e27584ef10f518b660b80850112204c463862d119911f62e7860908fa220a415c82b1822027260cc04f0421305e40981eb118d304e11b862a9823007c010825d01721072418c15f066920ae05580ad04ba00b420e482788ba208e15480ba904307ac136475d8eba20542e588188ebb174c2e688da8cd303e4173447d88fa0214044888b101a17240f588890c5b09b474c8e8e88fb17444454475865619a2216c475104218b4419842d01160214411846308fa207c15b88030ba61734416883107223aea23ec839085a0ab4411847d10563c9c19b84ed104e11d4410862d10661d7441b85ab1f3213cc3efc15f0fb91d7623e882b085a0ab433581c70b8f0c641b6447588ea20ac23ec4ef104511d6316847d0eba1254250839f08ea175223ec75d0c5a20cc2e985cd105a20c4747854518261e6c3c284951bc2158a23ac42d0c5a20cc2e68803056e207c3ae82ad0fbe19ac24a8ecb094201541cc8107038e3c9c017853f0a76067c2ae847d08ea398c6278ea309c2171a3cfc64d0ce11d7641384ed104518b660885c91062173c4168e8f0f3e1d743d0871110461744401842d055a19ac0458085011213bc276826d1056209c2b0843508be18b460b88210b52167441b8d970cc5305e24a85c90cd6021c04580851d7a14dc2508ecb02ca11741cc816b083a309a608c5c91062173c4168e8f0f361e142a288230ac60e2c276882f104d10b60428089085a20cc2e885c90b9e200c418882d1d1e1e84388826a885b022c0448c111062305c3cc87ab0f421c443cd8785183230444188085011209ac40185d3105a208c2a28563085a186260ccc11106202140448c13105a174c401826b01160224384877f182f16d441c4c138cd616642d286631bce20da608c08501121734401826b1046172c416866b010e021438887b3182220dc2d2861908be119441584ed104e057c765853f02d630a2608c70d0f0a172c416866b1bce198c2a185990ac60e2c330c4a10c7a198235ac6b50006004473a4c0d8caa0c2a604c54f0b9615c2603c6191dba197a10bc0c91cf6085a602c64f0c9219345e24bf38caa0f025f8c5a70b4216ac5da4bed81ae09e416b4be395ca2bcc2ec8af895cb17742ed8aec914716642d385a515e11fee5748eeb15c91a6e018869a8fdf01940698c4e8fc3073c14c82148fbb125427247938ab200ba37bc6451a9219c2207c3771c850a961b98423081d078e0f182a48d3702fc768806e8a2b115427085148c0319fc7c645ff8bfe02e4300469384aa0a0230ec543102e17743fd45098d261bda27dc3931d6a11aa1f3c6470a863ccc32d403f8b023d32002c067000a00fc1f383d907b631ca1f3c06700ca2f741eb8be087571a6c33841458be2164202dc2470e0e3c12002c03f1a260eac01f83db079e0f6468b803f07ce00141d5812900ca03e4033805b028e05147cd8792828b12c43f7405b87ce00fc1d58005025214c402d87ef09621e4a02dc00501f20f9c79a85310342146c01f83ab07b204a41ed80e9028a016c3c98189088e12c41e6861d0fc220fc36a872b0cbe141428487c90e6a0d541ad8339019213ea3c9c03f07b60f64698461d896218721f3c03f1f0e0eae00283ab025600fc256814507ce1fbc0e0889b098e187619588a487cf04ac25680f900ce01945f943ab800a00fc07c806700ca1874451814707ce0eac3f743e78c3a019400280f900ce228c0a38be9028a00fc3ee817b00ca03a41e3805b0f2637240678c1707ce3e5a3c9c06900ca2fc4146829b17ee307c3c98621183a1ff418e85ab0ffd228e01f8d13078e02cc053803f0c3a12140328531183612c40e087ee8c3b001407c861d094d1c0607c84a68c3b00fc1e38005024a01940938be91a263e8c29a8fa3016602bc053861c828b001403281450e0204a40958bfc8e0300fc033806517b20f64632461d9f16122a0a2ccf31a5e00fc00280f9078e02cc053806700ca12140a2853117fa052c5ff84a90fdd051603280671a5e2f6401f800501f205145f28f6717f90f9e7d180b3014e12147638486879b0624258811a807f00fc0358f85007e0014035861d11460f9c1e68005007e2f8c09480c901f20f1c05980a700d601a402d8d1f17ea30141f78ccd1a3a0a34380869d1d862fb46944c058252032405980a700d601a402d8ccb1a360a34380869d1d862fb46914bf59d96355a5f6c1891e012f8e035806718112f6e1338090979b062408c43e7807e01ac1f347d3856e0d6a30ec7d3078e01ac30e8d1e8fa701ac07c83c7004e006c1f383a7094618fc1188570879b00fc03583cd192601ac1f78c90879b0f343c9476b8c921dac25943cd879a05ec033806b02fe31b400280f9078e3e046af8c1902e90f361e380b3014e121401f80050266031c01983cd0fa61baa1e6c51b007e001409980c7035900fe0358065000a2fe41e6803f18211f0e14680a48a5f0304049403f80ca01ac0338bdb025603e42978bcd007e) (q (ReplayFast.packedGroup 6 0x1efc3de903d0f32351c58a85278a9217944788ef886db412480d8aad10da3ed480a85db1f9213e432686710fb21a5c27790011ece19ac1b686170a4e379c2ff8d3286db13bc4d982ad056e3fc43dc83290c7a18ec1b684a50ae605946c14f6790f2129c0898f670add21b64369000a09313ac556501b955a19942758645202a3ed42ed901b1f061f5c3e084ef0cba411e25e8b00a03713e47e4c4ef16013ed62778b189b371954111854d0b1d341624786371b3529e627c8a78955b2ab47fa486d8b9e21b260ac6551f692ab67e49013155a2dec2ed901b073e2c442418acb08c630545be9045150e1ee419486510bfe341280dcfc916f6176c80d8b7d208a2a1c33e8660a08b272415b8b490c9a4014821c3371ebf3d7c33950419f5623640ab815b048a078c2d990270a9219545bb4e038f8a118c2d58e02a0373f244e48b7b0bb6406c7f98fab11b2055c0ad81e3185a409e1a0830d060e0c5c091501b91560adc81a859f16ee15342b9820b03f23f9a7b3c63f0aa615447b384a4955b404c5568fc9204e176c276900120360c647f9501b960613f480d479f89fa1e7a80dcb030c9a19c43ed8735136a0adc1a9833720092ab67e4901b073e409c27685db155a16ac6fd8d4d11da40fa80dc4ed10fa1284253863f0226406c2b9503f8bb61efc3de87991a8e16d426b8f82a06f13f47c150359dbe37ea68fc0f91a3d40462ee859f0c253f262e7886d1f922de45be88ab0cca0e741cf83a5159640442a485e50b4637ec6a687bf066e1e6447485b2a02340f45bb4fc9a022173c4368fc908162c9c43e8665073a0e7c1d28aad206a40f459050358b4640d46fd46658b9e199281ac7bd1a8e135c7e34fc98b9e21b48008fc9073a0e7c1d28f8b207a40dc81a503d8a9a19543208d41044a40ee2c9858f2073116c1de50378c8a3eb43cd87c10cb613b42d18aac9f933c847e4903589da2c827e4cfc909fa40ce2768b02a063067c1984c158b5630546fd502f89fa19c26cdcd9b094940b60868ec8a0572724814c4ed13694016329832f0662078c0ab815b200909ae386873106a60d6c19b81a1065e05d4122808d04d50d5e15b870d0e6234ec1378245011a0cbc0ba833703420d5a813c4ed1649409669d870f0e660d4a603c5ab180d3ede46c83411f6d408e1d68750a04307ac2d2901f8c8a406280ec63d060d36866d082e6a03707e46a050199bf63dee6aa87bf0c6a3dea755c6331d55405e809901589de13ac58b501396f240462768b22a01f0434253500d89de2aca805c4bd098e2b0a804c1eb13993cd627b8f34a00f13bc2758b12a00b0c34183831f0245400e51784ed1429400680084ed09d62c9a800cb7d09de2c6a7ffc22d0b213ff632a85590c813fee27e84f716bd283650684ed14493fe60f1832e9fcb18fc31e8fe49aff0cd46bf83309feb3fd42758ff789de2c727facb2909da2dfa7f5c7df1fd53fce7f88a6b09da2a1a7f8c4eb09de29a27f7cb1f1fdb13b45ba4feb88420de47f4c38509413f9e6a084a09fcb08942cb4fe389fa2d5a7f0cd510cb13f7e1bc8055074d3f7624a84a106f20e9c02a84a29fb7154c0fc85708b2b19740f385949e43173c7904fd98c8a191c59d4f0d9e1a3b8a7ebc0f909493f561a5832e8d1303343444fd3974613bc5994fd1892a015c7e7c05309493f362f28fad1b623be27e5c6530c811a5634a865a9dcb3b947964fc99f5a36c47e3474b8ee61d2a7e3c5e50c9619c27d4c2231f510b7e16f8ee29f8b11ec315431991b20d0432983191f6d3f0e27c86709f4f19ac7d34fbf875a168c2608fbf0cb93f063bc87bc9f7f1f143c685829d2f068474b4def8a86191c6f74fbd8a9217947064d9f866e367a7ddc2d306cd3ece2eb8fb29e1b3c341734e099c1218ba7d1c6551f453ee633c87ae9f6f078c1834fb584461d527cdc6471f353ece156862a9f63072429d4f41870a3d027d7c1eb05cd3eb62a485e50b6139160d08e449f570d041984fa98caa0c1a7d3c47b0a6d3cc62cd8f309f4b112c29b4fa38446164a7d0c5631aa23c8a7cfc64915093e7619b835282c712740b184e49f37166c32d4f9788f63baa7cac37f08a610723e6c7cd0fb53e4e10282809a370de468d4f8b800a219a7c3c5950cb93e1631a85b69f03350425084a306f23d9e083802e9e9b056c0b94da19b42197a078c4a109460de40784f3589f22d2a744c6451d113cae18a83049e4f1e6c3c28f2c9e0b131c2608b5a9dff0014439483b800a20ea437c00510dd3bde0d083549ddb19ec3364e079c0e1972775c67f0a6d3b4616682869d9f088c2c84ec38b3e3a34697cd2f0fad3b062cf8f309d7716ac32c4dab8bba167c6d54df59bea197a75ac5a50c293a6623486129d1b192c2ee8670954b0d341844a9f954a177454f4e7b8bb617945774e758bb6179452145958b2a1efa739c4fd16b11bde2f286f69ce303447094e458cfe14f270cc7d10cb938361d685829bcb3c8c32c864914453746164828695cb2b9457a4d799a8e34a26bbc5db1b550b8e39082e29a9308342ba4d2f8f8237ea694c5dd1df106360c680ba9a3f079c1734d1d8afe1bda68dc2050ae9345e10285769a2719146aa4cf39d1616d266ec2a90c0533460658e1882a70a3c0a94ccd818239ca082c2070209332e0778d768c3b166430e43e78b360f9a5edc0cd17b5) (ReplayFast.packedGroup 6 0xc8475b4b1191da4262535c1eb203d1bde0f58df50c6a1bda506c1f705d127160638072936b0e2c1f348ab8bb23832177c2ef151521f60ab903085df273c84881e703d60bbc51546438ca2361230bc0ad0a310db62798e44856b0db415a8617136918b64ba84c516ad185e15a836d212e401a2f4c4bd0996256a294c8ed06a50c6627587b2856b17a429485450bd20ad484b8f6111b23eac12281e302ae409c3218655063227144e489db13ae13f42f290130ce10c6615a83190a8a28342f488d903c63d847d58157204e190c32a81eb0c2e07ac6aa84ed0b362c8230bc2b511b2078c7b08fab02ae409c32a83410632151484b85e916fe2ddc80a85e50aca221c82042b58bd20ad429444ff9d56159215ac5e9212e40ac18c8a0d0c2e425c2f488ab14d640cc3228a0d03d640642d4859b0bd20db431684ed04d6131415a8b2110fa252c32a8223021a020418d8b2706450ad680d8adb055f043432a8223094618fc24b903a84d713f424881eb0c8a151432e8f870f7e1ef43e080f90f121edc6a38d8704d63b8c16c82db09fe369c25982af056a010419d80631c4529ae2768a6a915719140f588ab169240642cd85a916ee2b2c32a822316221e4c2628967021a020418d8755164f128c0a782410c7e313c2c7845b0b251e4e32285450cba3e1c3df80f90f121e64771838b085212942d8863f1bf1155e2ab8792863317a418c9097164e2df26a9cf61065e0cc40f181571e6d283684b85e9214628326a8cd871a8e124427e84b50cea045c7b645e989d617a2605c6451c311bde60585648bd317a485290a31ec2425c8258fbb0dee255c08684a30c7a0c547db46f7868223647d581e302ae409c32a86f7139e2e2c0f585430b36354c79846f78c8a40546a881eb1c621bdc4e650158b3616945c68ff1862a3a227ddd097214a3eec25e8b549f77428c85285e9212e412c4ea8b9716aa07ac3248d510b3641a45c84e898d023eea709cdf11d121f5a2f4d0a51ec2185c32290970bd238c44e789c3097a19743df87bd0f32351c2938da7139a0cdc32a822306620c343aa8fc88bd3425c85284ef208e13bc85481eb0c2e425c85286451fe2197480c8f870f7e1ef43e387c10b52169407c871b0f32351c6c3878304d60b8415782b50c6e40547478b010c8a13e46f884b31f060cec1a880630bd2384c29650a9a146425c82550718f0a1c7417382e101f218d483884a4a14f0e2c25350a58632425c80050a3822a428618882ea92af12f4265895683ef07dc103802e8773195411185570772164a834c3410caa0c541915045864e3ada81ec70b0e5d404e6d885b2a00b16948344c0b8f02302a793cf272131016e145805a9ff30b5423f862a9aa319646a88f0a9e270b5c06b80e102e10c961aa8dfd1a890c6618c832506da26d658f90971fd91db678987a886330c9418c8529a12e404a191cff9060d0c6618c9097064a0c8c80283371fe63fd4506903d09da26d458181eb0c9a124427e86750faa1f5c3ed87890e361db439a8ee30716403c294894aa07b425c1928ff51fe640f47dc8b7aa07b0c942ed90448a530d541738529024e12d27b0c02920793a6632684fd056e3d82192c3190649185e84b8ff4864b0db484b900709d60c9484b84ef1f722c62192c4eb212e0c947f88ff509de40548258b01136615142ed81eb0c9a13e415b86710faa1f643c4870b0f321a5c771826f0b62185c74c90a08a5304d41734325a12e3fc419290971fea13ac29487b389de26ca294c4ef202a1ecc580864d0a51428601e8756a0f717fc6534e998b4e3a62838c38b0ad114a615b85db20f619c430b87db0a521cd43e947b3856e13ac27c851d169e176c30b87b30e6a41c284fc4f709f22d42838c2b720e2426a84ec4eb171138c627b8e30a13713dc27c895694f313dc53c50998a8a16ca348c5e50d21425e24a906582be3ae4274903120c94256388878ea12713ac5444323822a0c8a848cb83139e2e4c2b5878506ad423e0af84951fba13a2783c15f1e0d352e6a5865ca11b038c0e580b709112c9e2768b26a117176c81a50899b6a1d12843c7bf0f7a1e646a38526a10b36bc841c05102e5199e18e8666a103192c560507f856e185283ec7790f511a260bf8688a0f71eac3d487991a8e19c433b863111e141e622a841ca0ef1074274424783a21a343818246a0eb15342b950738b9e3e42838c1a706b536be0b78daf02e541be2ed8612a0db1534369506b841615da834c2b70d293b86770865aa0cf0bc47fc506588aa145a831c0050fd541861de8590a0bf001443084ef10cd363e0868d8f1cda05ca104c20905dd41762a485d90b65416e2778a10a0b304542535057a0ae28c427a8a22a0af13e427b8a18a0a7414c48d84c5143541561b4823106d5414e26584bd122d41468258a0ca09f16ac4ff504d949216ac500504b89de13ac505504992e212fc5a94937899612f42638936a07b056c6bf501ba03613142668abca03724e426089589f93055c0914fb5951e13b453a4f6797320adc4e94d33856e0d4a696c96709da252a1b6c36d155b12543ef815f09d2115443684a090f313bc5a3486d86f210723dcc5db1f050db62878ff506da0e7c55687b910da120c27584ef073e2c645558469160213e425d8d2c8f730db41d2839f073a2ab427590150c8a13bc43c90470cba)))) (q (q (ReplayFast.packedGroup 6 0x3db62e48f6c8fdf067c3f7403b818600ea614c0c1185132862e98ca0827b03bc09e4d438ca6350a6e4c05f1b91232e34188ca801f017c00747b18b021ec401f50b387c200dc03850b19d8e0ad2857c047010542b62b78fdb074542ae06f8081090d42a62e785709c130a8c7794c4d9c12189a5fecc4d17fa04a463247d18fa23c8a05ac0b5016e180a852c30904560c3284dc2f50c81424608f830aa0270b1c2fc862a995b173c7ed9013040a0b347c885770ae20a1c2a8854f00a202647638cad00463162834c54d20cf1954111903aa0bf15441ce856e82a7030c0a9504b8b9e0e9483550478aa607e4820c21d03c940c631f84a0a04f1b7434f4db98c8a36e280dc1c702e9406632a8592a027173c76382b50a9e15bc2b8820b03f20e7482f8c589943154c0fe857096fb3fec6508b7ca00700bc0ad8330955730145554fb59bfa0d6217dc2fb0c813e9e0868eca9eef0e747a44f6d8be217027b3c44f0a2d3d8631e903a9e730a7c15185c09e670cdc6a64c6d80ae15ba623c03d18d931061bc802e97a739546238c4117a53c4e074811a9cab39545ee813318a93956093812917d1388e2d782489c330e1420d4df986160c1c6f2c19b0245185e05486169b7330148094d9d82ce05a40a74d5382460c12656cd71005e12140588cac82bb12740ae8d531aef41e42744d5389c6139420e815d1ae105660ac84e49a97057c24a851709c934be0198070926f24dc80d4d1b86160fb607b864087a70f4c1f68bf893b7276c4ea84f5138d32be2278484995b181c3154cab8c8a352a1d5c6450755328627c8b5285370a6c0658db8952f29dc2778a96914f235446184f5114d31d624884fd1b3931666a0802f020e128a4b3d09b12ce13f44ac4c2f92e613d44b246b580c61ad2079c0f30c812c4605680b703952b460c98516956702640b84aab8c8e2db2542cd2f1f0526ee37f86e69367095441882550a9e17342e285c108ae346c20d43438686395237bca210982280a237cb110eb10d5e53284c115090b7e0d0853e84d711642014237846e268c266890a846f1304262890683bb0ad40ee86830cda175474282b5038e0d5a0eecc2f056a0b7c33f8e850cda07741ab81c1036e09ac7d3847b0a32116411b865f0f7e1e241fe838b1e5a3ddc6508aaa846f0ad433f8e8506ae06dc33681c104d63e9c28c845908ba11ec7b081230b36100c3158237045a0c2c606863d094611bc0f589b909da2732135ce8504d626cc55584ed0dee26ea555c6f7139d26ce32f87bd1a8e1efc3cc87890a8a3c2c0f58c590c8a149c63a86551aa60cdc33a87931e5226cc27e89b08f27268427689a484d73a142d4826b08fb2acc2768ad084d716a415a867f1d0a19b43c984ed157229544d08aa908fa09aa3c9c5a90b362aac56b89a5159e07ac32a82230f2530be16f8e8503ba428c1ab8cab1bca1efc3de87891a8e32b40b28c2e995b0ad41ab81b70cfe0cc46bf833706960094743853709e6369c23c4cab8b3616a415a867f1d0a19b41ab82ef036e3e9c23d851908ba11643158403045a164450784ed145130be253887d07163cb24fbc6550f6d0bbe4fd84ed13ed0b962a28f2885bf077461782df1d0a0b94253865f07161efc3c48f2d1eee0bbc650c4ed13750b9674280f91956328417281eb137613b44e74ca19d0a32ac08680f91d0a197c17287bf03d61e24796838b094218f46a983371aee270427689d48f6f088c6a842df83ba30bc2d28e851956128c2538c9d091e0e2c16f8b3d09da2e4a16fc5450cba32843df878905be1eda655c0f9193e1914650cf8703d6274427689bc993f2d142768b9a993b19143248b70985f07748518e8510fa3a142a28c9d094e30bc1c585a51e66379264ec10d1d0a30bc2d28de50f7e1e24796838b094218f46a983371aee11e263ac9a91e5226e262cc9c11e5226ba617ca2d185b13b45094809800a202238cc15f09d1077615a81dd1d0a3d848518357034206dc0e081230e323db480185451e7211bc25184a70c7a0e2c6a98569066e1e3c39a83551f6911be15a81b70c12146c0b581651b060cc46bf8c75185e31641a58025005a396c74384210dca32b46558769018a109c23747198e32077243eca110f8713b45154719856a19fc3d74479946213b450b4357856a19fc29d853f10fa11e428c41dda0323a147b68e852032428c8018f3903ba129c1c58ee30f0a37e427689bf14ea0d5c5a141dda146406474290031e7217547b082b501f2043408987c3193a055c091871919423c3410881dd071630b418547199d0a0b9c78687190e360e2c39784a10c7a38646a98fb520ce0cdc1a98f6709da388a64ec33102e20d346e3809d0c2e14e23e1c2b50cda3d8429a853302d6059409e8d8306620cd463a8c59195e32b4617834b03c6021c0c08e5b00be10f40628f13193a1b843e18c9e9d0b0ad424a815f1afe00b4742501f82ea036606c8e6ca0330ad42ea8eeca02b19ec3d7497192e213b44a94e199c322e72809c64b16d53a163ef8e8509d13eee4f281eb14893db65ca84ed167d3ce679c81eb09da274a79cc9bf03d6285279bc37707813a1e23c8e869d5715142d84e4584823bbc11d4e318b3a2f02432c4ed10c9388e5868d518c9a354270cc4ed168d383623d84029bf32a3c4e983571731313e15a8b278d06071c1a08f388643) (q (ReplayFast.packedGroup 6 0x57c7d550d78e960eda03ac0751b97372c41450d5838e14ea859c25511b139f60628829084e39f20c3c1871e25382606590b2985f109c66842c7924607ac4c14221858e0884120497d9c12189a4b3c967185e25f2869c5cd0aaa1702770c5490bb2167c77050d1855a1e02867c3070616066c68d8122a19b07ac27f4e3b84a20cd200fc01f1c75432e0f38d54a19308142e985709c13117470448ab8b4222aa149c29705260a2c65b50c780ba032414580a4a18b176c2d94f319e624262861c45d18bd3db62aa8f6c891b166424650c191aa264a80ed01d0941086e2bf8299043542fe05f8072a17b0c5485cc223047541161c885629c93180c724860483a7074c30c4e4d818214bc72681b29ed300d40384c5f8556180a38bc1b10dda1c5a5fbcf69027204b46324bd797ae04e40968c5e97af2f5c0978bf6a04f00c40484fc981da046a7d2c0ed02a93dfe22a8f7e9f1711543584f7b8c4a0394243440f87ea103a7b5c03100e13d9605480b7090d3d3e225886c9e3b007478e4f3380ae00bc1ce8d4a8adb15b46a54f3183a2098415e4f1d80560e9a78cc7410d653b762e9856e8ccf194c3334e5581b6063c0e54e518cf614fa720c0cf1c81387607a8fc89c27114c1bf83c49be30f44728474b8e9617b22c0c5cb0b01161e2cd85869bc7142c7d284e289ff378c31884fe9bc73dec32d4dab837e41126d0c43908d9352e02b82109a4717dc2c74d1d897a384a66ec5cf073e15da1c3c63f09ca13a41c390788db31b6433a4ccf822a3b2a3bdc50502aa1b743bd4c978bba205c46a8789066e1eac78e4c8188c60e44638c6131e32158a62ecd4d18ba40d2635c5db1dca3aac211861298cf15341cf857298bb0cdc85c4c51855a0902621c2230caa306e2aa858e837306e41a48364982f0cdc109830697f3118c80843f187e219625efc41909c52f4e2cf8dfa91ab34a46f18c1691a30c5c0df836485d70c3c17548cf861e0ba23c0c5450f021e4485f85649193176c799836b055a40d2462c0571881230e2e88eb2842f0a3410b48bd84b2093415a48a781a2387200cc74d0031227601980eb018e05548138070913706242558f129133111c7a74895887612b47a7482988820dd41d8481187ea39ba3fac0eb02f20552371c52302fe324a361c0330d851b462dd8cdc8b03153c2e044af819201ca0ecc337217904a62aa8e9482331b8c05980af0a2e00fc035806900ce204444a8645105236543de8d470fea13e46f88bdf1a46333c6388c43053212bc2c080e9030e04a408c81d90da11fd644a881110521b8c05980af0a2e1fd4002806b00d2019c0328d23199e31c460d8c510756302c2c08449076e03a40c381290e9235cc08d4829912a00fc37184bd1d9620a244ac8110dc622544528c670feb3b2c3fa4895807e13e46338ecb09d622f2408c6e3007e3b2c44a46e3807e204401f8899105222643fa8c67016602bc28b86e3117a13ac01f46e3807e12f40338c7117be0434371812d1ec91b8e01f84bd00d2333c0338c71015e029c64b81cb02ca0d3c640818101da13ac0aa86e318161ca414c833c913302cc0578d4a907b13bc41e41a98f921cd43e38783035214b4068835a8f6311240e787b0912b13ac461488f8d0222c2442c5bb0839219e19b8c0a828f04340a3484787ce2272414c4eb1131204627788948b03160468e47f5807e229c27c84f711311f8e01f84ef111d16562778884896b0c9c0a6403f807e226a0e9cedd0cb500fe01f88c90caa3dcc468806b00d2164425a85d70fea13140e941278a9e172c1cf856e807f00fc7b988d10c9201a403380650fc60c6c18a8311000a1fd4423882910ce13146a287c90e6a233c408859b118a3dc431d830d066e0d4c1aa82ad024e165411e4811919e1f8c7b988d106361fd46a287c90e6a0c544238311105213140028867014e02bc0e5803f0c9201a4033806517a62f7419b8da103ce08f418682cd0c7620447b881eb1189233e3f18f7311a20c6c3fa8315108e0c4441484c5014e02bc0e58579007e192405980b100d20194467859f17ba36840f3823d055a23543028e070bba04b46114bdd8252049c5f54bd380d2019434a8355055a049c11e81e71b411f8e7b988d10c9201a4033806504820c1415683370fc6211c5e988cf0b3e1a525e9cbd300d2019c182833700ca08fc0f3803f1ee623445ee88c50a86166c2b287870f0223546a387c51b4e12ac7984bdd9ee23e2a5e9c06900ce18ec18547e380d2019c182833700ca090401f8f7311a202cc05782d311aa145c4678579016602c403586090bba36ac30284ab095a34aa31bcbef0b022fe225ac06900ce0c6c60641d39ee623440348067061a0cdc65588d4807f3dcc468806b00ce00fc63584c50fea0c6c630403f9ed60c6c7b58f7311a2019c03287f5098a43045e9811500ce01947b988d10fea13145ee8c5d1ed6430462a80c71caa001432487e3105235146d28f870f7a18dc0e980351b0e01cc25a869d0d42111c46a8dc300c200fc65550c1815e029c18a81ca9ed7019c05980af18ca12a47b54c5d80d2019c62d831b00ce01a47b988d10fea131462e50bfa132079c12282808c53174434082cf0c513dc61cf8f70a17b01a403390bb8caa0c3285cc2ad06cd42de03580690b213a562e68e94a16b0e7c417461d8c9618725edc03917b5) (ReplayFast.packedGroup 6 0x24dc57084bf12852f265e38bc88aef174c2bb8ca1074541263e68d28a08b24dc4b18ac709922d7a813c59d0a8641127e4c2530aba41027e1d12d0b2d3efe22b841a9bfb0d546fe8dfa8aef15bc757820d0aed3ec6035840310753ab60fa8203005d31261aa872f0e621c6c3e08eac853331245ee8c56852b0a6414a8cb09eeb17941d54f6b800a32227b0c49109fa12ca1f8c5ab07e104465be8b9c8207040c088802e949b05e45264edf8c96450244ec179113937a601b8de88b17111c2c54e89819e43ba72fc64d1f85161e32385869cab02248634077819201da453c43f114d0576014815c99bf18fc66f41dd8abe07720a9c18302a538fe21190f88437039410d4e338d063ec26e9c68321a931be21d8dd28adb039463741e183c215b26f2c0bf1ed5371601890be9b27050472a46d188ae1b4244dc12b11352266254889883730c5c0dc4aab8cae2aaa68ac5cb1cbd338e3248fbe82bb00740ae4cdf89363d824abc9572091332e00e8cca955719145554661873e1982565cabb15ae13e456548238b7e171422d882299530fd471f4c3b80a6364a526c0c10359292e0c08fc894930c0c1c14a4184c6409a51dc0ef1bc928d60288379074d28ae02583fb1ab2036410283a706f636320cbc1971d450afe06182bf0121287e31e830a942318ec1e04a018226041c2ab499b86ee3712314c5d71b350b3e3148e89059d23d61958d6890fb1014719840285830b0482d8a3485830b045258d850582194c52548518d06214475f47d1821a053a160c2c114991f0e76f865a85830b0452487c3209a169451d8a1109da42d451547c38f8613cc7cc83371a4221f23e1ca1109da1f7c51546238bba3532240c5dd0c961db2160c2c11fd628441608ea90f850b0676384f30cfe173c2e88a3b1422266c7ba8a1f0582292c75e8a01072214fc6cb86230902290447a859d075a345466f8e6d003e30ec6a5826719510b0650f8a4d0b9e28ec33f851b0c1214fc75e8623140213042d487d119c6326406682c09eeb21f4285882f092a3b2c0b284e906f23dd27c9c5d305923e4a5e3d143178217945e351438bb617745df4bc9978a2f2c2ec8bc88437114410d51418a9217942c24eb782be36ba744c4511d123adc0718ef498e317142df82a90c091db63b6861292fb1774638462f92fa18ba4d3c9a709de268289fc15f1afd44f66418c5b025a2fba89dcd790f0d3c6601e83931e32024a86ec1eb0f121c6c86e8564a273017c02e813aa26f132c6ca5135880e3aa2899d10d0b1d44c624a907086a312f435242c186a20b022d3c5a70b4a2bfa30fc17b0359186e30f861b0cd944be09a8ea6913b04cc44e512d87060ef23b7c5db21310286267876f0ee21d0c37583b1014602840d650db888e148c25483b121b6133a6f4c3e50dc637a487f4db7826a39046db8ea68d8703ac3614ed988863b62889c171009a05ba856c053009e05ca1e0c383078107fe24e849b03fd41ae2e28e3188ae1ac25f8cb7d17611fee3fd8bf1177216a42d18bb297732fc47188bb882b314340ac4e318abe2fc47184fe1a22616a47f04ed18b4a3532142c5cd04aa0a12552c5d104063b42340c49720cd17d68568fdb1d5e0e8c83545f382422a92167c6810ba20b3c31743138bea17ca176c8cf00a60baa087c313021e0bb2895c2cb047944a6324864516a908061008e9ca24f117c29c4ef188aa3bc21b3c66b06cd30fe27a8b7097fb2d3427c8b7696f72dec84f8b9a979f2ff45e78c3f026e2f625e7c13102562f3a2c4c3ad0b113afe3418ebea24b17442434c718b32150c6384be597ee2f92891c5d30ae944862eb8580a23f0e74250511da0662d2271ac0ed1c69446e19b8caa9edb09547b651198226128a88bcc090569445633685c90569082608a8208a22716a42b55111833e145a887c5cd04aa1712886c63b060d442e2e982051f213bd61558ef49ccb019462c4c6f8546188416b48a3819e39923fdc7fb18de228c57d51098bfe181422b85c49b87370c10a5107878e35b2629c03707c2314a880c4572201385621d83c91c2944161ed83b29e0305fc7804ded81ca37b2881c45509c2106a6ddcdbb0235358e0bf8d629fcb3f947fe42fb81ee0bea880c2a321e537b61518deca1ff031c727c13900e1388e14b8e22801f003c1d84dd38792393a10dc6210915005e2bf83db0962086c00b8dd29b7736ec03b50fd8daa1d341db458b89620eda1e2c58b08b60f1287dc0e11c5143e621c90f786e6104287ac6111b4139c63078e709ac710f46b150f380ca037405d420f8706083a6e7c37d1b9d322e0ce812298a7032c039471781a2184423846078552115c2dd860686a30d440be87168dbf09e406c411d823a1b7c72d4be599162f940988c528b0f150c2c350f192d213b44a650ef887614ac1e884708f2b02fc3ca45af884636842d787610e8e10426d0c4231b4143b606583eb08e2383c03850eb9c0211b260dc5f118351ae635c800f21d300541d850e7866a065c19750e581be42ba871c67908e942063269080a1c324d42778938a1bf17247634eb384460902670c5cf1d6532de65b857f19c10b8e7968ee50f1e18cc17150958b521924777cfe11e5935262e983a51a9132062d38c8084df09bc84a85688427036c77741d7842616120e7c1cf03ae0b8286ec63505c1436e3a1876ea1b3))) (q (q (ReplayFast.packedGroup 6 0x1473f4835800a3a7a404c0051ca520060028e208fff001471540bb800a02ea3fec0051a9d00be002802e8ff300146a047f78c02437c0ee43099c3a0c223f9c48b1d29165e6b685968fd7079c78547e98d2e434430a47e389da2b4a38ac5bd066919963d5907e8b2b00148a58bdf005d14b6754866d0b7220c225fc48b0c8112d62778ab08917001438a43ed800a28321aec0990505076682690448397091489041af864e0d92059c5cd0cd901a600288311d7209448a540659c063aea012c0ef0245005e1f68122800b005c0028329004900fe2cc8c96804b005c6b58004803715244554005803620d4002401b802e0c54002839f035e005c164806900ca006c012803f03b1019e3418d88807f005c08a82ea800b005c00281c70d0606bc0598f7b0a7d001600b8315007e3bfc0d7801705a6072c15680050ffa1fac7b785ab098e18643d687c11e462002002c005035e02cc00b82d3091600fc438806706ba12d4631406780d2019c18244b588ca2182192c5a52199085e1b8839283b3084411f41cb835e005c034806700ca0c9c25a835d060906ce34181c906d106be034806504820c5400b41478d06377204fc1b3013e06ba0a2d03d1a75046633f8f108163176483f40af88760ec2053c59f0fe501ae26a841a804f069c2964017802e009c058806b00d2164405986551c91009e00b8325000a01ac032886b11d61004201838b08be23cc1cf88d7004e3dcc477402780d201943228ee70b4a079c7aa81d2802f0c943fc800500d6019408c801710ea23cc4008401080620fc85b81450c423d3c0a34017864a1fe40028017107e3bfc831886b107601a403585910bae07646554017864a1fe400280af014e01ac034806700ca00fc0e580271dfe418c7b5886b0996164467a8c9918aa2fa464885d7075632ac2238016804f00fc19287f9016601ac0348065004e100c2ca81450b2210743108f5b028f02bc3fc80a7039600fc1928005028e069c10b84cb097e229210bc06b00ca33d45f48c91192a321c2208216823300146cb811910d50c96332831d064919963f4866511c20194035800510e6100c22f840107161fdc3f14119907e04623fbc97d12011f8e47e883f0fc51fa603580651e2e19947b98efe8ccb1fe419280050c8e1ffc332883d0b3e196c3e487350fd2418c43487f70462081442188088fef167c0348065181208f43fb886e9087051c0338065056e2f5c3e947e98c8e1ffc332883d0b3e196c3e2869700d60194201845f0fd2404447247f7855a1fca332c7ff000a1fdc41a866510d11fde3ff87f91086418c1cf87f690871fe40a380af014e01ac423883f007e072c26581a7108633d2423cf7d1d8e1fe400280af014e01ac034803f1912072c2658c85108732442bf8c98907f01ac0328e0c907b0014035806510e23c5c46e47ff9f361efc3c485430b36001441e8563071620d43ff483d936a0014430883580d6019420047ff905e21923fcc31b06491fce32385d90f851fb62eb907e828b01ac03481448fd301ac0328f168b63174c1cf8d16864b1fa42d88325105e1fcc27687ec864b3d8c3f485b10ffe0c941c5839f0fee0f9c3fc806900ce303240dc17f03591fa63f48125064a3d8c0a380af014e019c032883d12022f945fb81cb106a01a40338305143e303419b84a111de0d541cf90490e62238447e90710cfe3e3440d483d80ce01945f28067064a06840348305143e0cdc2508c0d07160e7c555883d098a211c44f483d9d42051a3f4c06700ca04545e74325828e3d8c3f481a11dfe16c4192906290771314431432580ce01a41828337000a0c9443145b1821a16c23f4c06700ca05345f290628cc312b4661448d8bb2184a0a3c85d107a20fc0a388550cc2216424687e9107601ac03285a508020e7c42547e980d6019c63984b11a4912360a388550cc22164322865d0f7a351c746848d0ce1198630480b3016201ac0348643109e18142ee8d2719a615fc69a448d8bae42dc4274147907e215441d806700ca3ec42468859098a1fa40e08146891b19ec3218537109e117c330884b12fa12341c584fd105e210a7d8c855107602cc05784f30a323ec442c867b0c86213c74687d50f1220bc330838b109642862a185990ac53ec62628fa70fd1215642a883d107611ec7d8483d907a00fa7d8c0651f61420e2628d949567070c5595057a296289612d83349437015484145b180ca019c0a541058b62184a011c02b004642840828e9c8d73415c50d8a2480230ddc1fb80ad0779003e35c8011001d309e042808b184d137e26f84551c3143f687e811a9c0b1494702515389da2cba700c439084e11ac7008094983f174460f4dd780c611246eb5151820612921cac0410729453e320914b893a452a8a6c1c102dd452e24d802ea2930e1463f5147887e183c238514581c20d7416b51438a7e064c29b514188f60ff287cc65b0f7e1e643e182610b653b863238ee0a1eb443c22b8e94a1df13342608960a1ab17342ae82530b8136ee0988dba85070954141488588ae2212863c0d107be43d23e5c0870f953c062558a4a9c0b10e40678f011c09286e51c84fd14353f8e7f18ba29d8313dc27a8ac88b63108c2d84e8b9d823a2c82e50bf8ff63422738c43f1ce1139e28584e6a16b00cc063813300dd416e044828b1bb1122e072848aa09b) (ReplayFast.packedGroup 6 0x1ff658f834b069a1ff429c8617101123ae74b8f58855f0abc09dc11f0b36169409d8c911749100610e802f0732292420048ab88ba0a8c05d413b823e16942d4865702762b7c2d38ac50446195463186810bae23ac25141f787423ac209dc13b03ee047c2d282230caa2d942eb88aa96cb088c32a858f12f318fc44f84a291570c4468b8caa827707dc1c1811f0b4a04ea188c31116ba13144bc4311899612f44b0413b877219545d78b7113222a9c25e86a50f921cd42758d9117360cdc24a8cf50276041c45541f78caa088c18d90910772020411f88a51d660c440fb8bed1ace04340ba41f78caa088c18d90910772020411f81f719092b9e27e86491a8e361c7c1857b1ec1296e6b6859108ae39224c0c241060e0ab419b835312773d746d344b7862a0b441b2448f8caa123c31f9019061a0ea408b84b68623195449d42018622080249dc2a1054644ca36bc4ed1af9047e49d86570ff6047c55586d716ca2ecc5dd811f14b62e1427e87d1130213146a283ab0f7a15ec6c38f6094b73e9c4c084c51776125469f46d79556167c5b18bb7164e167c33183c715321b5c5c084fd0fa225fc2628d4518160eac3df87bd0f920cdc19c833b0eea361c39a83311ec2054461081a506ea375a3e8c1c1063602043e846d78b3e2a647d3897f098a33b436b493b9276088c5dd8b650caa2b9c4c084c51a8a1ef452d8b851a6a337c69fceb91a4213cc4334d35970a349e1dc8ba095cf24ec1118b650caa047c3cb8ae709821a943de8a5b1f4e2e1252dcd51177524ee08f8b27023e16ac15782230caa195c49d85a7143e296c36b8d17866e2c7a49dc11f055e24ec11186550772345c53e8a9d098a35145d087bd1aa22a2268bc3b9023e0abc49d82230caa345c5d08b1f066e1b5c2628b4b09da2c1268bc3b917422e242768b32927716ac49d83b921e22e8624a8cf51ffa044c42742af8f2e0aba58fccfb06611e5e18d81c1044619541dc8081029e0534759823f021204040908557005e1d5480c858f03be0aac1dd8797066a02ec29c815f0c2d047e08f8ba10b3e2e7c58f838315252c7e08f8b5717422c7c5d14cfb9c3a0c3258fccfb098a25d458f8fa71fd933ee2cf8b9f0d4a1ef432a82230dae0cdc6908d5116e9008e32a810b00460c441118df899eb12547fe84a507420e6401786d30aaa057208fc11f09de2cba676c3371a41047e851811e99970d240914c978caa347463185d7066e44ca643c107005d32161118655037e0c5c0408eb3047e0b24642863f0ab235bc60c810902e9321618b80811d660b141118c85190d324632b84ef1af90d4608388dc82770d443e386990c92088c0d38e07055a08f4036813b022e42ea174c4ef14d9047e08f83411a42167c1c18c90823f047c2cf831b05d2332c54c42e9823e0c6c2f48c9705d2261439883371a424272398c1a706aa1cc43e0835116cd0ba611182e9066e33ae198852d9c3a42ea174c52d034e0ba2669c07f2255325e1f683371a42424a08fc11f192d332e4bf8bb70996167c36b8c95866e325264bc59f192a0cdc5db8d1d16c532566908c9189d62e0236bcd950f921cd4655860d06a5047e08f865504460c2c08b8fa9066e0fb42f4822305d2069c2968a3f1b2234fc39881e70dae08fc036813a8a5b32ac6ca860d1f690ba64c28d1d12b5047e7d483370b56195c1748fa9066e088c32a830b023e195c342834d06960ee40408eb3047e229416b82b5015a145c296909d1a3a13ac5a543ed953a347453e438386820c547d442e98b4e347455f4207953a44dc496420185d2081c100865504460c2c66583ed0aae0e0c80c4c5985d63164077830a990f19542c78c872031322680c838320cd321e1dd8602990b19541118eb30b1e0b1416885fb190a0d2405d4c8584820c1416881210175043e103810e98c713e425e83aa98b307dc4674c37986e250262ac245218931062799126934b1f7c4d24c3ba01a2b7241ecf0f0c710c9e193883c986f13145624c3383ce3a720d7c1c9035d303656584f709fa2af2344c6950bc21a225fbc6831be51fa62ed87e890a3071c4288dd28b4f2bac2d38afc97d32b4c27e8ac48bfb17ec2fe80ba8b1b17ec2c684531cf1165e2cb8e7897bf3c7446e4bd79f1a44525e7c7f909450b0e16182cb01752ba65748bcf084e108c6194bcf99d610bc61a4ae9986e33ec2158cec822b045474e81e7214e15aa50fcae91276131455f4a0d956e28062768ad4936b13b45674901898a2aa225ac4b515b523f655b84ef15c123ce56d84eb159d23be11f823b0096037404148eb913e163a340c63f0d01239611d90f3047d238631f8fc290c70b444314005800a415a46ec0051e8d209e0028826831b00140c648d7800a453a465c0052295231600291509157001461d48a5800a3ab2081c005020515de002857690470014411489f800a28020cbc005032d214600288508c5f001431742cf800a0b3a0ffc00503fd21d60028ef08aaf00142ab4313800a0c4a439c0051b9921c60028dce90df0014462486b800a37b2434c0051de921960028eae90c7001470f4861800a3cca42ec0051fcd17d600285f490b300148014855800a31021a1c0050685213e0028c589097001474341f7800a07da078c00501e1211e0028f80874700141d14843800a3bca41fc0051d4520f600288ca9077)) (q (ReplayFast.packedGroup 6 0xb5601185cf05aa3f6c2fa801d073e0d42121c0810636090a174c3a310ca15ba16fc3170692048418242278caa17e4113858e85ab32b401141bda0f23faa0d4c5531189047e1d288648207154c08140278b9e195479090730a9a015c82f903b044a0c2a011c11f004e19fc0d482d508f614dc75e862f0b92008c59984ed171212544178ecb1bc60e640b290768047008c2fb81a9037a009c08f82d508f619fc29b84f31d7a18bc2e482e90c020b7c0d091431d0a146422c845d07fa100c31583991cca304c11682ad0052354c19b893b06b10ba654e8a99125a29f454d84c51ee90b5608f8023004e18040de81a905aa195c50f84cd0b4625fa16ac11f0046009c0d484771b2a1ef417485a3157e2b9c16a8acc85d32cac2768b8105ab437c742420794da13b454441bd804e053c08f41a9804e047c33f85f70046166c0a78aab037a01f423d85371d7a13cc0d0862f0b92081c16a8b6d0352262a16ac2d505d213145838e8509da2d32174c3ab1f66381a16ac94f1d0a13b44b54207829e166c49781a914fd06f62cd85a9158224f40d4c4c50fed069e2768b90829f19fc08681c1094e14fc7c6901e804f053c0de80271746069c4ba8b57098a35143de8ae7212e2dd20d3c5f7029e009c54981bd0b462b645d1831b010204348078d8d1f4e052c1d0863d09322dd42008fe31301009e0a78fd3037a053c16a82070bd2191c2d1865d0f8e1f2434c87830e6a06a40d38d911c0e44e4275833706720cec6908f35115e009c17483aa835306a44ad420785aa06f40a785f714fa24b426583ed040e0cdc3de8d2115ce2a22249c2cd181d0ba62778e7085ab06f42d1814f06360b5408682e9097a363476584a7157e18f424b8f35074202044c0821d109d0ba618d814f05d106a627c86470d4a347463187bd03520cdc19c833b0bd615ec6c38ae71a421dac25c88af09263722174cfa70a1e3cd468342d5829e17dc174422191d634820dec14f00462edc5cf8b63192a34720a7c0230b36053c5d484eb212e2e420a7c59b0046053c59084ed212e2dda0a7c14f0b36008c0de8221226e13ac3e487351b220cdc2778d2116290886277894e837b17dc011859b09de29ba0a7c6d7023e008c18d808104422f5c086900f1b1a052c0a7866b074218fc24c8121080206f416a82411b16163470988228daf008c2cd85a915e6008c2cd85a915b62b0468e83371a4223ca2fbc11f08ff0d047f8447795d6168c5db44059fc62dd21dcd00b15b90d1e028817486431254320430b8ff21b4a16fc3a1080a011c25342d588ee11fc05d42cf84a20a02157c34b069a02ea078d11901e1084e0cc84e88403040c25141b98cfe0b7c1aa402380461cc2087c4cd159101f61668c1e8047047c03e802308f6404c111810f022f20d475e410f8bee0eec2c8407d8446195418a82d3059e42f47598049021e01f436b82130642084203ec31505a63acc85e8049044619548488c15037201f42ab83471a4602ea087c049062a088c32a83b90102316436b82108047088c16a82af021e008c10089370f2e045c3e6402380460c2a087c2af05aa088c18d810f06161e5c64b87cd93fa16a4519479793f216a450e430b940e16a451f42af85aa0c2c157802320a62d9424785d722350c2e16a830b040228e2185c2d50caa008c2758a31092a33d444f864085ab0c2c16a811f0caa088c60d87970f9a29f44948a7b1502132c89b87bf0f322d942eb83ab1d5613cc89a8a788f9b1e5c18582d5023e19541118c1b0f9a2a4c4958a95098a420c3df87bd0f32088c32a8b650bae35441d58eab150e13cc89a47cd844612f408b479786162a5a08bcd950f7a361c6a386451a3a397c27c8337022d0c2e18587318d02128c44f8c7f20cd0c2e16a83b906161cc43cb83b9174244723cbc657174213ac4ab473185aa0c2c25e84c507722e84696430b85aa047c32a8223061619146ca87c90e6a123c19b8cab06a6175c1568ff91d9e163c315863f19520fe411e81e71fae3e1a247c22319d5045e2eb8ecf075242ec08b84b886170b541858337023e19541118c1b091e1cc45b08bab0d4a2d943df85d70bee1e647559111080e3aa47fa47318e6225940d38c4901f213ac67a8b548e631a943e487351b2213bc4aa448f97461cc44c2430b84460c2c5b084ef161d0c2e32a86490d4a1ef46c3848f0c82227c67a8ff4855f0abc08f42d5823e305418d82230caa4244157868106163ff41808c7f118a155c4388079047d0abe18d808104423acc16682d5055d1b5e014830719960c2a2f9c3bb0175043e18d82230caa4244087458d859a0ad2157c6550be60ad405d85c90b1904ee1cc802e823f047c2d282af0b362da432b813b130e13142d386d71719169e3ef8d2109e6219c5e1413b855e195c3fd87d10275043e087855719110abe1c182230caa04ec08f85a50b520abc56287971a4e2d942eb85a5150616a45628c9d16e22c7c3fe833703421f3433942af855e088c32a813b023e16942d486571262169c4a09083098a1ef43408b1f0696354452d871915a524c611186550b4a0ee455384c517422d94498896f0bae2b7c81b899095bf1f6c39a8b1f1d2e1ff2553c2230caa16946938b6515be2a342d286a50f7a35445534adf9a4e192432a86a50f7a1f246c387350ffa06841aa8337091e42ec524c13d0945) (ReplayFast.packedGroup 6 0x2d368778c368bf7094c86a8e4b0bf6106a590c5d710f502c64e08a77167602c45a04b1594d240dc53348c584a62312432c86511ad09ce1398bf68b2f15542cb4b07a15a36ba581c38f048d25de31f85be8be72d6c2628976879f334c2f98590879333dc67783cf079109ae135887c931326244c740b5873e02d21c4c389005d2bae1d08ecc95cf19541118c1a860b0c1419848cb862617021c4c8cb0711187646a8c170c392b961c58f7895c319148024adf88ba31c256ec5dd20fd2b6e22e851895b3036429a8174950326344c785db13250a6614c8a8117a92b3679c82d6931326242ee899283e7057c24d841909d107be5d384ef1671001e0f7800703e52a9615182d686930d24552438988320e22543cd39150d2b2e4c789892182260a202c405171213ac5d14ab19792343a553c50f154d2abe2dc8334954f0444683412d9802323c0968c6886930d245c884f516d92a961a48ba882232df45f8811109ea2dca54dc4c509962c0a54cc5ff1442344254bc0ed1b752a56227848685330a64099812d18892a4e2a785cb10452a1e57d8ab708ca2b82540cbdd17c129067d58341060b387418243d587aa2fba264d0bf03b313240ec4a2194822882264c937099115fe661813118b515f6540857d0afe33e2540ccbd0af633221eaccbd07aa330253ed1090b8129ee24585c094f3326460e812d18e5099664d8c3104ca32c2537cc0d15963b045714a4197c6290251cc44f0a750f4e1e98a38899329bc26484bb12c529be4bd84c316bd28e66008d0307aa33da51bca371471296e3268fbc948339ec57e46d7a1861b5c29c446188c22d0a51fc48319fd28e65ae8baf09fa2dea51bd09f187e2dea519ccf9199215fc688494197922502510cae515f1287e7e0865a943b39b46e386170a7116362c68b1509d62c824fec5490bca3f1c2548582921b243427689088e3319fc23d8f972282450c6d444e782be1c6427388cb136b20d4889496b821a25aa4c8c6450bb643e24c5c649206644a24c3c495130b256c1bc84e88aaf155c36943db8ba20b3411183db050d26060d087d292ff057c1c342479d1e3aac7418297048d25be2ed8f14907b151441e8562859f00b416688a50ba20b3a4b5c1c102ea026c7978d8c92b712546bb87dc92af251c260893492ab0e2c417894f923213b448a45778226041c4324351995a33742bb839f194208341a849418bfe342a1e7d0e5079e3002212c5d91e3e1094309493b923624c62778914925f1fe41288f50925b2ef415b89e0925703448a349298c9a3d82479c0bf1481151e067854691d70a848a2415d80560572470c087184d231683585c08b5f10e42d7477b830a1dea361c1370d85228e0bf88a290cf130484a4547887637c200dc64f00350e361c685470ac51ff62768b968f9b118c69e43c999de33dc1e48d02843f133410f47c78c7a23823d3c49f0c81087e260892883cb087c0f2462da00e3fba2f4c5e90c591e5e47b8e8f11bd1e0e1d483fc83cb09440f2476b8d0637fa398ca21098a248236bc4510c05014e02984a68d33213c1cc885c880b3cd4202462f82b600ba2fcc09b154917de2cd895a86932ff427b8e72837706ec1a444f99fb6412c27c45eb955e13b48478acc8b4f412c2e785a3a0be3f6c427458d89da13bc5bb44f9a0be213a1edcf4b04790f4e1e98bfb07b633c225cc6450ce50eae0778c8a85ab0e74427404f809e014c0ba40238a9a1e9c1bb903a802f008c29b8016835313bc51b4017802e0b54011820903520806834839d040106a60d4859f209d06a650185a31485005e01185370352005c2d5859f00460eac1d2839d20d22b045558af31562420c3de8d470972153c60490c90806041c2768eb7159d12e65798aed17c61d6481b833709710eae0d480170b56167c0118d1504022b045798be3098a32ac1d5833709fa12e66908ace8353008c29b80170b56167c01181a9073a41a449e8ab10b56167c7d389b48353008c00b859f0b5608040d4893c84031a04250401785aa008c00b854f0b96302468a90c91fb6079c105839f193a0e8c10084b90b462b1455a84c51f0e13b407c8eb715a512e65778b37099a3e1c07c84ed1d6e2e32100c2d50046005c68a85cb20be3f6c604820b0ff20e7c25c85a30402250225cc2d50046005c68a85cb1fb60e8c27c8986802f008c2d382d509720e7c00b84c5105e2c2c2768b50802f0b542d38023073e005c64e858d168a13b44178b9a8b1b19743de908716de2b9c4178b92802f0b5425c801716d213142c645a789720b542d385a315ea2b1457e85e5098a420c1d587bf09e613f43cc8ad31d52101c7d645a785aa12e400b8aef099a163659b84ed0b4e2e3225cc023097214de1cf84a1016a125c24c84028973005c16a84b905aa005c2ff8023063614dc2d18af515fa17942c683a5073a3cdc67c857f199208741f6458d804606a60d4853d841607e442e4537802e0b5427ccb3709da3e9c5c641a98ae618fc2a881a88973261c2d18940802f0b54011854d002e1a0488f9066802f366c32a82230f4e116c62f8755002d051e164814688cf119c6df44778ba63572201c20b03f200ba200cf911fb6082c01743ed8ff2080200bc54d0caa1e9c2c783bb002d02d68188572802f195405a8c5f002e42ea1d1c54d074a0c2a1accc4d08ba14da1a4c50d0a79))))) (q (q (q (ReplayFast.packedGroup 6 0x353432d83370f7e1e6447490988ca319445bd8aa88b2744b42c94b7b89de361455e4b7996f2045c5624b7996f62b1c85189f916f2268c6cd8325157d2df60f3823896f32de42e68b790caa088c2cb4b7b96f219442aa82230b1d2de63338ac716f22dec6cd8abe96f72b0c2a28b7715912de63338ac7002e2b0c0f38239157e2b243228ee5044619542c7863f1bc1189e2e88ac50c4e2aa25bbc0171a252bce00b908a93b712a42588c72913f19bc4ed46d38cb637ec3238af28d0308340fe802e8c3703a45e645f98a9e3dc222dc063011611046ec42cf851a2f4208bc655022e12844bc8ae70d020d64167830b0bf20ad2167cae70d020d6424c82cf0569045e573822312f2163c80c845b044e0ddc369868107420fdc42781170c3608f40fa82b48da725e436944a5913e12921e9c3d314de3432589cb1309fa2c125bac12f02622faa029ccad03be428c029421183be428c1084b6f821a07040ba427d9bb609f46af4b63885e359470a4aa78186416a3d2c43908461e92389c0d11c4e1c4a3b5c7370549181636587430962111c87483cc8bf738f458344c99c3231c223bc5fb08ee132430281d9154e2ac4832460588ee194c0838df8899318140ec84c88c0b2dbc251447788ee17ee49b80171a1113267658aa688ef11dc7dc81d9211e2a9a23bc2230cce13221f6c4510c09040e09d85370276366418a8103002e0fb423b85fa87db0764684410382760fb408c831507da11dc08143ed9b320c540ec847f08c228fa03dc07b179e0874163cab1094504ee18a8a41027608743b583ec83ef0b1c487413b843a0fb418a8fab06820c2431e815b094a07dc09d4ab18c7a2d8a465c5ff0a1e0444558476b82261a621f6c34107da1aee18a8ebe80a708446a580528c0732f42238cc487db36640ec8315070611fc85f4301802e35320e4c4f30ce906ee1f687f9223d06be7098ea88207040c2fd41218b963572081c1c90ed638cc090850b092a040c0dd90ab0c760c040d745fb9aba172c182456f8b4217ea28ed0110a3a3a32162c6550a9a366c111901908b615bc16286030047008c68a456f8446153432a8d9b1a36406422d90b908060ddc68a856f18be0d9a081c495105e0e7408145fd8bba1aea08fc11f0aed0c26184833086bb08446a58fce816b3e9c05a42858a8a176c7924283859a17441418e931d8a095404c834d050a232a165ce931d8a0d2c14285fd05960d72142c55b02b6122c452809b050910867a084208ceb36e433a4b738226286c2524aeb82262baa5b7c65316c718fc86743899d9a044c083848b07112d5e89d90a0950f446434c468b86721a2a43cc9af03d6281a230ca87175a118457d42df83ea3f220a6c879176104860e486830a761dac22781c916ae146416f812102992d463228f9e918b39d416042038b9a403c7d38d8d074218fc46287f880b3026c101807b0742044c02c40b5a01e04341d080b4969b056c19a4adf95be16fa3abc7571d5504060ad810102dd12fe3fc84be800b057c75c911300092c565678858955f057c5578f06930f261c2504ae383ce2a52567c25b065d04a62eb8128953f007c6a54a959d26367c607424785b6091a0b0c1610fb928e611189fd810208fa4b2c543204515662ee8ce285a70b4c85e41bb85a20b1405d8487037507962ac81e483771a0c0dd495f819e358a2d7c3730b5d24b688790f508351ff6196817084e71a0c336834104e623622f9c5f3097a132c4af471989de22222fec5cd04aa3a5487385fd14f9189e2ed81048bf7177478a4359905e1c621abc54d073a069c2fd83a2847302c411bcc671529069e24a86d2816b07044fe40b1816a02c411b81a7056908de11c86570162087e6568b62816302d405881a79ea60e941ce884f0aa6094482040b198120d6451c8239002e2aac32d87c50f7a1e3434b8d47043e2aac32d87c50d2e1e343df87991d0a08dc1ab87fd016210940d343578cb61ef46c38d470f8a1a5c3138337065e091449685db1d1640fc1ab8ace925b11f44b28f1509da38ba313c7591a52353454f892d0d290d5e3e286970c2a1ef46c38d470f7e1e6478a8965162a149c81f82b7139908de64f862709da2b4c5a88b8d1f7a2e4a10fcaab043e2d3411b8357144241fa541c0a9036e055c7368170947307047d3810d1b1a129c1d28175143a2f3c497c21d125d27f650e817492170314700462796162d1459e8ab51f7a2cda1a3c109068d0d6660485cf195a11ec33f83590c4d087e266821f0982242a4abc50b082e3aa229fca390a7d0d5e1ab895714ae297c4fe8a5c94ff13bc5bc41038c82040c25143b99e0a0ee24b2cb35162e31d458449578982255a485c96112161f344a34957950629fc5fc8a66821f043c26284c11289043e08789648aef18fc2bb84a4847302d411c414d845a053218bc317097a131c564431792ae2b8a11cc2390592445c656823918120c5c23b8b61862a0c1254ac6550446008c83a43179c661dac0728a94860b0d0446c81e3060908e65b78c09062a0d0446c81e3060a08e418b836502823caa4abc4c116c10c06180814c9203255c266890096df3d4c1ce83a5109e09447c94b69870e261c8914319863240aa5b2c25b109d2d8e3428b5f8b9619b25aec15b21092d6e50b87cd140d1ff63fe8b40919323245034b578d0614ec1b2819f0a31) (q (ReplayFast.packedGroup 6 0x1a9c3b4807f8e2e331a006cbef0062037c660843d09a230ba000c08501be3304662843d09a202ac26e873711460174000800d17de037465a807f197e109c485841104be099c13185ad19363a44658407f80ba2fbc03f8d6c89bb134406f8cc1017a1a743af846b085e109c65d8cbf1ada330c1fb8bef0062393a268c0df1982330c25bc3e9198d0fbe4428cb081cb330c1f78cc681bf037c0728240891704e466144619e7a32fa20ac025189510162cc866487ff079c60442c5862a0b121f6c25510610f4e00b8f98870f07f4106886483df057c4d9833502ba0e1c1288865041a286c89141c983de0f4c0e48ced07fd07261ff82dd07da180433f8f11176a3eec5e28b39039244c43eb43ed87da2a845e0840513ca0adc1a9872d1a8e2f1459c81c989da2e3c0e487de880b2ce42768b8f02be3b2c3ef8f0716d603e42798ec5178a101c6028bbf178e19d479287d50c6a3d5a1ffcb8f09da2ce21f6c315006a0d047d5847f020606cc0af88ca87a7428c52243c58c9a176c817432389520c8a1b4d0a305810d8e0868d5886470f2c44c87490e761342183c0451822357a174c0b7090a18047b242d1923a24944be892084bb247448f8599124108b6277891a837f022472e41118752044411682330afa329466387b11a210446601857b180102c636d8e5a809f179c208403586820c5475f8fab02ae056c86c8d9908fe013c18a83832146236412c825b21660d041a781bf06d212dc1b2866b01760ab401a811101622aac2878ce91a1a28dc35c84050f86433444f40b18a9e2a4c058887b0bea2b7c11983ed07a504461a78d99068223647d590b304b6096423f8383062a013c86c815b037e12dc1b283690cd6055c05d80350222143c6864035802e09741f687ff0b7e4434114803484bb005c851825d1a2a1fec6be8ae91df630640228021047e0ffc1e28459006b044401a425d802e39b40ba805509162b7c0888d0119fa30e4230842705d235f20dfc1bf020501e659c8b431d1a2d1a01acce71a1e328c646817d053a0cf439286a10df22f44662822d181234345ff8017177200d44e2404f86820c1c7d5815b11b2096c0ab8863082a00bc229825905a221cc23f825d0d060d8c86c804f07063664604807900a2012c79d817480f31454081831500f20ffc3fd83d2809f097446c825b21663eac0ad886f06460d8c0278d1504210c8e1a0830791a2040a12ec8d90b7219b20e1c1c30175080608987f883c7067c41f4005800a199c00b8afa8173172c82f8c091a2a015c0fc884e800b2bf40028a61156a13b486c8ad2800b199c57d8dfb0f7a351c3df87990eea1c6c100800504720cdc198815b03ce02e4851868114060b9c07c8f7681730cdc19781df066205446908ad30cce2bec1838af504ba078c29380b905522bbc3e3906c860f00fc24890370bae19bc43d840709b90016100866715f635347cc8dfd09e606841838af5000a2fa2183c5d71b3639ea100cab5211e1f8a0ebcee915e100fe2f881d714ae00fc55f8ce103ae295c01f8abf04020c1c19182b50cfa2d7a191c1d714ae071c33e8aa909da2aec0af81711cc6035c2e3430783ae295c100867d007e3b5455f4201958a2b24563820115822f4c3de8d470f8a1a5c2ee859f1a9a0cdc84081d714ae1f0c28e82ad17ee2af20ebc1d715910986102823883af00fc55f82011582075c2ee8cad1589075e1009081007e2afc0eb8261158a0c1c5638323066e3d7c15b89a313660c74102907a864709845628307158e194c01f8abf0646153c7e58c091a2a429410581f906fa03dc017432383ae09845628307158e194c01f8abf040217fc18e8323040a329a183c2011582005c5e983010f8a0cdc34b907f13460cbc74982451dc22b0a130c03f195a2afa0ebc201210200fc55f81e703ae09843398f5f0faa1e641838ac5215230242a085b315850c1e156820115820adc82e89a31586174c349426183ae08048408ac1066e09841838ac5056e268c1988e93158641747708791158e1f6480a867102be29ba183cfb903ce00fc1838abe84c30cdc0eb81e7007e2afc13089a30ba63a4c561851f158a3ee4183451f84022b04840905d1dc21e843c88ac70e6a1f641ad86711dda147c55e426184c20cdc0eb81e7007e2afc1008ac104be19445628c0915863b8456390150569194660490a903c618ec313c755163d0c1e11c8ac683af0804840803f157e09140eb8f5f04c30cdc19741d7848a079c15682611346174c140403f807e268c0f58650807f00fc56182011592420456081d7158e166c843865a83af080456490811582150c7dc8653063a2b142cc81d70faa1f643c487990d2e1fa43138f2c83af17943ac8527066e1e6c183878b03ad194656482011582150c5bb8ac71f72194c18e861d158900fe1008ac921022b042a18651158e166c53589a3007e432c24946519f7200fe564803f14ae08045608ac50b32177433289a30ca20ab430a8e930f520cdc6bc4665a1ba1992328c20115822b2460781e711aa0ca619b8e92807f2b241008ac113f22b1c33e8329111e2b1401f81eb0ca127e656482011582166c5358651a166268a100c651040117c685189f88403080456485f1158a2afc5bc85d7158e1694474c2230caa353419b8c15163d17c61008ac9157e2de42eb85f1158619445638645002e) (ReplayFast.packedGroup 6 0x320c0b58c3080f700046548483090a114466387b50b2215f400b81c880630f64018405387b212b4018cdcb1bc900364ae85f712c5000e0018c83001a2fbc661857f026e04f4625401984be098c1338cb100a6326a006c031198204946ac807b1896439402383f9197a000c641816518ee32ec1b8806319860034618803d010a00c46608699105e07346ad813d198a316c44c80ed003101ee0188cc1024a3564380400d8006320c0b58c4b00f60032018c0310006320c0b58c4b012e003206bc457197d02f613d8e66814b331c6418cbd0876018c65a816718ee021c0b58611014a0d8465c8183051e1c4a052c5fb0475025e018807b824a3d2c0018c8302d601ea018c097006232ec0018c8318b6330c2bf812b17de312c0a1816507ee31dc65e84ad0239025e092800319062ac452440958546115c714400d801a2fba03fc0c521d6024a03bc3eb198500c6018804987be331a018cc3100622fbc629807f0d3d00c661880310092326c03b8cc68063331c0188c310466326c03bc561085e00f403b86ad188d01de39e83968063331c618842f018a32d411d8611006231dc03b846d0ec201fe3558c4680ef10ec21c843d197a32fc79e8cc48063184421780c50006320c0008031218e229c2368cbf199210dc21e8869198a32e443a82a902a632c2018c42f007a03143b187610e7a1aac04a825f04c632c4108855f072d000e018800280bf10bc78c4031824a3874018403b9992440465f40318062312c09a8cc2806304940778c8b024a122c5f78001008e020c0188cbd034233143ee803b1ab233046638cc30a7214942548b490cce005c7fd8bb08077049451d901c80630fdc008cab10941003609b8cc280131a8c3768c928007330c0978c5a800300040018c30800300c40568001015600446418843196a00245f78cc309a2037c660803b1bca1e54353825f04ce098c3b48c9b19621eec7488cc90b76003421c8cbe807700245f78cc3015204942bf8137082900c606f8431198100460048bef0062330c00084d101be330429590ff02721a7c35186ab0dda293463b8011197601fc213803a802300245f78cc30062134487f869f0d56037c6238cc08013034c61880df1982002465d842f1986036c641852b01ba32d426880bd188e1acc3b4805f08e500260048011197900260698c31010a036c64180dd196a330c00080df198202f403b8cbb0012109c65f83791f16440c26a8c7702f2025c3fa81551896039c0768c5b027e322a04bc43b00c614ac37286e10db61da405286e71d120acc0d8400981be330421d80db1906034c6188cc309a202a42a387630ec23754355852f1896025c00483b1095a035662d813f0049025e0698c3100ff02f4049407781b6320c0698c3109a2037c660842f007a151c3b1873d042d013e63b803b9efe32fa000c0df1982331400085211985003626880df198202f46638dc50c223b4a000ccc5000232f40018c310076320c06d804f001a32fa027c0db17de00c402780df198210f42688cd101c232d406d8bef010a018c06f8cc1087a134405e80ad015210bc0998cbb19620de4145841d0b5a01dc3818ddf0e0e1a8435b8f431bca061462d812518ee03d4091407784c60a2c031824918f2073464d886f01aa2a9c0c2818918ee03d462d403b810a018c06f8cc1087a134405e817f0076257c6ec807f17de037465a805f8c22331a01dc04f01be330421e80d717de037465a828f051632e4658805f0ec21d1c355803b197e0dd42138ed900ed00ee06f8cc1017a02ac2dd81330076326c748825f012d04ce217888506f232ea06bc0df198210f426880bd00fe1d8c218846a80ff00c426886a100fd013e03180df198210f426880bd1992035c65a80e101ba320c5f78133197e0dd4213846b1c0a1d8c3b084dd0e8e013a099ccc901ae32d406e8bef01c2320c03184d101be330405483ef0a0a1bf43b186a11bca0494099913c8a0b035c65a80e1190605fc06e8bef01be330421e84d1017a02b42ef85e316c632ec26e877d0a0e135435844dd89a202a46ea86a10b16379462d8125026704cc20a43ef97de00c4641808501be330426888a30d3a01fa06bc08500c6037c660843d09a202f4148860f1256257c3b1875f19061a843a987cb01b6062463b8bef18b637940928e1c80e712a4661400381ae034c1204001998a00040018cbf06fe01cc61880d707dd01ce6628001000632fc1bf807317de03741f7ccb505220a2c1f78cc880e7037c660843d09ba32d4070807289bb134402f876301ab1a846e24073990601cc35186ed0dc6330a039cc830062134403f400381be330421e84d100061d8c3b086a10e8e01cc65a80d701c203746188c8317de00c403fd0ff198501ce26880df19820a3c1458cb9196201cc618807f197637140088bee80ff0a9426d8077865a31da039c4d101a603545f78c8300ee42d4092913d1476312a001c4d101be330405e846b084e30c406b807f1969000606f8cc1198a10f40008c3101a6035c06a8cb500be2fbc64180df1982134405e848b00ba1d8c3af86a11146000c038405f89a2037c03f8cc08003037c6608cc5087a134405e80850002316c02f81890ea61afc3af872b08d6109c65f8d6109aa14142558cc28003037c6608cc5087a134405e80ad0156000464180db21f62fbc65a803100e6))) (q (q (ReplayFast.packedGroup 6 0xe40728cbf084e10e425b807e81cb039400680ed9d963582072ccc30c123304062800d189600e465e83d1087601fc2138cbf06f203b464180e509be128a072ccc1197a10ec66183d10c12000c662852121da11c45f7875f0c0a316c77580e481db10ec0068c4b00720f4403f8427197e0314001852b1d121d9437681ad149a05fc07640318a4a00c2076cc7722063312072c1410206364a06fcd611979035e00182a3055632d465c80d5819a386a05fc89921123a9a058cc7701d63d12007c00f21d9025e001819d0326316c30f8c8280f7382470787a4809b0f8c663403d998600461eb8cc6801f182c663400d998600340078c310002013404e86010006004465d803d198205ac641816918ee05e428d80cf035a1bac3508e0917de1bbc3b48dd50dce0f7429c80b1012e32f403d8c6e812f025c6b0846b084632fa058c011105d025e21f8439199232fc3f786d11f2a32e465885ad1cad00f60088cbb001e30c40b58c8302d231dc0bc800d0a36000c01e8bef018e06b437586a11b7a331a01ec00f186201340068001007a11341fc809d0c02121a01eccbd002232ec1b88cc30796003c618816b190605a463b8179009a00340018001013a00f46088d5f21b6331201ec25f0a36000c65a80cd035a1bac6ea86f31132331413e8d5f193609dc0218cb1198e074471b4011801e30c40b58c8302d231dc0bc804d001a000400880b1007a0d8c5f7403d997a146c00180c7035a1bac37686a1007a326c7b4805587b2330a01ec0d90dbe09d413e8cb51962180c72a4011801e30c40b58c8302d231dc0bc800d0a36000c66080cf035a1bac3508011007a2fbc1ea8e0a807b33040088cbd0876003c618816b1906003428d8003019e330c29c83d1023a316c09f83aa8023003c618804d0002004406f8bee8023003c618816b190605a463b8179001a146c0018cc1019e06b437586a11c1601dc660400f801a146c0088cbb001e2fbc01e8c8300aa330403b8031817e000c6f280310d463314376881a80ab025c63b803d1906003c5f78011197601540068cc3017e146c0018001016232f41ec8de50d3e1a8c35586ed035a1b8c0be8cc51972113c0cb8801196223cc65a40b187ea11344cd8cad090d025e01e8c83001e2fbc006851b0006293437586a101ca379201ec00f002232ec006816518ee00f409e8c5a807b000c0c0803d0a6233146618f010d9a1b747d284d509b6355c65f403d816233045f780030d3a01dc6f2400f802232ec0068003198600f404b8cc101aa320c0b2814318ee0f1c1fb8cc7197a10ec09e8c5b095a0604076800f1aea43f41448e7d0afa035c41a40d5812e33040068011197600f40008cc3011a146c00181a10a7205c40cc811b197a0f4421d80d5023b05ec30f84ad008e1b9a08dc05501bf0fdc097409780220d8c65d403d818a03046608c8303823562008c00d0a36000c00880c5017e03046608bef190614c40a18cc3198a0fe46638cbd002e0c8a008ccc30716037c62d803d012e2fbc09f8010812f31dc006851b00060f946f286a30dda293409e8c82807b037c62d8001032a0594641803d197a0f2c1b88f19085e10ac6608cbf10e6025c5f78de9198a13844f182591fa9025e09f8e1c807b0594641803d001a146c0018001012e024c35486af0e6e1bb40d680a302fe05f46628cb908b23cf40cb8809197e3c6c87b4097885e10ac6608097197d037e01e800d0a36000c06f84ad095632f4662811b02ca320c30f86e90d56024c2158460823731dc0768181007a10cc04986a90db6055426a8d6109b232fa06fc00d10a200f4001811b0e921abc06f8c47012632f4660842b197e358426a809718ee060471a40979f2a113400680011e7a05946628c8321be37a404b84868237003428d80031ae61bb4525861f18ee059464140df86e20f2c01e851b0006225444c83b5076220a46608cc50af2028c2248cbf0a6233246418ccd04be15b465a82630c0e32c206ecde5017e3982027c45d0175011e3a186cb0762005408d4031819e000c6f2869f0d461aac3768edb149a013a006c00300623304661800d096e011c08e40b789560372023c0b7197a011c1bb80311982330c006852101bb391c6624047808e2fbc0188cc11986003405b8cbd197620bc06f80031c121a9c3b487a501b9011e0068001008e04be0868082823b043449c40b7998600c466083d1001a00fc086812e80f712b4097813f18b500360868cc7198600c46608003023a0e7c09983f700f600341dd80b70a5614846418ad1198902de4ba897b0b4a045c188400d998e330c001887d04d6003405b8cc5004a12ac62d407b9ad201ec13581ae8267331c66180311982000c65e812f128e256423289610f6a005c4b1412f895212b466283ab18b504ae2958c82823b330c6608003197620bc1fe8d61197e108c4a580df8a5614846418cc50326116428840dd9ada32fa018c10d006220bc03d409787f22fba03dc0030a1e259c6624031800232a46618cbd00f60f1c1fd8399198e00c46ab8f4f0896122404b80db02c205dc5f78cc3220631dc0c9819d1906316c0638a9681b718242d68cbd000202ec1898289199215f422490d6812f12b42548c5b198a06747b3403180f60fec5f783c7000232a465e8cc3093e32fc0188cc50a1e084c7b3403186ea000c25490db0062) (ReplayFast.packedGroup 6 0x202062c063197a030e006881107f23d2472140bf998a117406780c1019a33046188cb50c420c1c7814077812a33240228cb9198605f40108cbf01161adc35587530dce02846188dd90e7a000c6df80d51c82146c65a8cc104360fec6638077197502860be800d1896000c0098c2901aa06ac12f8cb5069e15b204ac045197205f46618cc5004232fc045800d1896000c2eb829d00fe32ec04a8c310072030400980bf00ba204465e806306ea375c74081110dce035465a405d80ba028205fc0951862004c03f8cbb1986331404fc811002232f204ac07f197633140008095078e01b4660844f013e036204ac04519720a740be8cc3004232fc045800d189602545f7805d0066031c050cdad21fd025603f8cbb008a32e414e8cc3198a00040488cbd00c60254660844f01b20fec04fd1251abe121204ac17d004232fc0458003019e14ac6df409187ee39ba040c021197e0dcc0068c4b0082000c1c9873f0d8e03fa03fc00d214d01de0108cbf06e6003462583950ac2396464d4045808a01be00684a6808b33140cf8001008a113c41f8cb11986008465f8811197a0dd466383d7101220046648f1b052615f465a83b30c1a1d2a00ac015198d01166618cc5004232fc0068c4b0006000466080130a5630c44048cc9008a2fbc019807b07d643fc8768cbb0d3a183c02886ff196a027477d8e5904be32c464d81d11c4501166618cc1000233140098c311012332403680cf0a56011465e8021197e0dd4663860b076637543b18e88808b00044048cc9033e008465f8459008a02ec41f8289054232c465a892b0c1e1d9c2d78773197617b41bb83f7077d01b666183c707ba0f4465d8e6f1979011601080010fde067c41f8f1a80770004308860b196a22ac6644021801a03b401d8cc5198632f42548603001a312c0108c7701d6000c05f8cbb17ea3304290877b09aa331c718857d0b2225744508b588077137c018c00d094500860108cc1198600c4662845509c21ac465d800d1896000c01d8c5b01d23a9c3608743112a037a01dc031198a066422a803b1862000407a80451b3a0abc6a94045807630c40228031198a138407a84550332389420f8adb0fe500c60108cc1007630c46618407001a312c00185210062059c641817f00de033c0d686eb0d9e1dc444d8c5b032a03d4072806d000202ec03b841c80632fbc0658030804300840068eca80ef16b414480451c4a00bc12f824f039a435465882491376035a037c52300060dbc1bc837f197632f41e584a901410086000803b18620084662844b1986000c3588d610836059c65d8cbd06de320c1e590da804313840cc910313c600842ad809d0b9a3a546af8dea80bf00040c7814101060074091403b801a004c5fa84a68063330c65f800d18962fbc0198003006233041f580710d3a1a8c3a1873b00da017c01d406d8a4232fc0018453197a12a4267405f801a3b2c358403189e6330c0068c4b17de00cc0018001089600c42428489078e01c434e87430d96226c62d805f1e9e32a465e8603198e12a406d83b702ee066c2be86b5197216ec14a405f9986003401dccbb113203b465e40318a36330c0068c4b17de00cc001806f0d461cec0188cbb07ca134c00b8cc6806300345fa401f803e2f3a00cc0310032331a018cc9b04ce32d40468265001a0004018803b029e23ba01dc29f04be406c16b40318076004a00cc00d189600e400a8c9b1992006465a8013006200ee1fd823e80631894241401984ce0a4430682be802b004c0068c4b007200545f783fb046632d40188cc90522183415f8019000900c6009801517de00c422883fb001a103c01f8cbd00e633140cc8f88806300545f78233196a030c0068c4b007200c412f803b012100c6009801500622fba01dc00d189631dc00186ad0d8a2f9a018d0a31ab20fec02b8a9f03f206ea00ac013001a312c01c800300da37943ce869d0d3e1a8c39187430d9636d43768c51002a2f9c63b4015996a097c02b800d1896000c018803b1992017c4cd8cbd220a005407f405f999216047a78cbf00be32f41fa8377089a4184289405f86ea441201dc0030002114431082a3154a3c0c0c6834f0a36027c6414031996a00346258003065a0a7c65c87ff198a186c7088c5b1992065443540138076090401d8bef198201dc01d811b04be2fbc02f801300ae0034625810301d631dc0748c5b0016039c03f8cc1018a00e4001800101ba379421386a1197e0de442a910303be3314658843d0062320c04a88eb199232e40c581be8077004c0068c4b020603a462d80eb18ee01fc6608cc7046632d4308812f000a0fa46614013801a312c08180e918b603ac63b819500be01fc660808d0002326c11f801304be09941338cb5053e0b5c1a7803b0102290201dccc7001a312c00188ef0282330c64183e90a560014726860b084e00ea009ccc7047e326c0068c4b020603ac63b80e918b6004c02f807f1982031401c800301221ab4379877103e204bc4778cc307d200142d281410256134a097c0811c39046e5f780030d35040e6608431198203140068c4b0072000c76b40e587a2441c65e405f998232ec0248cc11976000c0068c4b188e1ab436280c51d4e005402f407f998203140068c4b0072000c661807f19760f74623805f0d5a00543e7407f99861824660800d1896)) (q (ReplayFast.packedGroup 6 0x3e2a28549123a442c48f4007802e37ec3de8d470f7e1e6416080070bae0032003c1e704be005c6fd87c50f1a1efc3cc82c11222003c19b8339065e0914247891f0bca3b7c84c8bd10a12001a007c0171bf61ef46a3864505821d6418089210bca0b3448f8655044618ac11e820f0b21003647884b88017191c50f858480130ebc2a58582800718dc6014001800600346258021197e0024641800b00022fbc019800f078e01fc65d83f51982032c038869f1b6a00442138c3102ce39a463b4011800600045f7800f078e00346258033001601fc65d83f51982032c03886a70ed2008465f8439198e330c0048c8308d611b42908cc5032600ea007c00b001e0ef41c08030801f003c65d800117de002c0108cbf0006113422c8cc1198a0f84704807b007e1a7427a876a801f0034625800117de00cc005800306ee103c1de9039198210dc22c8cc9198a330c290800e800300446608cc3198e0fa4661800b00de0fdc1bb80091906000402580830282316c05b803e8023002c207806e80170024641800d0016004c00881411c7100465f78015001a312c0198011004232fc65e800300e9004e0108cbf002232f400c88290e921cec009851b0006133c66140198012320c00583c700be0f52009c0091906004c61881671982002c00c80cb01a22fbc65a89e7017a364a00cc021197e004465e88290e9a1a9c0048c83002630c40b38cc1001600346258003000234bc5f789e71b26027416480a4802300645f780091906002c65e8cc307b212a4662803d003a322c0e080091906002c0c78cbd00823d9c6188cc100a2004465d403d997a330c2548cc500322fbc0048c83001a00f465e8cc307b200c400580f7001a312c01980091906063c0108cbf197a0dd4031808b0006010461881671ece31dc66080eb019600440388cbb0d3a0dec34381cd005d01060048c830016063c7b38012807b070416340198012320c005800d02820b1a005ccbd18b619840058c5b004232fc65e8019007a20a200cc00d189603a40108cbf06ea110400180010e8a1d243a38d7308220f345258187198a31dc65c8809065a3c6a00ac055197900460048c830326008465f844100063824065869d0d4e39dc39b87691c7e0a946d085d909aa37ac664400b98b6008465f8cbd001632ec2158c31001a312c0748021197e11040048c830006059c63b8cc303020f2c2568ea7008e1b02005cc5b0016330465e80091906000400a8c3100322fbc1fd8041198a062400840418a6232ba008ccc3095a00346258021197e000c78986d50e9a00444144019804232fc00180531985005662d800b1982008465f8cbd08820024641800d1896000c0b38c770302005465a801917de00cc0648cc307b212b403880470d390066515823a802b01446088e670c4a14d4241908d07f6052a005c00d189603a40108cbf197a0dd403180091906022c0018001084e108c6188cbb1cda059c63b81810016034465a827104f2330c6588c9b095a35d40e8868e801706040068c4b01d232f40048c83004232fc00586cd0d9e1b7422d81550512136c6628193107611746648291052e32d41388cb0801706040068c4b197a000c3308f128013000c005817f002a33040678525035a1bac00c8015002630c40208cbb0002014404e800906ee0e9c8858f36803300546608cbd00320f446614019804232fc1ba8dd5002a330400c80ae808300540058cc10a4a008465f844302fe000c2118049019e11ac3b286ed035900260058015198214940678021197e110c0068c4b078e002465d804106e6108c27d4009808a32f41e3801500163304292817f001a312c1fb8cc300122fba022c3c7002a002c660817f004232fc0018375198612a405787490dda390200cc0730015005603780191986004400a4019881e32f200accc3001605fc0d0800d1896000c000852300122fbc02583fb1ab2052400a81ad018203346188cb51456036416682e90032120c07a914c802b002c0bf8021197e003462586e90dba02c437486ab002a00040068c4b001605fc291800917de0fec06c82e9009628ac0d08d59029203d400cc021198e08ec43582c318223bec2268a7b1e363ffc2be8aec802b06840068c4b001605fc291800917de35640a48c3102da065400a800d189630a464d801917b621ac65a40098066002487f400b804232fc662800b088210e465e8cc1008a204465d4045998a008465f800b088232f42228cc9008a330c0068c4b009a2fbc01990ff0d461bb434f86f1014610dc00083730726102444e8c770332035c05d404d998a008465f800b088232f421c80c31981011666183c71cde013465d400b998a002c022806d19810116661800b198a01fc04f8cba801702546648045197205f46618cc5004232fc045800d189600040058bef0066031c87f805d0d3e1a8c14782950d561bb465a88270142025c0cc8c310a5631dc1388cc10d86036465d400b812a33240228cb9198633140d08021197e00346258001017e002c03b828f052a32d441382330332067464d8c77029203ac0408d59198e32ec2b08373225e0e543a086c8810300346258cc5012a33240008045197202fc0058077052a209c0cc8c7701d6067462d817d1986000c660852b1b6e047465d80911979002e6628021197e002c0318cbd018a33040488cbb0846) (ReplayFast.packedGroup 6 0x8e4340807a817b01b400b80b7029e0704894865b0f7a351c3e2869717062e145c485db0f72310430940b7816e2d2c26289688173131400340b7847207e410582d510b902560f3809480db005c0368ecb199e20bc07c810d00aa0e2c49b85f3073e0b8c2f4406d80da02dc05c8d2d098a2d242768a9a817340b4807901713160e2c00e8fee816f132c27784eb097a2c047d3894680db195c0ec83b9062e363408684970932129c05b84c700d902de322838b003a3fbc11c8681056902d68518054816316940e440af8582005c78540a59e16428c0f58006801b433400640a38c66028600b865a80e701cc00280a1127e028c02985ea814701cc00280a3128619e405088b1127d028e03980a5014600344a281e7000a028449f8a6b0926241a052c073000a166c08b893c8147428c27f800680e700340398943014617ac2d289451bf61f2439a9021120e13fc0f380a1127e00d454a89268147028405c893e80e7028c48390a3000e251432980a1127e00dc18e81eb0c3a24f42aa80728147028449f85cd1dda4382050d0a3000e027c050831d0f5e19ec23b40a181420032024c1e70091028605080050146046487040a39286005c2f589451bf615145bb90cd0f8a079c48385d1059a0f6c3c085e5127902864a18017013e17ac4a28dfb0a8a19142ed87bf0f8a3b943cc8697020a24d204fc55f006d00263278008813b00d418240978b4a184a04ac31b1471024601a8fb6810307d40f2407f8026293a03dc051143901de1e383c880e30aac36b406d897a00fa01bc5eb0cce01b4038803680eb18bc6bf407180ea2adc03884ed15aa057c4c2863d03dd01c60388ab680eb0b7411c826103f2360c0ad8860806f00dc2f5407189da3a1456a4037806e01c2039c65504463222038c53d0ae500de03686670aa632b401b82391ea62adc276913f15a900de2a6806d0bfe288431d8667040a00dc0388d1119b6005c11481c9142228ca038c2310456339400b81c9078232da01bc5ff144200140388315046a08ac03780170da634646118cd50f7e00dc257828d0e361a740e78dc280e334447db801700df298c15b89ac80db199c036811900de2bfc0398005156e26cc4d68071007d01ce2eb8d9b03ad01c601a8a63056e19347af833709da348456a406f8232001401a80170472079c102820b03f200fc324806f1a2a00d411c81e7002e00fc324865b0f7e1c6c17082db05b20b9c3e487350f7a351c3e2878d023200141d181bb00e2201c405899d1352241c74685dd1a5203f40d2818b0a0200243454071802e196c3de8d470472079c01a805f14ba29542768d2919da2962037ca6500be26ba036c0350cce087a031c0171bf5017e32d87bf0f8a1c2c34b805d9a76072c83f4055a12e4142029c5f9195901362eb8c4280930b247d58341062a0d9c1b281671ba1011e2d486490cb21f143c6874f0f7e1e242a183ad19c634dc2b3858705360fca008c5dd0b3e40d2007c403047100368518007927640544918007123a00340238920801b2454277891b0232247400389231b322444321800d123a247c49289150cf63ee4490825d0bba00442768919092a20bc765898507160b4422f81651ca10036321891f123a249448b864d122a19ec48990270b3a1e1c3bc89651f7a248445882c0800f195c0078007001e195c006891f058215140268921124a2ddc0f382d2801f195c00780491249003e4928657001d013649889251236013432b800f009101362d286570582001c34189250bb60c5462e4007924a001c491400d858215144918f9b0f7e1ef43cc8d47124a1794006404b848a2362024c04912222d8402480351221012649180490b4a166c4908117123d012648289230c8a1f9c3f28dfb00921f143e4891f0d2e1cd448a84ef022e248415b907f0bc2178c80281d30fa60cec2334049924625541f3400f92460ca4007891f0b363e6427987df129d003e12a89231eda434c49085d70b4a003a023c0470a6e244a023c0490f8a1a5c02340498b5637ec4924047922a118c2d582390c3201244888047058225bc4924049856e08144824047824208b2022d0a3140901066368570807b15442ba403b868a0daa019c2571fa900c60af876f048a0cd200cc18b0679004e50981a90026006451e8c9d0e621bdc80780b50716080c010c2c1003b005c772401980261cc481686f6802b00d41604013985a28b46768a51185a28b400982391fa20c041e985d709e63aa400c88c5083200542c04019802629443148300802b077c0b1802e802728f45288017185a28b424a80130a82150c0d38a42802737847d040118022241483f894f0f561e2424a8aeb105e1a641c58ffd2142247a008c00f1bce247c2a1864b065219cc3b687d50fae117c3c4878b0ac6160c1c58782801f248c1948d4c800f0b0400b89110c8a37ec3df87c50f7a1e243cc878d0d2e351c003800f123a3c2c2a28ee50022247c2f28edf1df23f1c2c18fad0fc2111c1ba84d708523e3a008c2c1002e001c4828dfb0f7e1e2448887990f8a1a5c3de8d47001e247478585451322045c490400f920a005c007891f0caa088c11c8d9b0a9a07e42eb907f0972248419b8f211f5221c417d830c801f0b047e38fad09e6101c26b8ea91231001e00b8dfb0f7a351c3df87990f120b0400780071e1624748858527123d)))) (q (q (ReplayFast.packedGroup 6 0xcdc7af804d159500c601887910fb233b43ac40498082057c4c78049056e243c4d9820516d1012602089630c9a01242a78d21066e3d7c0d3898880932a046768f5e8083254c277897b21be2ab200ac0d5002a1efc0204015802a0354020c063014219244544015a1460104024870b002a0214044842d10063a6c4198ec7100610b406a80b509f220b2020c0490f7a351c8518055008209542e680d50cae3b1c412807f1072192419480dc80931c6c385808501120124029805703ce0b9c07c8ecd04da021a02bc053009203543858085011208e402b80eb1042021e06f880c80af0104766815f03e6044c0838a25005d014e02480d50e16010404280890716014c11c8057104220341f384ed0cc6203c2aa81a680af1c2c0208015010a022440a88831d36237c2e48ec709de231a029c38b05ba1c6c385804103ce078402b82e701f2021c02985cb073a3adc8428b15065a030a043c0d50e360b8431a8789002e159a029c0d71029012602083ed002a1f2439a804115c601044d980eb01aa005c27f404181b61efc02080491112035400b878900a60e2c1f385630cc615042768655064222d2029c4a10092222424a84ed1169012606a801700820124747404181aa010404388db002e08e402988f70b9e046446684eb116a057c690815d216231f417a838680a7035402088db0472005447d80630f7e1c2c04280891d36081440c404181aa005c02080498f361f0406c40418092198c02080e91d4a18a447340418092198c32a808b0112014c02088830b6e15042768321115d010606a8655002e022c04280890a9a41cc11380410842336461e82751d2101062e7854d00823c8483980d50caa005c045808906fa235c0de81df19b1014e06a80490cc6005c045808911be222c11c81e70b6e18d427688b920da001c0ff8df51065012604580890a9216da00ac01500a6035400b865b0c8e0e0c331401580a61efc3cc8015009211fc07240eb915e13b444140e5806a1e5a024d0a30f7e1e6438d803508fe20cc47b804903ce022c0448f8505c103763398d290bae434c33140d7810a022413640498472035200ac0d50f7e1e64029801701ae3a3c02490cd21460052024c0530f7e1e2406b87991d1e037407280d5002e00d4160804909fd039606a8017010e022c04282ed061e233c17581fb03ce205c2b286630a82039463d81691869039632a80f3229200ba06ec0351031035e3df80dd01ca037401a80d70eba03ac6ae88cc81d700d438c40d78f7e1c2c06a80850112035a072c79901aa02247708ea50c52198a06ec03511b603a4473405381ca014c40280d5002e021404490cd109a03743df870b01ad03a606a808b011233cc031405380a6215c06a808b011203743df87bd0f32351c42f85b510a63a4c19b83011a5203a206ec0d5002e196c324884081af2df41364053a146207c0298119109a19fc06a801701ae217c53580b31009014e06a805301ae0ffc42680b50506201206bc85301b61efc3cc8e8f01b9014e06a805310a6005c06b80dd8b4e213206dc0d5002e0366003865e81af3c2c4438e8e80a7212406a8053109a02d440283ed1d26217c422833709ee0f4a06ac0db01ba0364387873301aa036c42d80eb103a035c47f82b71f3a348206bc0db01ae0364384877f0232238c74790df11f1036606d80eb103a035c06a885b010a022474d88ff0232238c41080d881d7035c06d8087010a0224075815f07da240c47c80ed184a238430088ff0da2176c61540ed81d6035c04d809900d2142c28680bb049a3f52075c0db01b903a6094866281af035c06dd015212e036a073c15705850396851881e81b7204c06d40df89da203a06ac3410d76035206ec8bf09da224206dc8ad09da21fa06bc0d711a50366851883681ab03546cc80d789de224206acd9911a5033631f8495092e24b2065cb65066902d600b90cd0169032601b8a048107050c04180d302e1031e01685cd0aba094c06140c59c7600ba03bc0c50ff601da062c7fb1531030e2e08fbf0b8902e653c8b750171030625384a11ea20802027c193009d02fe1a1833081732f8409c8c56814b1ff413f40958caa165a036d0a30025008624c84970d0208e200ed0a300fd001e556806d002e001c27680950abe029480781c11b1a0434085838b068e1fe41f3801f003a19247728021166a13fc11281e7063627f200ec01d1611029604a800709da005c05284c5161202e41c5801d803a191458740b9894e4164250811314121fe427f90cd03ce24bc4d840a5802e25444a385450c92196c7728d550f7e0e2c0f38789094e128405281130ff224bc48440b780e6131401f4095800e13b403680951202403c0e08b6f1b1a04341a387f9003e08e40fe807a812b001c2768017012a08e4104902d1d92079c07c80b705ce1c843e48dfb0cb6192458740b78172282204ac00709da01b400b8b05165a1314324894d0cb6053c3de8b2f1a8e01461e28b32800f02dc03680172252196c3df878900a2025400e8f0b1866196c3df87891e16010c3de883d0f32001c2628a191602225c86680bc800f1e2478580430f32029400387f1129202f616d8429160502565a784c512d901462af80172252196c3df8789201e2dbc086838b00a2007c1f38ee50ad602545c540b780da02dc80781c116de363424b8499017a) (q (ReplayFast.packedGroup 6 0x1efc3c48005002e0f0c01f90a3066e02f42a0855d0aca158c43c838b0016302c27e8389009102f6056864106421322051c2230caa15542c9408b836e0714299808b1a1234c469289db1c3a0bcc198408b9ada208c2aa8a1080df011401b808b00de0a0c4d3408b80ae17aa037c5eb00ae02d201bc045214600dc0378cad000901be01087c50d2e1efc3858017011608e40f3805d00dd00de2af8037008a428c130899480df00d44f7406584c201160228ab7140203242f580bd14c6028c00280cf135a01bc0f5815f1a420cd419b8245028a0192067c0c915fe17ac0518005007e19341f687df1e0e2bdc2798407050903262af82dd0191030e3cd87d708dd02f659388fc81472834656908e812b082c11c406180722732005c5dd0b32150c010800b1d8600446f783010f8a0b3c3c686970df21d44808843b01a20182049c1e7048500f61ce803c8123125c6e0403984463054296402780421efc38d8027007208e40f386690a9a3ddc833403980421efc38d823903ce009c17380f91d91009e29b90a30072004c013823903ce00843e28697002e024c04a80a113de02444f840a18c8a0adc02f908b058102565ad89f48127442c8518039002600843e28697002e265c4ca80918c523c5201cd0a302320152013d0a30072009c00940398c120b12010d0a30042005c6fd80a10c92288c01c89c70cbe001c3238b6d0aaa0b7c02c830a8043005c6fd80a10c92288c01c89c70042197c087896b062d00860508647002e37ec3248b6d0cbe001c1ab8021094100e601c80171bf602843248b710cbe001c8668b670117006411c408982fa10fc067833f0e5201fa01cc0170cbe028432386491bf6001c5738b6c8033005c0f380890e1a1eb402e825f03f2082c01a8019048a09a4136808b0c1e10c401c8a77150a299c27984fd0b2a29a201cc03503ce005c5a8865b0f7e1c6c17380f90071022e01a81f903ce02243d680170c26175c43d808b080621bc7f4408b811a005c5a8865b0f7e1c6c17380f91e9900e60ad8b068033005c0f380890e1a1eb402e80350b02175c30a861305620ae45a8865b0f7e1c6c17082e705b2006413684310072024c35686f9042a335c1158cb28033079c00b80890e1a1eb402e85810bae18541588035041607e42a785ad03ce02243eb801716a2196c3df87c50e361e34170863505b2092c38187050df21c9c0ea8585011612e400c8a8481170c2c55140898e3a1f0405182e0802b005439c4061802a0182043c0150d6d021600a875280ff005435e406586a6298a000c655012200042f58065000200da032c0172146001450389ef132a191415b8af305822df402f4001a14619540488579000a088c7d48001066e019450389ef15c22652032c015002e001419284ff135e26743228ed107a61a246fe406380ae001419280170d0600d418a8147135626bc2ed8c5c80af437c08b80170da61ef46a387bf0f32428c02b8a07058227fc7e38fad09e6101c754803f09fa27ea02bc0170da6015c33f81eb1f1a26ac4d489a1135e1ef46a387bf0f323f1c7d6840b09e6269202bc01709fe19fc00b90a3140e018c3df88b10f1202bc78590dd0c0226aa029c7f7056901268048a28808f28b44e890cd1709010615b91290f85008e01186671739008e020801700462b5c0238b892252196c3df871b0472347c7644047808e275400b90cc808f005c043802315ae13fc02c86992252196c3df87990f121ef40f6825f11822c740638b97000e3bbc05e883c8047011c02b8023173a0cac0298d08808f008c5ce805721c62e6c2d080488047005c02b80530cbe1efc3c4831b00462e6c03289d5059a011c5c88ae70446442c5cb823b0fd62e22032c0231736428c51883c7219a32b45c4404780462e6c029865f0f7e1e241e38cad1712409c58e402380a6197c3e286970f7e1e640118b97008e2e442128b1c808f014c32f87c50d2e019454880471712442c6cd87ed13a9011e029865f0f7e008c5cb878905ca2c72011c057214628c41e3807f00462e2402383911639008e1118655004501fe029865f0f8a1a5c0328a9100fe275469e8463163901fe13080530c12015c18d8657078e42fa032c05700a636ac5cd88d9070600d41228b911d162e5a02bc085152201fc5ce80570d06071c0328b8904c208e409090551b022362043c2611711021603f8b9d2252021407c80651712169c13082391eee2e6c4ea81e7041607e42d5805f00e9019600a90a3146225cc04280fb01fa01fc5ce8053225219743df8789118216a458e84ff204e0e44172838d03d22e4434681170f462e6c2318065180e0fc414884490bdd021603f8b9d2146014c894865d0f7e1e245188f871b4a079c31a823917123ca458e407fa02a015e7fb8b7e80a7015c0298b9d065635ec5aa84bb16fd015e4b984c316a9014e2608b54808f0f1c0928053173a16a486689d516aa44a426080470d4a219c5c887c5172e1a5c2e68fe103d22b9c18d82231736025400085d70432184c03286fb08d213c2029c3c708ea350c18f867916fe2e6c5aa8469097628fa024c8f5172101068518a3080770d140ab803b02de05c477e8332806325c40af8971092a261c4a98031155e25c2018c031126613bc6ae897a806325c44c98049130601044c790a312c61934018898d07da243c0fb82b71a42) (ReplayFast.packedGroup 6 0x3cb40f6838b163234141c78429048e18e201cc0050046191401f8027003200843df875b0f121f0400b804100722e0c45984ff0016079c5c58223162e2d3c038833706960d3418083d30bae178428183cf00020e341c8869505660aec3078085010e1aa43a38e2d082610d201cc03f0032001401087c10046191402087bd1a8e1efc3cc801721161d6415d8337008a149c1988039170101160138005002e008c845864500421ef46a387590f8a1a5c83787b9031610f412f87bf0f3213fc0f48c6b0ede21dc02d4041951200dc54540278032009c0228047008201340114041800a00fc1928a8900822e0a023c04700460064013800500ea005c030908a80eb001401f80210f921cd43df870b151601744e74061800a191401f801900421efc38d8045004e1ef46a38799009a0adc54582e10eb218d419b8c55065d0136002864500421ef46a387bf0f32273c3ac83370a4e0184198404796fa0012022c027000a00fc00c90a313e60b044cc8041856e2bcc0114027804e428c5164027800a00645c980210f7a351c3df8799004e2e342938022804f001400b82dd004e011a00cc0052146006402082cb002e011a020c0050082011403a90cd00460b2c00589cd009a23a203ac0450082008c165803f214627cc0028dfb0f8a1a5c322899915ba40145148073866e01c611186550c4d01060118019008a0b2c0028dfb0f8a1a5c01f8a891396010456e85d718862e0202ecd3b11da34ca00cd0a3007e0014130805d151a27cc4cf801900e101760028239000a017401087bf0e3609848518a2d012a079c031c2e701f2017e0fc8f7711ba2d74201405d80e2079c002805d00461914031804500bd018e002809504c200843df871b05c218d401389c3139a018c2ac833700022c541cd8d1480e308e4002405d84c2428c4cc8021002e1efc3e2870b0d2e2df402e406f8f66272201fc03f009e019e164834111a204ea027c035189d011600b8004807f001401f85cb012a168a01fc00504c2313a002c005004500ce34181c7007614ec70b8066803f0e2c1c883590001001600f80312002001401981c71aba00d413985d51d7a01ca019c04500662e64027803f05962e52027c04500662e6454789d300e201bc2ed8b94806740040db81c52146007c0188a2f000a2e1c30090df13a62e540f580731f2e0d641c5839907423b8c03a87870066351c3bf8da9009e149c7f281c880e740040028073170d011600f8031200200145c380451d7a01ce3fb800109862d4a022c045172a0b2c038cb99151e274c03785d70bba310c0e4406f800a2e1c8518a2f056e007c20281c90caa088c5a98b1f0c9a410a022cb99151e428c00f9001145e00145c385ad0bb600fc4e984050392195411189790b1e01c458f403f800a2e1c2a28b1b0bb632040008b530c9a030c3c280590d32094410e808103ea03040e4803f15c9007e8008005170e053c1938b6f03823634807810d17322a3c03d80cd07160d1c5a9801f179e2e5432682510bb60cbc06183370f0a3d7c77182ad0125001600289b306a22e645ca80052216072458d853700462d4c000801b20fa15ba002c06f1732274c0118005172a176c0228c4f151e0adc7af864d16a5011619b8005065e0914198806f17322e545a98039039241743cd878b0a6e006c000400580de2e6401189d3163622ec2e581270002118c03981c9008a1774325856f0bfa12043d587ad0316400419b870b0f1635745478339065e2d4c12285010b1234ec74d87e1011e0012039c5cb1f2207e41d18d1480df04648004065950e0002031c59f0c45015e2a785770aa2154c1d28074808b16842d581c8807f166405840018cce0002002cdb300fd000602280012146019400b806f0bd600843df878900c602bc50382c11e5a010c01087bf0f121ef46a387c50d2e1e6401f80a300ae0012031c045000201bc2f580210f921cd43de8d470f8a1a5c3df87990f12019400b84ff03da022c01f805700c6001400580a315da11f4039849502ba044c2ab40a39e5a176c83783c50ead027e00381dc811717ac01087bf0f12005c57c8f2d07161e6455c84ed0852008c75584951d9a057402b81130aae2882039ca5f044211f2037c0450002019404f90a305820464002801700de1a0c0e388c880df428c13089950582046400289ef056e2bcc503406580de17ac0328001056901be022800100421ef46a387bf0f32005c61d806f000a045c25a8527155a3fd2037c04500421efc3c48f2d07161f0401f84a10c9212547fa80378bb6030a000c045006e17ac0378001016a00d434280b3134d000601a80370bd601bc002804521460b2c04580730382403c0868d8d16de0c6c56c863f146a000456f853880e701142f5800521460b2c04580b700e5022e55780ce80e719b402282cb002e00fc039808b014602a405580ad163e39ac72282f3017102b610e80ad05e20bdc198829902b6044c25f40ad86120bf409640ab8c762b34055830305f204b2055c63d2146391411e82f5159e0d72054cf4b215e05d2051c5eb000a005c01f90a3015602a405680a3078602f431e863b14fa096c1ae80c911ca0bd469080cf8f260c9417740c985fe0c0c17c8d2118d233dc30b84b11a1902f600b80ad014601cc05e8331065e0c2467d815b1c3a096c11784bf02260a6205ec0ad0042))) (q (q (ReplayFast.packedGroup 6 0x2c24a800d20ca1804742400d80160034742401180421f1434b8017000200cc0048bbb1666277c3e68a9c801b00340058495000e195c8328d211e0e3b2c01a896b05ea3e547ef865500ed0036005815d2146098411c81f910c220ba005c007001632b4002800909da18b400380010012002c0a7894d099a2cb400280210f7a361c6a387c50f1a005c5828b3314b640dc4948b2b0bae0ea4767400b800a002c11c820b03ce098401087bf0e36005c27680630066428c00989f1132e028450b400b800a002400584ed165a2ccc01087bd1a8e191481f88ed0eb1001e01f8011001a001c2d88009003a01f400b865f0f7a351c00284ed00162cb40288b04807f2ab4006c01d002201642e680cd0942128c1cc81070d322294006401d802216c401f40118a6e002400890970c5900460208033001214dc03782070a6e0104037800509da14dc02090df001226dc59782b70012220400b801d0c8a004434a80731655010601980090a6e00843e48735056a3a1400284ed14da26dc4408b2d0082002c15b8af30039010675e847b1f2e06840db81c503720d6c19b82ad065e209c7e2403380660984027403388fe019c01f8d5d0baa01bc019403fa12e009e004862c80470a0c165401d802e00843e287c90d2e1cd483f8d3d0fa634cc14e80888037096c823401580122cac7618b2e8017454c004c00900161254023400d818e094c4ab815905860a02005c0210f8a1a5c3df8789002e428c004800d0abe195c00585cd002a006c0008f290a82008c00e8f1509da175c0028fdd0b7d008e006860100a9006e006800b05be2a1a00ac00d00160b7c03280210f7e1e240048f290c6a18c400b84ed002a368a005c4a1002e00843df87890716158c31a90a31e5a002c160401581f201d2004c00d0abe019c004400b8e3637da004c0230b4a00843df878900163cb41c5882f001a008c01087c10016009c2d287bf0f123c2c0f38f2d071600fc74e87c50f1a1ef400280430a8a008c2d28b0f1126285c7ec8b3b092207a431c801b0bb20b6c0048014807f1954020803f14ed01062528640807f079401087c90e6a08043fc809b02ea06840398354806b25fc190400b807e2d0401f8023000e008458480410f7a002c01a8b3513ee0012020c03f00822c8a01fc0230c120b2c0064023807e00340228a7304e643640118b24808b003401f85d11d8e230c84b8ff2807f00fc0068b450ba23b1c594804189d6425c002403f869e005c6fd87bd1a8e1efc3cc800d0082001c01f860116162cf42938b370caa00d4024403f8082005c0258b25007e13ac022404b9bf61ef46a387bf0f3201a403683d3009613cc2938ea9022e0d22036c0691bf61ef46a387bf0f320cdc198806d0a4e045c0af858c80db2c8c2758f07000901a60348337066214547f5406987a613cc7f5404b961234745914041802e00342e682551d263b1419b8d4d0bae435474a85c30c7e03c201fcb0b1a3a2c9201ac00d00421f2439a87bf0f32057c6908335066e0d2c122825107a6139c279840700d23a0c8898ef714e1009e3228036801b009c23f800c804f00341c18027001a00843df803500da27b43cc86910096426201ac06d001a009c01a89e8804f01b4006855f00fe009c1c1803e804f0034036801700421f1434b807f0082009c30983830de90106006806d00421efc3c48017069e157c2bc8817008200fa040c4e30009009e0068315004e0d040d9809c804f01b400680270706275a013d0a3001a005c2328383004d01fe01a800c80db003401087bf002e437403f806d214600d416085db0bb20e0c523406d802e00843df90dd00d901fe00b80210f7e437432b801d001a428c01087c50d2e3ad404b80d1002e1efc86e87990f120d3c01a82c11e6202ba03dc7dd0009013607c804c80eb3b2c002400d801a02d484b8318801b005c2af809f001a01be0af908f03e62bac065400d813e437c0378075001a243203ac00500421efc3de84ed0f12361c08a8075138226f44d886450016124427e84c5004e12cc2aa83a91f4501d686680210f921cd400284ed002611e44f8800b1a6601cc507406f80c204347658005016a13ac814406183823e9c807807b16dd017e0148bde80a72cc42768005092a20bc88c815f1e0e211c1bc8a2512b50136765804680931edc002404789da0012022c3371a420012020c0210f8a1a5c770848d014e074406882bc807f27844f489dd001627aa01cc3a510c2041c02f402793724334507402389d6001200cc5dd080900163338023000a006401080170f7e1ef43c487991a8e009c01c825f007e3c2c8518527022e012201fc005004e00e412f85ad00421f2439a87bd1a8e1efc3cc8019007e0ad408c8a890a4e2e04038833706960d341e9835510960db201cc039000a00843de8d470f7e1e64013852700321744763858d022e006201cc027000a00843de8d470f7e1e6400c8527022e2732013c02700720104002801921be02d40374041800a00640038052807300642d38b830032169c86f862c804f00642e88ec7004e29fc58b402785060066002802704c200e400c90a3144d006600280230c8a00e401087c50d2e1efc3cc80170032428c5168c6b1415006601c801906d100e6013825f000a006401087bf0f321c6c3c487bd002e008c3228039116e2e4c5c284ff0a8a) (ReplayFast.packedGroup 6 0x5c12281e7046e011a004c5db00020042001cb270025000600385cb001e002c00385a70012079c01e80570aea0e94000815b005a00bc0018245208d000e27680150066100427e80468003001c007800903ce015c2ba866d0b4e013c3428a83007a0e941cf800b1b5e0cc46c78107004a1e9c0188083005a2fcc32a82ff05ea01242ff8045000204c40014009801235740094009800e169c005800909da009c00a8021001a005c0a887770fb600cc61084fd0c9a0f1420386711642004200bc2b70e6a1c4401b4007800e004e00782b5007e0072003d0a30026006c01190df000e00245938019066e01c40248017006900662768029004e3a64019401789da008400c80268027428c0098007001207ac00a802b002e437c008801f009a3c32015c02b002a003c30485d509da008a015d0a31aba3b1c00580070012003c015871f0e361c3c39784ed0042009c029805c806f14a469d402b801e002c003802b001600d46ae8ec700123ebc17080f90c6a00dc0108027056e129c1c5856904de1e3c0468735130205d201bc4ed001500b6017825b14f6171422b806a805713b40294023801e007200dc00509da018c003801b09da009c01984fd0c9a00240f5800f03ba00440308031010a008c1c584a706b203e40108faf0e3a00da011cf0d1dc604d43c3878f1a8e1dfc39a867100de0d6c2eb82ad1f89006e34181c71ba600ec29f807c8013003c01c84ed001e007400d800580da002403d8005094201cc436401d80da00245b9806d003a28946438dae8037003c00d400d856e0cd41988245066e4092005c06d0cda002c011802b144a0074006806706620cd401782a713690036016801d144a003c006853302e205bc8898e2510b200bc077810121362f94018402d8c7e1c54002402b80560024002402b801619b4007802b001a14cc0b8882b066900ae005802300d21072011c0730095002e336800f056a008c00580770102001422e8976804722f419a400b801e0ad400e8a25004605c40b7911310b200bc19a800b00ce03bc08081e3000a00c406985bd01e60bd45f2402380461a140158ad1010100ae01580e101c6003c15a83350b7618aa015c0bb03220cc2011c1b50385007603480750009003e00780230021003e007806d0086180400e802989da008200ec00f00da010c139801d09da009a00ec00f00da00b4014802b00860cdc30084ed0922001c2a2825f002a007404483c509fa193403287db1ebe1b6479281db0e6a0aec206835500b6068c01887d112d500b6007808f00d900a61978043001e01b4300802b000e091412a80110a8a01e43c887d909da00cc00a83c50041003e198833700861804015800700a22dcc01480c5005a2a1c7628011001e015400a802100b2155c024400f808618040288b73005600a4062802d150e16b40038335048a155c020800f1e4d00a60148107150e017a03cc5b31e120222028c33504a2014404d87f880a308040b9404380f2014401f806d1f5600fc03686850cda0cc403c803f00da010c19b807f04a209dc0b881730322024c04080050a2e01a40338090812700442038fcd009219547a09079083a002c048cb11021235c203fc06d066901e601f806d1d8901be01080890ede23b433b402b80de00fc885802b00de0d444d98011009201042ff854909da008400a807900ca09145a685b1023e3cdc76e4079802a16c4019807f09fa34aa032c5b30f221f641e28032805701bc4d98079005611640488b4d023e01946a48ca11ae10246279806f06a226cc122910b008f004402480410a9213b42d98db1008d00ae76a85330122024c014802b02b62d3442c81710132078a049c06f012a024c19a409581223b5429985d304a200bc04a817104ea00f204ac06f0127055c03e40919daa14cc2e9820d0136444c073828680df0d44049806d01223b54342806f00e614cc0b880990176093419a4093812601b40488ed5012a1154002806900ce0cc434080c506c20d7c04d80a4812b01b455980be812709cc01f409180da0204005800d0c7e0e142e980c50d02286c2ba408f89da00ca000cbd918ca0004630407988aa01e2045c4ed0029022601085db0029021e2768038801f0124007800681030024040400187b20002042c4c3000101fe1d6800080fb135428c407989aa107a002c4e9000901de20b800480eb106400240738a160012037c50d000901b60af800480d3126c0024067893a001201dc1b5007501961ce8090806b13b401a4063a14600d202ccde116ad01561c880008037006c277803880a700d40f58038807f135401f40518c022ab401f404b8fbe0012003c00700a500c600380308093001c0e44047800e01e2022c0071281010e003814c8083001c5e4403f800e400201cc007137d00d60038a148067001c5864027800e29d2010c00716850076003888c8037001c4ec4017800e2f2a00ac007168d004e0038a528023001c59f8aad008d003e2ce8000801b1394002400b82c60012004c4950009001e005800d0012126424b8007001e009a004c00b001a002400384a10c5a002c01190a30472006c01c40078016003400380232146437c0088239003600e468a4011800a00843de8d47001200442768b131b4e01cc00a400d800e125484b8d211e0e057c0ac8ecb12ae0d2c05d8d6d144a041c79f83888017)) (q (ReplayFast.packedGroup 1 0x1401384ed000100160038001800200140094007800e002408c803e8013022c0438029056e001c00484ed000200cc27e864d0f3e3d7c3ed8337065e) (ReplayFast.packedGroup 0 0x333800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25618 : (runProg 6 (evenMask 217) (s25618,get4 s25618 0) p25618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h69 h78 h84 h91 h93 h102 h106 h107 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4046 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z901 84),Z5359,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6846 u28 28) u116 116),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u84 Z187 84),(R Z4529 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1124 u94 94),(R Z5621 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2076,(R Z7392 u108 108),Z2076,Z2076⟩,(R u126 Z3305 126)⟩,⟨⟨(R u78 Z467 78),(R Z4730 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u91 Z1386 91),(R (R Z5717 u102 102) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2418,(R Z7760 u28 28),Z2418,Z2418⟩,Z3519⟩,⟨⟨(R u7 Z716 7),Z4891,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),Z5823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2632,Z3757⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4267,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5387 u107 107),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z6881 u116 116),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,Z2914⟩,⟨⟨(R u7 Z306 7),(R Z4603 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z5645,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z7527 u28 28) u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3353⟩,⟨⟨(R u91 Z525 91),Z4796,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u84 Z1431 84),(R Z5733 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2459,(R Z7825 u116 116),Z2459,Z2459⟩,Z3570⟩,⟨⟨Z758,(R Z5247 u102 102),Z758,Z758⟩,⟨(R u106 Z1753 106),Z5840,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2672,Z3809⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4435 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5408,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1990 7),(R Z7049 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z336 7),(R Z4645 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),(R Z5675 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2250,(R Z7592 u28 28),Z2250,Z2250⟩,Z3412⟩,⟨⟨Z577,Z4846,Z577,Z577⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5749 u102 102) u127 127),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,Z2507,Z3641⟩,⟨⟨(R u78 Z797 78),(R (R Z5267 u102 102) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1815 u107 107),Z5866,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2767 u125 125),Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4470 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5595,Z1077,Z1077⟩,⟨Z2041,(R Z7250 u28 28),Z2041,Z2041⟩,(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,⟨⟨(R u71 Z368 71),Z4686,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5691,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,Z7717,Z2336,Z2336⟩,Z3446⟩,⟨⟨(R u93 Z641 93),(R Z4873 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1642,(R (R Z5801 u107 107) u127 127),Z1642,Z1642⟩,Z2576,Z3690⟩,⟨⟨(R u65 Z847 65),Z5303,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R Z6762 u116 116),Z1831,Z1831⟩,Z2833,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4206,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R (R Z5364 u102 102) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1873,(R Z6859 u108 108),Z1873,Z1873⟩,Z2878⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4539 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5626,Z1129,Z1129⟩,⟨(R Z2080 u102 102),(R Z7448 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3318⟩,⟨⟨(R u78 Z477 78),(R Z4773 u102 102),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5721 u102 102) u107 107),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2426,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2426,Z2426⟩,Z3527⟩,⟨⟨(R u7 Z723 7),Z4896,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5827 u127 127),Z1706,Z1706⟩,Z2638,Z3776⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z997 84),Z5392,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u46 Z1929 46),(R Z6930 u116 116),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z320 71),(R (R Z4619 u107 107) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5654 u102 102) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,(R Z7550 u116 116),Z2194,Z2194⟩,Z3372⟩,⟨⟨Z548,(R Z4829 u107 107),Z548,Z548⟩,⟨(R u84 Z1438 84),(R (R Z5737 u102 102) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2469 46),(R Z7830 u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3611⟩,⟨⟨Z778,Z5253,Z778,Z778⟩,⟨Z1765,(R Z5846 u127 127),Z1765,Z1765⟩,Z2680,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,Z5412,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z7080 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z340 7),Z4654,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1219 84),(R (R Z5679 u107 107) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2260,(R Z7596 u28 28),Z2260,Z2260⟩,Z3420⟩,⟨⟨(R Z595 u108 108),(R Z4851 u102 102),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 Z1585 91),(R Z5789 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2518 57),Z3647⟩,⟨⟨Z803,Z5285,Z803,Z803⟩,⟨Z1819,(R Z5871 u127 127),Z1819,Z1819⟩,(R u126 Z2800 126),Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4490,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5600 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2047,(R (R Z7255 u28 28) u116 116),Z2047,Z2047⟩,(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,⟨⟨(R u1 Z389 1),Z4695,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),Z5696,(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7739 u28 28) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u78 Z683 78),Z4877,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1655 u94 94),(R Z5808 u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R Z2585 u54 54) u58 58),Z3696⟩,⟨⟨Z873,Z5307,Z873,Z873⟩,⟨Z1835,(R Z6789 u108 108),Z1835,Z1835⟩,Z2839,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4226,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R Z5369 u102 102),Z915,Z915⟩,⟨Z1894,(R Z6865 u108 108),Z1894,Z1894⟩,Z2897⟩,⟨⟨(R Z268 u14 14),(R Z4547 u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1139 7),(R Z5631 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z7470 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326⟩,⟨⟨(R u106 Z481 106),Z4786,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5725 u102 102),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2449 u107 107),(R (R Z7768 u28 28) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3534⟩,⟨⟨(R u71 Z739 71),(R Z4902 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z5831 u127 127),Z1724,Z1724⟩,(R Z2662 u116 116),Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4299,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),(R Z5396 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u46 Z1939 46),(R Z6961 u28 28),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z328 71),Z4631,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1186,(R Z5658 u102 102),Z1186,Z1186⟩,⟨Z2207,(R Z7568 u28 28),Z2207,Z2207⟩,Z3378⟩,⟨⟨Z555,Z4835,Z555,Z555⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5741 u102 102),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2489,(R (R Z7849 u108 108) u116 116),Z2489,Z2489⟩,Z3616⟩,⟨⟨(R Z782 u14 14),(R (R Z5259 u102 102) u107 107),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1787,(R Z5852 u127 127),Z1787,Z1787⟩,(R (R Z2740 u54 54) u61 61),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1054 93),(R Z5416 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2013 71),(R Z7167 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z344 7),Z4666,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z5683,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2267,(R (R Z7628 u108 108) u116 116),Z2267,Z2267⟩,Z3427⟩,⟨⟨Z599,(R Z4855 u102 102),Z599,Z599⟩,⟨Z1614,(R Z5793 u107 107),Z1614,Z1614⟩,(R u121 Z2541 121),Z3658⟩,⟨⟨(R u1 Z817 1),Z5289,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,Z6743,Z1823,Z1823⟩,(R u126 Z2813 126),Z3880⟩⟩,⟨⟨⟨Z163,Z4502,Z163,Z163⟩,⟨Z1105,(R Z5604 u102 102),Z1105,Z1105⟩,⟨Z2055,(R Z7287 u108 108),Z2055,Z2055⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4703,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),Z5700,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u46 (R (R Z2370 u14 14) u42 42) 46),(R Z7749 u28 28),(R u46 (R (R Z2370 u14 14) u42 42) 46),(R u46 (R (R Z2370 u14 14) u42 42) 46)⟩,Z3489⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4881,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R (R Z5815 u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2608 u116 116) u122 122),Z3727⟩,⟨⟨(R Z887 u20 20),(R Z5341 u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1839,(R Z6814 u108 108),Z1839,Z1839⟩,Z2852,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4239,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5382 u107 107),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1914,(R Z6876 u116 116),Z1914,Z1914⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u78 Z287 78),(R Z4590 u107 107),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1146 7),Z5638,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7484 u108 108) u116 116),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3337⟩,⟨⟨(R Z514 u27 27),Z4791,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1427 91),(R Z5729 u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7817 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3563⟩,⟨⟨(R u71 Z746 71),Z5200,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1740 106),Z5835,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2667,Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4311 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R Z5402 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1981 7),(R Z6998 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z332 71),Z4639,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1198,(R (R Z5662 u102 102) u127 127),Z1198,Z1198⟩,⟨Z2214,(R Z7588 u28 28),Z2214,Z2214⟩,Z3385⟩,⟨⟨Z564,Z4842,Z564,Z564⟩,⟨Z1562,(R Z5745 u102 102),Z1562,Z1562⟩,(R (R Z2502 u108 108) u110 110),Z3632⟩,⟨⟨Z790,(R Z5263 u102 102),Z790,Z790⟩,⟨Z1794,Z5860,Z1794,Z1794⟩,Z2755,Z3837⟩⟩,⟨⟨⟨Z87,Z4462,Z87,Z87⟩,⟨(R u93 Z1064 93),Z5590,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2021 71),(R Z7211 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),Z4675,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),Z5687,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2304 46),(R Z7676 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3437⟩,⟨⟨(R u78 Z629 78),(R Z4869 u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5797 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2548 121),Z3671⟩,⟨⟨(R u1 Z827 1),Z5296,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1827,(R Z6754 u28 28),Z1827,Z1827⟩,Z2826,Z3884⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4522 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1114,(R Z5617 u107 107),Z1114,Z1114⟩,⟨Z2064,Z7337,Z2064,Z2064⟩,(R u126 Z3301 126)⟩,⟨⟨Z440,Z4715,Z440,Z440⟩,⟨(R u91 Z1376 91),(R Z5704 u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2407,(R Z7753 u28 28),Z2407,Z2407⟩,Z3501⟩,⟨⟨(R u7 Z707 7),Z4886,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),Z5819,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2613,Z3746⟩,⟨⟨(R u84 Z894 84),(R Z5354 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1851,(R Z6841 u28 28),Z1851,Z1851⟩,Z2858,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4191,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),Z5360,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6847 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R Z2875 u127 127)⟩,⟨⟨Z189,(R Z4531 u102 102),Z189,Z189⟩,⟨(R Z1126 u94 94),(R Z5622 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2077 u102 102),(R Z7413 u28 28),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u106 Z470 106),(R Z4731 u127 127),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1387 91),(R (R Z5718 u102 102) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2420,(R (R Z7761 u28 28) u116 116),Z2420,Z2420⟩,Z3521⟩,⟨⟨(R u7 Z719 7),Z4892,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z5824,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2634,Z3762⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4271 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5389 u107 107) u127 127),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1925,(R Z6883 u116 116),Z1925,Z1925⟩,Z2920⟩,⟨⟨(R u7 Z315 7),(R Z4610 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5646 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z7528 u28 28),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3355⟩,⟨⟨(R Z541 u107 107),Z4797,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1435 84),(R Z5734 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2461,(R Z7827 u108 108),Z2461,Z2461⟩,Z3606⟩,⟨⟨Z764,(R Z5249 u107 107),Z764,Z764⟩,⟨Z1754,(R Z5842 u127 127),Z1754,Z1754⟩,Z2674,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4438,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5409,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1992 7),Z7050,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨(R u7 Z337 7),(R Z4646 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1209 84),(R Z5676 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2251,(R (R Z7593 u28 28) u108 108),Z2251,Z2251⟩,Z3413⟩,⟨⟨Z583,Z4847,Z583,Z583⟩,⟨(R u93 Z1581 93),(R Z5750 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z2509 57),Z3642⟩,⟨⟨(R u78 Z798 78),(R Z5277 u107 107),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1816 u107 107),(R Z5867 u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2769 u125 125),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5596,Z1079,Z1079⟩,⟨Z2042,(R Z7252 u28 28),Z2042,Z2042⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u71 Z369 71),Z4687,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5692 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7728 u108 108) u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3447⟩,⟨⟨(R u93 Z644 93),(R Z4874 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1652,(R Z5802 u107 107),Z1652,Z1652⟩,(R (R Z2581 u54 54) u58 58),Z3691⟩,⟨⟨(R u65 Z849 65),Z5304,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z6772,Z1832,Z1832⟩,Z2834,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4207,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z906 84),(R Z5365 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1879,(R Z6861 u116 116),Z1879,Z1879⟩,Z2884⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4543 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5628,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2081,(R (R Z7449 u28 28) u108 108),Z2081,Z2081⟩,Z3319⟩,⟨⟨(R u78 Z478 78),(R Z4775 u107 107),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5722 u102 102) u107 107),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2429,(R (R Z7765 u28 28) u108 108),Z2429,Z2429⟩,Z3528⟩,⟨⟨(R u7 Z725 7),(R Z4897 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,Z5828,Z1712,Z1712⟩,Z2658,Z3778⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4287,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z998 84),Z5393,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,Z6931,Z1931,Z1931⟩,(R Z2927 u116 116)⟩,⟨⟨(R u71 Z321 71),Z4622,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5655 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z7553 u108 108),Z2196,Z2196⟩,Z3373⟩,⟨⟨Z550,Z4831,Z550,Z550⟩,⟨(R u84 Z1440 84),(R Z5738 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2472,Z7831,Z2472,Z2472⟩,Z3613⟩,⟨⟨(R Z779 u14 14),Z5254,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1770,(R Z5849 u127 127),Z1770,Z1770⟩,Z2683,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4446,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1049 u29 29),Z5413,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2007 71),(R Z7097 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z341 7),Z4655,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z5680,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2261,(R Z7614 u108 108),Z2261,Z2261⟩,Z3422⟩,⟨⟨(R Z596 u108 108),(R Z4852 u102 102),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5790 u107 107),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u57 Z2521 57),Z3649⟩,⟨⟨Z809,Z5286,Z809,Z809⟩,⟨Z1820,(R Z5872 u127 127),Z1820,Z1820⟩,(R u126 Z2803 126),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4494,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5601 u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2052,(R Z7274 u108 108),Z2052,Z2052⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z392 1),Z4698,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R Z5697 u127 127),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7742 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3471⟩,⟨⟨(R u78 Z689 78),Z4878,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1656 u94 94),(R Z5809 u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R Z2586 u54 54) u58 58),Z3716⟩,⟨⟨Z882,(R Z5309 u127 127),Z882,Z882⟩,⟨Z1836,(R Z6791 u116 116),Z1836,Z1836⟩,Z2842,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4227,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5370 u102 102),Z917,Z917⟩,⟨Z1897,Z6866,Z1897,Z1897⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R Z269 u14 14),(R (R Z4549 u102 102) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2099 57),(R Z7472 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3327⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z4787,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R u91 Z1423 91),(R Z5726 u102 102),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7799 u108 108),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3545⟩,⟨⟨(R u71 Z740 71),(R Z4903 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1734 u42 42),Z5832,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2663 u116 116),Z3787⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4303,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5397,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u46 Z1942 46),(R Z6993 u28 28),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z329 71),Z4633,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1191,(R Z5659 u102 102),Z1191,Z1191⟩,⟨Z2210,(R Z7576 u116 116),Z2210,Z2210⟩,Z3380⟩,⟨⟨Z557,Z4836,Z557,Z557⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5742 u102 102) u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2490,(R Z7850 u108 108),Z2490,Z2490⟩,Z3617⟩,⟨⟨(R Z784 u14 14),(R Z5260 u102 102),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,(R (R Z2741 u54 54) u61 61),Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4455,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,(R Z5417 u127 127),Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R Z7192 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u71 Z361 71),Z4667,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1226 84),Z5684,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2268 u42 42),(R Z7629 u108 108),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3428⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4857 u102 102),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5794 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2542 121),Z3661⟩,⟨⟨(R u1 Z819 1),Z5290,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1824,(R Z6744 u108 108),Z1824,Z1824⟩,(R u126 Z2816 126),Z3881⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4506,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1106,(R Z5605 u102 102),Z1106,Z1106⟩,⟨Z2056,(R (R Z7288 u108 108) u116 116),Z2056,Z2056⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4706 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1373 91),(R Z5701 u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2401,(R (R Z7750 u28 28) u108 108),Z2401,Z2401⟩,Z3491⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R Z4882 u127 127),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R (R Z5816 u107 107) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2610 u116 116) u122 122),Z3729⟩,⟨⟨(R Z890 u20 20),Z5344,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1842,Z6822,Z1842,Z1842⟩,Z2854,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4246,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5383 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z6878 u108 108),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,Z2908⟩,⟨⟨(R u78 Z290 78),(R Z4594 u107 107),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1148 7),Z5639,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z7491 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3341⟩,⟨⟨Z515,Z4792,Z515,Z515⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5730 u102 102),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2454,(R Z7819 u108 108),Z2454,Z2454⟩,Z3564⟩,⟨⟨(R u71 Z748 71),Z5204,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R Z5836 u127 127),Z1741,Z1741⟩,Z2668,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5404,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1984 7),(R Z7020 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4641,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1202,(R Z5672 u107 107),Z1202,Z1202⟩,⟨Z2247,(R Z7589 u28 28),Z2247,Z2247⟩,Z3386⟩,⟨⟨(R Z571 u28 28),Z4843,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1563,(R (R Z5746 u102 102) u127 127),Z1563,Z1563⟩,(R (R Z2503 u108 108) u110 110),Z3633⟩,⟨⟨Z794,(R Z5264 u102 102),Z794,Z794⟩,⟨Z1797,(R Z5861 u127 127),Z1797,Z1797⟩,Z2761,Z3854⟩⟩,⟨⟨⟨Z88,Z4463,Z88,Z88⟩,⟨(R u93 Z1067 93),Z5592,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2022 71),(R Z7217 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4679,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),Z5688,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R Z7696 u28 28),Z2310,Z2310⟩,Z3441⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4870 u107 107),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5798 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2550 121),Z3672⟩,⟨⟨(R u1 Z828 1),(R Z5297 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1828,Z6757,Z1828,Z1828⟩,Z2827,Z3886⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4523 u102 102),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1118,(R Z5618 u107 107),Z1118,Z1118⟩,⟨Z2073,(R Z7356 u28 28),Z2073,Z2073⟩,(R u126 Z3302 126)⟩,⟨⟨Z443,(R Z4719 u127 127),Z443,Z443⟩,⟨(R u91 Z1377 91),Z5705,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2412,(R Z7754 u28 28),Z2412,Z2412⟩,Z3503⟩,⟨⟨(R u7 Z710 7),Z4887,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),Z5820,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2619,Z3752⟩,⟨⟨Z895,Z5355,Z895,Z895⟩,⟨Z1857,(R Z6843 u28 28),Z1857,Z1857⟩,Z2863,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4203,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),Z5361,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6849,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4534 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5624 u107 107) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2078 u102 102),(R Z7419 u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u78 Z472 78),Z4768,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5719 u102 102) u107 107),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2423,(R Z7762 u28 28),Z2423,Z2423⟩,Z3522⟩,⟨⟨(R u7 Z720 7),(R Z4893 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5825,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2635,Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4279 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z958 91),Z5390,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u46 Z1926 46),Z6920,(R u46 Z1926 46),(R u46 Z1926 46)⟩,Z2924⟩,⟨⟨(R u7 Z317 7),(R Z4614 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5647,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z7529 u28 28) u116 116),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3357⟩,⟨⟨Z546,(R Z4798 u127 127),Z546,Z546⟩,⟨Z1436,(R Z5735 u102 102),Z1436,Z1436⟩,⟨Z2463,(R (R Z7828 u108 108) u116 116),Z2463,Z2463⟩,Z3609⟩,⟨⟨Z775,Z5250,Z775,Z775⟩,⟨(R u106 Z1758 106),Z5844,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2677,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4439,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z5410,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z7051 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z338 7),Z4650,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),(R Z5677 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2252,(R Z7594 u28 28),Z2252,Z2252⟩,Z3415⟩,⟨⟨Z593,(R Z4848 u127 127),Z593,Z593⟩,⟨(R u93 Z1582 93),(R (R Z5751 u102 102) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z2512 57),Z3644⟩,⟨⟨(R u78 Z799 78),(R Z5278 u107 107),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1817 u107 107),(R Z5868 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z2770 u125 125),Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4482,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5597 u127 127),Z1082,Z1082⟩,⟨Z2044,(R (R Z7253 u28 28) u108 108),Z2044,Z2044⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u71 Z370 71),(R Z4690 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5693,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7732 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R u78 Z679 78),(R (R Z4875 u107 107) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1653 u94 94),(R Z5804 u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2582 u54 54) u58 58),Z3692⟩,⟨⟨(R Z859 u89 89),Z5305,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1833,(R Z6783 u28 28),Z1833,Z1833⟩,Z2836,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4211 u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z909,(R Z5366 u102 102),Z909,Z909⟩,⟨Z1885,Z6863,Z1885,Z1885⟩,Z2885⟩,⟨⟨Z247,(R Z4545 u102 102),Z247,Z247⟩,⟨(R u7 Z1135 7),Z5629,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u102 102),(R Z7450 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3321⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4776,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5723 u102 102) u107 107),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2431,(R (R Z7766 u28 28) u116 116),Z2431,Z2431⟩,Z3530⟩,⟨⟨(R u71 Z733 71),Z4899,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1715,Z5829,Z1715,Z1715⟩,(R Z2660 u116 116),Z3780⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4291,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),Z5394,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z1935 46),Z6953,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R Z2929 u116 116)⟩,⟨⟨(R u71 Z322 71),Z4623,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5656 u102 102),Z1182,Z1182⟩,⟨Z2198,(R Z7557 u108 108),Z2198,Z2198⟩,Z3375⟩,⟨⟨Z551,Z4832,Z551,Z551⟩,⟨(R u93 Z1487 93),(R Z5739 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2479 u64 64),(R Z7843 u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3614⟩,⟨⟨(R Z780 u14 14),Z5256,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1773,Z5850,Z1773,Z1773⟩,Z2719,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4447,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1051 93),(R Z5414 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),(R (R Z7133 u28 28) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z342 7),Z4659,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),Z5681,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2262,(R Z7616 u116 116),Z2262,Z2262⟩,Z3424⟩,⟨⟨(R Z597 u108 108),(R Z4853 u102 102),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5791 u107 107),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u121 Z2535 121),Z3651⟩,⟨⟨Z811,Z5287,Z811,Z811⟩,⟨Z1821,Z6724,Z1821,Z1821⟩,(R u126 Z2807 126),Z3868⟩⟩,⟨⟨⟨Z141,Z4495,Z141,Z141⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5602 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2053,Z7275,Z2053,Z2053⟩,(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z398 1),Z4699,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1338 u89 89) u122 122),Z5698,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7743 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3472⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4879,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1658 u94 94),(R (R Z5810 u107 107) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2596,Z3719⟩,⟨⟨Z884,(R Z5311 u127 127),Z884,Z884⟩,⟨Z1837,Z6799,Z1837,Z1837⟩,Z2848,(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4231,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5371 u102 102),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1909,(R Z6867 u116 116),Z1909,Z1909⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z270,(R (R Z4550 u102 102) u127 127),Z270,Z270⟩,⟨(R u7 Z1143 7),Z5634,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7475 u108 108),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3333⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4788 u102 102),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z5727 u102 102),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R Z2451 u127 127),(R Z7801 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3546⟩,⟨⟨(R u71 Z742 71),Z5196,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1736 u42 42),Z5833,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R Z2664 u116 116),Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1010 84),Z5399,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1947 u54 54),(R Z6995 u28 28),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z330 71),Z4635,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1196,(R Z5660 u102 102),Z1196,Z1196⟩,⟨Z2212,(R Z7578 u28 28),Z2212,Z2212⟩,Z3382⟩,⟨⟨Z559,(R Z4838 u102 102),Z559,Z559⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5743 u102 102),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2500,(R (R Z7851 u108 108) u116 116),Z2500,Z2500⟩,Z3619⟩,⟨⟨(R u78 Z787 78),(R Z5261 u102 102),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1789,Z5855,Z1789,Z1789⟩,(R (R Z2743 u54 54) u61 61),Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4458,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1058 93),(R Z5587 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2018 71),(R Z7198 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u71 Z362 71),(R Z4670 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1227 84),Z5685,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2295,(R Z7632 u116 116),Z2295,Z2295⟩,Z3430⟩,⟨⟨(R Z625 u29 29),(R (R Z4858 u102 102) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5795 u107 107) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2544 121),Z3663⟩,⟨⟨(R u1 Z823 1),(R Z5291 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z6746 u116 116),Z1825,Z1825⟩,(R Z2821 u102 102),Z3882⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4510 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1108,(R Z5606 u102 102),Z1108,Z1108⟩,⟨Z2061,(R Z7316 u108 108),Z2061,Z2061⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4707 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1374 91),Z5702,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2402,(R Z7751 u28 28),Z2402,Z2402⟩,Z3498⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4883,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z5817,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2611 u122 122),Z3735⟩,⟨⟨(R u84 Z891 84),(R Z5351 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1845,Z6832,Z1845,Z1845⟩,Z2855,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4247,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5384 u107 107),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨(R (R Z1920 u69 69) u102 102),(R (R Z6879 u108 108) u116 116),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,Z2912⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4598 u107 107),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u7 Z1149 7),(R Z5642 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z7497 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3351⟩,⟨⟨(R Z519 u27 27),Z4793,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R Z5731 u102 102) u127 127),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u46 Z2456 46),(R Z7821 u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3566⟩,⟨⟨(R u71 Z749 71),Z5235,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1746 106),(R Z5837 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2669,Z3806⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4426 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5405,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1986 7),(R Z7025 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z334,Z4642,Z334,Z334⟩,⟨(R Z1203 u20 20),(R Z5673 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2248,(R Z7590 u28 28),Z2248,Z2248⟩,Z3388⟩,⟨⟨Z573,Z4844,Z573,Z573⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z5747 u102 102),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,(R Z2504 u110 110),Z3635⟩,⟨⟨(R u78 Z795 78),(R Z5265 u102 102),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1813 u107 107),Z5863,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2764,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u69 69),Z5593,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2023 71),(R Z7223 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4682,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1288,Z5689,Z1288,Z1288⟩,⟨(R Z2321 u61 61),(R Z7714 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3443⟩,⟨⟨(R u78 Z632 78),(R Z4871 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1640,(R Z5799 u107 107),Z1640,Z1640⟩,(R u121 Z2551 121),Z3677⟩,⟨⟨(R u65 Z840 65),Z5299,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,(R Z6760 u108 108),Z1829,Z1829⟩,Z2830,Z3895⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4526 u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1121,(R Z5619 u107 107),Z1121,Z1121⟩,⟨Z2074,(R (R Z7360 u28 28) u116 116),Z2074,Z2074⟩,(R u126 Z3303 126)⟩,⟨⟨Z454,Z4722,Z454,Z454⟩,⟨(R u91 Z1384 91),(R Z5706 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2413,(R Z7756 u28 28),Z2413,Z2413⟩,Z3505⟩,⟨⟨(R u7 Z713 7),(R Z4888 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5821,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2620,Z3753⟩,⟨⟨Z897,Z5356,Z897,Z897⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6844 u28 28) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,Z2864,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4205,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5362 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z6856,Z1871,Z1871⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4535 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),Z5625,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2079 u102 102),(R Z7440 u108 108),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3317⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4772,(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5720 u102 102) u107 107),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2425,(R (R Z7763 u28 28) u108 108),Z2425,Z2425⟩,Z3524⟩,⟨⟨(R u7 Z722 7),Z4895,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5826,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2637,Z3775⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4283,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z961 91),Z5391,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1928,Z6926,Z1928,Z1928⟩,(R Z2925 u116 116)⟩,⟨⟨(R u71 Z319 71),(R (R Z4618 u107 107) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5651 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7530 u28 28),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3359⟩,⟨⟨Z547,Z4826,Z547,Z547⟩,⟨(R u84 Z1437 84),(R Z5736 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2465 46),(R Z7829 u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3610⟩,⟨⟨Z777,Z5251,Z777,Z777⟩,⟨(R Z1761 u102 102),Z5845,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2678,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4442,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u29 29),(R Z5411 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),(R Z7078 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z339 7),Z4651,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),(R Z5678 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2259,(R (R Z7595 u28 28) u116 116),Z2259,Z2259⟩,Z3417⟩,⟨⟨(R Z594 u108 108),(R (R Z4850 u102 102) u107 107),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u91 Z1584 91),(R (R Z5752 u102 102) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2515 57),Z3645⟩,⟨⟨(R u78 Z800 78),(R (R Z5284 u107 107) u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1818,Z5869,Z1818,Z1818⟩,(R Z2771 u125 125),Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4486,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z5599 u102 102) u107 107),Z1088,Z1088⟩,⟨Z2046,(R Z7254 u28 28),Z2046,Z2046⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨Z387,(R Z4691 u127 127),Z387,Z387⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5695,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7738 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R u78 Z680 78),Z4876,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1654 u94 94),(R (R Z5806 u107 107) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2584 u58 58),Z3694⟩,⟨⟨Z864,(R Z5306 u127 127),Z864,Z864⟩,⟨Z1834,Z6786,Z1834,Z1834⟩,Z2838,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4223,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z910,(R Z5368 u102 102),Z910,Z910⟩,⟨Z1893,Z6864,Z1893,Z1893⟩,Z2888⟩,⟨⟨Z263,(R Z4546 u102 102),Z263,Z263⟩,⟨(R u7 Z1137 7),Z5630,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R (R Z7451 u28 28) u116 116),Z2083,Z2083⟩,Z3323⟩,⟨⟨Z480,Z4782,Z480,Z480⟩,⟨(R u91 Z1421 91),(R (R (R Z5724 u102 102) u107 107) u127 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7767 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3531⟩,⟨⟨(R u71 Z736 71),Z4901,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,Z5830,Z1718,Z1718⟩,(R Z2661 u116 116),Z3783⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4295,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1004 84),Z5395,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1937,(R Z6955 u108 108),Z1937,Z1937⟩,(R Z2930 u116 116)⟩,⟨⟨(R u71 Z327 71),Z4627,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1184,(R Z5657 u102 102),Z1184,Z1184⟩,⟨Z2204,(R Z7561 u108 108),Z2204,Z2204⟩,Z3376⟩,⟨⟨Z553,Z4833,Z553,Z553⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5740 u102 102),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2488,(R (R Z7844 u108 108) u116 116),Z2488,Z2488⟩,Z3615⟩,⟨⟨(R Z781 u14 14),(R Z5257 u127 127),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1779,(R Z5851 u127 127),Z1779,Z1779⟩,Z2735,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4450,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,Z5415,Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z7155,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z343 7),Z4662,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1223,Z5682,Z1223,Z1223⟩,⟨(R Z2264 u42 42),(R Z7627 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3425⟩,⟨⟨(R Z598 u108 108),(R Z4854 u102 102),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1606,(R Z5792 u107 107),Z1606,Z1606⟩,(R u121 Z2538 121),Z3656⟩,⟨⟨(R u1 Z814 1),Z5288,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z6738 u28 28),Z1822,Z1822⟩,(R u126 Z2809 126),Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4498,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5603 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2054,(R Z7276 u116 116),Z2054,Z2054⟩,Z3231⟩,⟨⟨(R u65 Z415 65),Z4702,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z5699,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z7746 u28 28) u116 116),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3475⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4880,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1659,(R Z5811 u107 107),Z1659,Z1659⟩,(R (R Z2607 u116 116) u122 122),Z3725⟩,⟨⟨(R Z886 u20 20),Z5340,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1838,(R Z6808 u28 28),Z1838,Z1838⟩,Z2851,(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4235,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z5372 u102 102) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,(R Z6874 u108 108),Z1911,Z1911⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R Z271 u14 14),(R Z4589 u107 107),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1145 7),(R Z5637 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7483 u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3335⟩,⟨⟨Z493,(R Z4790 u107 107),Z493,Z493⟩,⟨(R u91 Z1426 91),(R Z5728 u102 102),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7813 u108 108) u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3548⟩,⟨⟨(R u71 Z745 71),(R Z5197 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1738 u42 42),(R Z5834 u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z2665,Z3801⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4307,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z5400,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1977,(R Z6996 u28 28),Z1977,Z1977⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z331 71),Z4637,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,(R Z5661 u102 102),Z1197,Z1197⟩,⟨Z2213,Z7587,Z2213,Z2213⟩,Z3384⟩,⟨⟨Z561,(R Z4840 u107 107),Z561,Z561⟩,⟨Z1553,(R Z5744 u102 102),Z1553,Z1553⟩,(R (R Z2501 u108 108) u110 110),Z3620⟩,⟨⟨(R u78 Z788 78),(R Z5262 u102 102),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1790,(R Z5856 u127 127),Z1790,Z1790⟩,(R (R Z2744 u54 54) u61 61),Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4459,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1060 93),(R Z5589 u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2019 71),(R Z7200 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3071⟩,⟨⟨(R u71 Z363 71),Z4674,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R Z5686 u127 127),Z1232,Z1232⟩,⟨(R u46 Z2297 46),(R (R Z7650 u28 28) u116 116),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3434⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4868 u107 107),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5796 u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u121 Z2547 121),Z3665⟩,⟨⟨(R u1 Z825 1),Z5293,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1826,Z6753,Z1826,Z1826⟩,Z2825,Z3883⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4521 u102 102),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1112,(R (R Z5607 u102 102) u127 127),Z1112,Z1112⟩,⟨Z2062,(R Z7322 u28 28),Z2062,Z2062⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4711,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),Z5703,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2404,(R (R Z7752 u28 28) u116 116),Z2404,Z2404⟩,Z3500⟩,⟨⟨Z705,Z4885,Z705,Z705⟩,⟨(R u65 Z1689 65),Z5818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2612 u116 116) u122 122),Z3741⟩,⟨⟨(R u84 Z892 84),(R Z5352 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1848,(R Z6835 u108 108),Z1848,Z1848⟩,Z2857,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4263,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R Z5386 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z6880 u108 108),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,Z2913⟩,⟨⟨(R u7 Z304 7),(R Z4602 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5643,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u106 Z2171 106),(R Z7518 u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3352⟩,⟨⟨(R u91 Z522 91),Z4794,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1430 91),(R Z5732 u102 102),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2458 46),(R Z7823 u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3568⟩,⟨⟨(R u71 Z751 71),Z5239,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1752 106),Z5838,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2671,Z3808⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4434 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5407 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z7043 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z335 7),Z4643,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R Z5674 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2249,(R Z7591 u28 28),Z2249,Z2249⟩,Z3390⟩,⟨⟨Z574,Z4845,Z574,Z574⟩,⟨(R (R Z1579 u27 27) u29 29),(R Z5748 u102 102),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,(R (R Z2506 u108 108) u110 110),Z3637⟩,⟨⟨(R u78 Z796 78),(R Z5266 u102 102),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1814,Z5864,Z1814,Z1814⟩,(R Z2766 u125 125),Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5594,Z1076,Z1076⟩,⟨Z2030,(R Z7244 u108 108),Z2030,Z2030⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4683,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1296,Z5690,Z1296,Z1296⟩,⟨Z2332,(R Z7716 u116 116),Z2332,Z2332⟩,Z3445⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z4872 u107 107),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1641,(R Z5800 u107 107),Z1641,Z1641⟩,Z2560,Z3689⟩,⟨⟨(R u65 Z843 65),(R Z5302 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,Z6761,Z1830,Z1830⟩,Z2832,Z3911⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4527 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1123 u94 94),(R Z5620 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2075,Z7387,Z2075,Z2075⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4723,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1385 91),(R Z5707 u127 127),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,(R (R Z7759 u28 28) u108 108),Z2415,Z2415⟩,Z3517⟩,⟨⟨(R u7 Z714 7),Z4889,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5822 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2623,Z3756⟩,⟨⟨Z899,Z5358,Z899,Z899⟩,⟨(R Z1867 u116 116),(R Z6845 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2872 u127 127),Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25618 ok25618)
