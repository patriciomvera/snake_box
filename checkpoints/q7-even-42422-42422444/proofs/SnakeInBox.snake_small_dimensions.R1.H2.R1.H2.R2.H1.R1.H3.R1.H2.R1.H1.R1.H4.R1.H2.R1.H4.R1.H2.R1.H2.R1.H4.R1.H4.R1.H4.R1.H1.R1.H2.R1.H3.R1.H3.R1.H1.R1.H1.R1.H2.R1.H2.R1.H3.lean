import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37508 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 8412535038512355262492) (lf 14966595743) (lf 14966595743)) (node (lf 105015844192430) (lf 8855401027962940342330) (lf 105015844192430) (lf 105015844192430)) (node (lf 193520556818464) (lf 8781532989073698357310) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 8265096200508301541416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (lf 1630361895557480490)) (node (node (lf 1237139) (lf 1080990361923141643) (lf 1237139) (lf 1237139)) (node (lf 837765199746654370) (lf 8634103141776224976940) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1843345) (lf 7969714090555602108424) (lf 1843345) (lf 1843345)) (lf 958517)) (node (node (lf 84122774184073) (lf 8633913979596758794264) (lf 84122774184073) (lf 84122774184073)) (node (lf 1080961229026328720) (lf 8855473082258443518004) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930389) (lf 8191075027137100775446) (lf 136904298930389) (lf 136904298930389)) (lf 3244315))) (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 9150548916650155622428) (lf 123705863954585) (lf 123705863954585)) (node (lf 13624729795) (lf 8412679180088710447180) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 972886378143219782) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523460) (lf 810733703893778460) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 127005875364007) (lf 9150611973642008690728) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576194228418) (lf 8855464095949909688410) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 15906676941)) (node (node (lf 99516071190661) (lf 6346436649659320827928) (lf 99516071190661) (lf 99516071190661)) (node (lf 95119232770189) (lf 9150404814656219037748) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 6124985642184786214924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17181909208)) (node (node (lf 85232590957989897410068490) (lf 9150548914451132366872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148056213) (lf 8043699250522946633782) (lf 12148056213) (lf 12148056213)) (node (lf 1558297154224209946) (lf 7969849208440028119066) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260711))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 8412490009113151242280) (lf 1351843) (lf 1351843)) (node (lf 14295801989) (lf 8043744303011894837332) (lf 14295801989) (lf 14295801989)) (lf 61029942616103)) (node (node (lf 1302663) (lf 1026919680147488820) (lf 1302663) (lf 1302663)) (node (lf 3288670245) (lf 6863008545114027376684) (lf 3288670245) (lf 3288670245)) (node (lf 15906480269) (lf 9150621013826612281444) (lf 15906480269) (lf 15906480269)) (lf 131407411994831)) (node (node (lf 84023517438318590189256710) (lf 6862963498122637312024) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468971) (lf 9150503893848021368884) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 720652913172807692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249018081)) (node (node (lf 15944730714125) (lf 9150638986443679940632) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623157) (lf 8265105215404137693238) (lf 8120623157) (lf 8120623157)) (node (lf 15101304989) (lf 7010555471708161441828) (lf 15101304989) (lf 15101304989)) (lf 3506485))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 7527091329569755938856) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 8634103163766457532500) (lf 15503843527) (lf 15503843527)) (lf 62129454243881)) (node (node (lf 11879456909) (lf 1008922873824018516) (lf 11879456909) (lf 11879456909)) (node (lf 92919873962120) (lf 9150503889449974857772) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040714443) (lf 855780694075883568) (lf 16040714443) (lf 16040714443)) (lf 17248952559)) (node (node (lf 1253401) (lf 9150395792063801491480) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 8265123228703135580212) (lf 3288703017) (lf 3288703017)) (node (lf 66526426882073) (lf 1071933684510949388) (lf 66526426882073) (lf 66526426882073)) (lf 3326217)) (node (node (lf 990878240020267148) (lf 6715425576528734748700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 172627486793754) (lf 8486529194683838267446) (lf 172627486793754) (lf 172627486793754)) (node (lf 123710025195727) (lf 8781650069469870669862) (lf 123710025195727) (lf 123710025195727)) (lf 3162439)))) (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 9150404801462079504412) (lf 12819095703) (lf 12819095703)) (node (lf 860289795624386718) (lf 9150593969139103825978) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025179297) (lf 891817186803892286) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 42334217707533) (lf 3408255) (lf 42334217707533) (lf 42334217707533)) (node (lf 88858040197222780681601030) (lf 8265105207707556298792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 9150611998930776129622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130857723322570)) (node (node (lf 46731190542357) (lf 1117024658043895920) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064422562) (lf 9150638997438796218412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6107603027) (lf 792708308187611144) (lf 6107603027) (lf 6107603027)) (lf 8121147447)) (node (node (lf 119307817394325) (lf 7896161310237346398232) (lf 119307817394325) (lf 119307817394325)) (node (lf 1532085) (lf 9150666023434607001652) (lf 1532085) (lf 1532085)) (node (lf 136903762026649) (lf 747680008495218710) (lf 136903762026649) (lf 136903762026649)) (lf 3440925))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 123705863905425) (lf 8634085118581622439964) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953940565910645915652) (lf 9150566957436944203852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13134604255219359170628) (lf 1071978764487688286) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 918828892453707908) (lf 1116978478555529244) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486322024707362447494) (lf 9150666016837537234984) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 182524098199620) (lf 9150639022727563657306) (lf 182524098199620) (lf 182524098199620)) (lf 1957999)) (node (node (lf 117108525670533) (lf 7527028270378879615000) (lf 117108525670533) (lf 117108525670533)) (node (lf 792728653582860428) (lf 8486340042399976734772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330671253) (lf 7231790286609372577804) (lf 121510330671253) (lf 121510330671253)) (lf 17181909208)) (node (node (lf 120407060603027) (lf 9150566928849641881624) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309015) (lf 8633995060882726027318) (lf 4228309015) (lf 4228309015)) (node (lf 122610245001371) (lf 8191327230915257237530) (lf 122610245001371) (lf 122610245001371)) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3506539) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 6862999535715749363752) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 8855401042256591503444) (lf 125908377182341) (lf 125908377182341)) (lf 108203214782563847118798918)) (node (node (lf 1695903) (lf 1116991672695062580) (lf 1695903) (lf 1695903)) (node (lf 57727112224777) (lf 8264961094718503436332) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 9150639029324633423974) (lf 5302214727) (lf 5302214727)) (lf 8855513644349823500462)) (node (node (lf 100615582834835) (lf 9150359763266782461976) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 8412670159695316156468) (lf 11879702699) (lf 11879702699)) (node (lf 122060287959238) (lf 7010555458514021908492) (lf 122060287959238) (lf 122060287959238)) (lf 3187075)) (node (node (lf 1279039888305635340) (lf 8043537106642709839900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8120623129) (lf 8855401025763917086774) (lf 8120623129) (lf 8120623129)) (node (lf 8265136760400524181660) (lf 7305766427282834440228) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326265))) (node (node (node (lf 9740061023700435124228) (lf 3408249) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125905692598437) (lf 8264961092519480180776) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 9150621005030519259220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66527500738601)) (node (node (lf 1187977) (lf 981902375571374166) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 8634031084182186917932) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695949) (lf 1071978764957499486) (lf 1695949) (lf 1695949)) (lf 17248952497)) (node (node (lf 48930482233367) (lf 7896026202248525037592) (lf 48930482233367) (lf 48930482233367)) (node (lf 7583703081) (lf 8855419039062914973748) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769369) (lf 8191029990041315360788) (lf 66526963769369) (lf 66526963769369)) (lf 3211535)) (node (node (lf 2214846487) (lf 8264952078723155656732) (lf 2214846487) (lf 2214846487)) (node (lf 12819325083) (lf 8634112154473037873206) (lf 12819325083) (lf 12819325083)) (node (lf 122610245099727) (lf 8191210146121038413866) (lf 122610245099727) (lf 122610245099727)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 8633995046589074866204) (lf 1318945) (lf 1318945)) (node (lf 401441) (lf 9150620990736868098106) (lf 401441) (lf 401441)) (node (lf 15101304993) (lf 972881980096708670) (lf 15101304993) (lf 15101304993))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 8265123222106065813544) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 9150639020528540401750) (lf 120410282221763) (lf 120410282221763)) (lf 130857655943338)) (node (node (lf 99516071190675) (lf 6715317487938654404632) (lf 99516071190675) (lf 99516071190675)) (node (lf 24741897609229) (lf 7822239241346715402292) (lf 24741897609229) (lf 24741897609229)) (node (lf 102157552558725185994768402) (lf 855758702970912776) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 7986798679)) (node (node (lf 972865490711134356) (lf 8855392002071987912728) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1499299) (lf 8264979114614571089974) (lf 1499299) (lf 1499299)) (node (lf 16711884953) (lf 7969849206241004863510) (lf 16711884953) (lf 16711884953)) (lf 3178785))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821472912) (lf 8855464061865049227292) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369543875) (lf 8486529206778466173004) (lf 15369543875) (lf 15369543875)) (lf 130307497435301)) (node (node (lf 385055) (lf 1116985075625295912) (lf 385055) (lf 385055)) (node (lf 22542605918217) (lf 7896017206044386557996) (lf 22542605918217) (lf 22542605918217)) (node (lf 182524098150412) (lf 8855464099248444571744) (lf 182524098150412) (lf 182524098150412)) (lf 7584210991)) (node (node (lf 7822122132367603810436) (lf 8264898033328603856920) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1062946280693858444) (lf 7822338320538517733428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 120960574849172) (lf 8191020978444014092300) (lf 120960574849172) (lf 120960574849172)) (lf 1941725)) (node (node (lf 120409073868947) (lf 8855446045267516456984) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437512784544503480342) (lf 8043735279319965663286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120960977551514) (lf 7969849211738563002400) (lf 120960977551514) (lf 120960977551514)) (lf 3457325))) (node (node (node (lf 7231862348606289805445) (lf 3309935) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894308389) (lf 8043591156435308150824) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 8634058127770183745620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15973802150)) (node (node (lf 1140957193) (lf 1008906381149601846) (lf 1140957193) (lf 1140957193)) (node (lf 7046766601) (lf 8855256905078282829868) (lf 7046766601) (lf 7046766601)) (node (lf 7449731143) (lf 720652914045222924) (lf 7449731143) (lf 7449731143)) (lf 1974385)) (node (node (lf 118209782161559) (lf 7822230218754297856024) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 9150539922645040398388) (lf 11745452199) (lf 11745452199)) (node (lf 999917878962077846) (lf 7305766414088694906892) (lf 999917878962077846) (lf 999917878962077846)) (lf 3482023)) (node (node (lf 86322065875085) (lf 9150341751067296202780) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120606745) (lf 8634058111277509328950) (lf 8120606745) (lf 8120606745)) (node (lf 6510338135) (lf 792724800862027814) (lf 6510338135) (lf 6510338135)) (lf 3473723))) (node (node (node (lf 10268778629) (lf 3506553) (lf 10268778629) (lf 10268778629)) (node (lf 99517413499013) (lf 8855256902879259574312) (lf 99517413499013) (lf 99517413499013)) (node (lf 1777863) (lf 8412697199984778100822) (lf 1777863) (lf 1777863)) (lf 13282196226605860044840)) (node (node (lf 1204243) (lf 1117010364392734806) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 8265105209906579554348) (lf 102816082665643) (lf 102816082665643)) (node (lf 1974479) (lf 7010429355525432049672) (lf 1974479) (lf 1974479)) (lf 958547)) (node (node (lf 2214797333) (lf 8486322012608304431128) (lf 2214797333) (lf 2214797333)) (node (lf 132503030849705) (lf 8634085131775761973300) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441764505) (lf 7010555462912068419604) (lf 119311441764505) (lf 119311441764505)) (lf 3326223)) (node (node (lf 4228112411) (lf 8855247889082935050268) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 9150639002936354357302) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 7231979457584931782704) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 1204357) (lf 1204357)) (node (lf 6509830169) (lf 8634031075386093895708) (lf 6509830169) (lf 6509830169)) (node (lf 5570601027) (lf 8634031101774372962380) (lf 5570601027) (lf 5570601027)) (node (lf 9445746397716005191840) (lf 1071961172301643838) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 95118293049477) (lf 963853892201398296) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005338443943) (lf 8855446054063609479208) (lf 127005338443943) (lf 127005338443943)) (node (lf 129206509461699) (lf 8634085152666482901082) (lf 129206509461699) (lf 129206509461699)) (lf 15906726061)) (node (node (lf 117110136283283) (lf 8486204919017992585240) (lf 117110136283283) (lf 117110136283283)) (node (lf 1351104630041640972) (lf 8412535051706494795828) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 46734814781461) (lf 5534689831825006821388) (lf 46734814781461) (lf 46734814781461)) (lf 8121147497)) (node (node (lf 1269787) (lf 8412679151501408124952) (lf 1269787) (lf 1269787)) (node (lf 837769598329962642) (lf 8855274924974350483510) (lf 837769598329962642) (lf 837769598329962642)) (node (lf 52232909840411) (lf 8191327228716233981974) (lf 52232909840411) (lf 52232909840411)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3424615) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 9150638988642703196188) (lf 2885984291) (lf 2885984291)) (node (lf 14295867589) (lf 8855473095452583051340) (lf 14295867589) (lf 14295867589)) (lf 129757741613220)) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 57727649128487) (lf 8486313016404165951532) (lf 57727649128487) (lf 57727649128487)) (node (lf 121509793849541) (lf 9150639026026098540640) (lf 121509793849541) (lf 121509793849541)) (lf 132507192090855)) (node (node (lf 7822230220957885309060) (lf 8855193843688383250456) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228259887) (lf 8412634130898297126964) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 7010456379322219577356) (lf 52232775720983) (lf 52232775720983)) (lf 210014640652350)) (node (node (lf 981886983952621714) (lf 8855464059666025971736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104465886920854) (lf 8634031089679745056822) (lf 104465886920854) (lf 104465886920854)) (node (lf 14832853197) (lf 972865487422292000) (lf 14832853197) (lf 14832853197)) (lf 3211569))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 8633886966795087544360) (lf 95119098552483) (lf 95119098552483)) (node (lf 13893165251) (lf 8634085149367948017748) (lf 13893165251) (lf 13893165251)) (lf 62129454243941)) (node (node (lf 3288473609) (lf 1116992772206690358) (lf 3288473609) (lf 3288473609)) (node (lf 97318121808009) (lf 8265060173910305767468) (lf 97318121808009) (lf 97318121808009)) (node (lf 1827023) (lf 909811794976522266) (lf 1827023) (lf 1827023)) (lf 202317723713584)) (node (node (lf 7895918115861830975622) (lf 8412526029114077249560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452263) (lf 8486466143189543338036) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 855760901994168332) (lf 66526426882133) (lf 66526426882133)) (lf 3211529)) (node (node (lf 121506572181645) (lf 7822194192156302082076) (lf 121506572181645) (lf 121506572181645)) (node (lf 11511308763640348606488) (lf 8486511180285328752694) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 6376087631) (lf 7969885243834116915238) (lf 6376087631) (lf 6376087631)) (lf 3408193))) (node (node (node (lf 11342585993) (lf 3391869) (lf 11342585993) (lf 11342585993)) (node (lf 6641602578041397330052) (lf 9150422822457658785832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1613961) (lf 9150566962934502342742) (lf 1613961) (lf 1613961)) (lf 61030076604459)) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 8265123224305089069100) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079629) (lf 7969669054559328321544) (lf 16175079629) (lf 16175079629)) (lf 1666396741098553426)) (node (node (lf 48930482233353) (lf 7822257240352062128152) (lf 48930482233353) (lf 48930482233353)) (node (lf 132503030800529) (lf 8634103146174271488052) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711885015) (lf 8191246162823429537812) (lf 16711885015) (lf 16711885015)) (lf 3293463)) (node (node (lf 6375858207) (lf 7822239228152575868956) (lf 6375858207) (lf 6375858207)) (node (lf 516127) (lf 8265096210403906191418) (lf 516127) (lf 516127)) (node (lf 1843297) (lf 7305793463174249873470) (lf 1843297) (lf 1843297)) (lf 3342675))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 8486322014807327686684) (lf 10671579287) (lf 10671579287)) (node (lf 105015844192414) (lf 9150548933142830039098) (lf 105015844192414) (lf 105015844192414)) (node (lf 1585320401457315872) (lf 7453376422963449479230) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 352267) (lf 3539325) (lf 352267) (lf 352267)) (node (lf 8412526040113757855876) (lf 8855392010868080934952) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 58829979623499) (lf 9150593984532266614870) (lf 58829979623499) (lf 58829979623499)) (lf 131407546245323)) (node (node (lf 1269907) (lf 1117019160485757030) (lf 1269907) (lf 1269907)) (node (lf 1053937981860438178) (lf 8855464070661142249516) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1974417) (lf 720650714149552136) (lf 1974417) (lf 1974417)) (lf 991351)) (node (node (lf 119307280507029) (lf 8855274908481676066840) (lf 119307280507029) (lf 119307280507029)) (node (lf 1080961229026295952) (lf 9150620987438333214772) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622493337) (lf 720658410730946582) (lf 123709622493337) (lf 123709622493337)) (lf 3293467))) (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 88521223381137) (lf 9150566931048665137180) (lf 88521223381137) (lf 88521223381137)) (node (lf 111063963566275) (lf 8634040108973627719756) (lf 111063963566275) (lf 111063963566275)) (node (lf 57731139264581) (lf 999907975907491910) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 918820095555379332) (lf 819740903148535836) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 6715398561535624495238) (lf 8855473075661373751336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173398221003) (lf 9150612001129799385178) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 15906676909)) (node (node (lf 117108257235077) (lf 6641584554839210524696) (lf 117108257235077) (lf 117108257235077)) (node (lf 130303739125901) (lf 7822257255745224917044) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308436063486509076) (lf 6272559594774731063308) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2097401)) (node (node (lf 102815008792731) (lf 8265123213309972791320) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148048020) (lf 8265060179407863906358) (lf 12148048020) (lf 12148048020)) (node (lf 1558295504352788506) (lf 8191210137324945391642) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3391851) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 8486276985408123666472) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 8265105231896812109908) (lf 15369543813) (lf 15369543813)) (lf 65427989127239)) (node (node (lf 1433735) (lf 1035926877187244043) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 7822239236948668891180) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793800333) (lf 8855491123045232099428) (lf 121509793800333) (lf 121509793800333)) (lf 131407411994799)) (node (node (lf 84023517546404981246148614) (lf 7527046284777389129752) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228243495) (lf 7896161325630509187124) (lf 4228243495) (lf 4228243495)) (node (lf 103367511405016791359471638) (lf 7010501415318493364236) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17248952545)) (node (node (lf 18143888187405) (lf 9150666008041444212760) (lf 18143888187405) (lf 18143888187405)) (node (lf 450601) (lf 8412679167994082541622) (lf 450601) (lf 450601)) (node (lf 14832804045) (lf 7969786163542802956324) (lf 14832804045) (lf 14832804045)) (lf 3522869))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 7822239234749645635624) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909063) (lf 8855464092651374805076) (lf 15503909063) (lf 15503909063)) (lf 66527500754985)) (node (node (lf 1187981) (lf 1035944471588290644) (lf 1187981) (lf 1187981)) (node (lf 96768366002312) (lf 8265096202707324796972) (lf 96768366002312) (lf 96768366002312)) (node (lf 14966972615) (lf 999895882152001584) (lf 14966972615) (lf 14966972615)) (lf 141303419363505)) (node (node (lf 1677910037) (lf 6863008534118911098904) (lf 1677910037) (lf 1677910037)) (node (lf 62125695672361) (lf 8412697181293080428596) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769429) (lf 5903633724897170210836) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 990879889489035404) (lf 7527082315773431414812) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1414164371814563866) (lf 8634103147273783115830) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195679) (lf 7969786166841337839658) (lf 123710025195679) (lf 123710025195679)) (lf 3211591)))) (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 9150422815860589019164) (lf 14966579351) (lf 14966579351)) (node (lf 516145) (lf 8855464078357723643962) (lf 516145) (lf 516145)) (node (lf 15101321377) (lf 8781541996272953114686) (lf 15101321377) (lf 15101321377))) (node (node (lf 42333143932933) (lf 3441023) (lf 42333143932933) (lf 42333143932933)) (node (lf 88859811084653856798556166) (lf 8412679160297501147176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813212455107) (lf 8855473100950141190230) (lf 113813212455107) (lf 113813212455107)) (lf 130857723322538)) (node (node (lf 46732801155093) (lf 6198808653873847435288) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 9150666019036560490540) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 7231979435594699227144) (lf 5704933395) (lf 5704933395)) (lf 974951)) (node (node (lf 119307280490633) (lf 8265096191712208519192) (lf 119307280490633) (lf 119307280490633)) (node (lf 1482915) (lf 7527109351664846848054) (lf 1482915) (lf 1482915)) (node (lf 16711950553) (lf 792716004769005590) (lf 16711950553) (lf 16711950553)) (lf 3473693))) (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 725166411895472272) (lf 9150593952646429409308) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 11953940565911115702276) (lf 8634085144969901506636) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 13134604255219359170596)) (node (node (lf 253969) (lf 819747500218302504) (lf 253969) (lf 253969)) (node (lf 8486322024707295297670) (lf 6715425585324827770924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 9150666044325327929434) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 62129856929895)) (node (node (lf 117110136348821) (lf 7822176175558769311768) (lf 117110136348821) (lf 117110136348821)) (node (lf 1062946280693907620) (lf 8633913994989921583156) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 120960776315076) (lf 7305577262904345001996) (lf 120960776315076) (lf 120960776315076)) (lf 3113076)) (node (node (lf 120409073885339) (lf 8412724187497681911832) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691307031) (lf 8855355989767643299894) (lf 3691307031) (lf 3691307031)) (node (lf 122060556427466) (lf 6493992592248802672672) (lf 122060556427466) (lf 122060556427466)) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3539307) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 7527082322370501181480) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670172895966150788) (lf 9150548947436481200212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108203214782563847118798886)) (node (node (lf 1695919) (lf 954863182198259719) (lf 1695919) (lf 1695919)) (node (lf 3288670217) (lf 8412535047308448284716) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (lf 1080995317913600174)) (node (node (lf 118207768879251) (lf 6715425574329711493144) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 8486457135990288580660) (lf 11879702695) (lf 11879702695)) (node (lf 999917878962077846) (lf 7969786150348663422988) (lf 999917878962077846) (lf 999917878962077846)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 8264898035527627112476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 434217) (lf 9150548930943806783542) (lf 434217) (lf 434217)) (node (lf 1826911) (lf 7969849213937586257956) (lf 1826911) (lf 1826911)) (lf 3359035))) (node (node (node (lf 9740061028098481635332) (lf 3424633) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 99517145063557) (lf 8412535045109425029160) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630405) (lf 8855491114249139077204) (lf 1630405) (lf 1630405)) (lf 66528037642281)) (node (node (lf 11879587985) (lf 1008923973335646294) (lf 11879587985) (lf 11879587985)) (node (lf 90067113590792198824411146) (lf 8855392013067104190508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15101190349) (lf 5460866824533992112136) (lf 15101190349) (lf 15101190349)) (lf 1153054011731837104)) (node (node (lf 1677910025) (lf 8043600154838469885976) (lf 1677910025) (lf 1677910025)) (node (lf 91882494582086001678942224) (lf 9150566944242804670516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709622509781) (lf 7010456383720266088468) (lf 123709622509781) (lf 123709622509781)) (lf 3244303)) (node (node (lf 4228128799) (lf 8412526031313100505116) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 8855473083357955145782) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099679) (lf 8781505956480817807402) (lf 122610245099679) (lf 122610245099679)) (lf 3342663)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 2214830105) (lf 9150503880653881835548) (lf 2214830105) (lf 2214830105)) (node (lf 175926021586976) (lf 9150639005135377612858) (lf 175926021586976) (lf 175926021586976)) (node (lf 17248821465) (lf 8781623061066245931070) (lf 17248821465) (lf 17248821465))) (node (node (lf 95117487743109) (lf 126452897726475) (lf 95117487743109) (lf 95117487743109)) (node (lf 100616656707747) (lf 8412697174696010661928) (lf 100616656707747) (lf 100616656707747)) (node (lf 129206375243971) (lf 9150666042126304673878) (lf 129206375243971) (lf 129206375243971)) (lf 16175177963)) (node (node (lf 117108257235091) (lf 8043483061248158040088) (lf 117108257235091) (lf 117108257235091)) (node (lf 26941055082509) (lf 7896026217641687826484) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8781505937789120135176) (lf 1744981) (lf 1744981)) (lf 7986798647)) (node (node (lf 972861642219094152) (lf 9150539907251877609496) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1499283) (lf 8412553067204515938358) (lf 1499283) (lf 1499283)) (node (lf 9150593986187843240088) (lf 8191210135125922136086) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211553))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837687255184) (lf 9150611967044938924060) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 117111747289283) (lf 8634103159368411021388) (lf 117111747289283) (lf 117111747289283)) (lf 15839568068)) (node (node (lf 647199) (lf 1116985074618007563) (lf 647199) (lf 647199)) (node (lf 57727112241189) (lf 8043591158634331406380) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980293) (lf 9150612004428334268512) (lf 13758980293) (lf 13758980293)) (lf 7449960551)) (node (node (lf 7822230220957885309074) (lf 8412471985918548705304) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1433647) (lf 7896125296833490157620) (lf 1433647) (lf 1433647)) (node (lf 990910679573102740) (lf 666609717644263436) (lf 990910679573102740) (lf 990910679573102740)) (lf 17181802716)) (node (node (lf 837756402579759250) (lf 9150593950447406153752) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819292311) (lf 8265096208204882935862) (lf 12819292311) (lf 12819292311)) (node (lf 122060489179290) (lf 8191210140623480274976) (lf 122060489179290) (lf 122060489179290)) (lf 3506477))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 8264952085320225423400) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504384708614) (lf 9150566961834990714964) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15503769766)) (node (node (lf 2214731789) (lf 1026920779659116598) (lf 2214731789) (lf 2214731789)) (node (lf 97318121824421) (lf 9150404810258172526636) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449862223) (lf 747674511809495052) (lf 7449862223) (lf 7449862223)) (lf 62129856913457)) (node (node (lf 118209782145171) (lf 7896017195049270280216) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226795) (lf 8043744285419708792884) (lf 12819226795) (lf 12819226795)) (node (lf 122060220711062) (lf 7453340366678639755276) (lf 122060220711062) (lf 122060220711062)) (lf 3514795)) (node (node (lf 121506572230805) (lf 6641602571436743295004) (lf 121506572230805) (lf 121506572230805)) (node (lf 335897) (lf 8855419040162426601526) (lf 335897) (lf 335897)) (node (lf 6510338127) (lf 7231979452087373643814) (lf 6510338127) (lf 6510338127)) (lf 3506491))) (node (node (node (lf 11342520453) (lf 3187075) (lf 11342520453) (lf 11342520453)) (node (lf 125906229502117) (lf 9150404808059149271080) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630345) (lf 8486484176279750525014) (lf 1630345) (lf 1630345)) (lf 13282196226605860028456)) (node (node (lf 1543675923) (lf 1035947767908483083) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 8486466138791496826924) (lf 129204361732267) (lf 129204361732267)) (node (lf 1843405) (lf 7969660047360073564168) (lf 1843405) (lf 1843405)) (lf 974947)) (node (node (lf 1677893641) (lf 8633895965198249279512) (lf 1677893641) (lf 1677893641)) (node (lf 97318390276241) (lf 8855446060660679245876) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272279) (lf 7969849205141493235732) (lf 15101272279) (lf 15101272279)) (lf 3162391)) (node (node (lf 6375596059) (lf 9150395794262824747036) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 9150666024534118629430) (lf 4228341815) (lf 4228341815)) (node (lf 1008928926708908190) (lf 7969849220534656024624) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 9150539909450900865052) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 8855392030659290234956) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 999906876395864132) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479093893) (lf 1008889888475185176) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875314855) (lf 9150593959243499175976) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 8855446081551400173658) (lf 129207314800843) (lf 129207314800843)) (lf 16175177957)) (node (node (lf 86321931657349) (lf 8633778871607937433624) (lf 86321931657349) (lf 86321931657349)) (node (lf 1351106279510409228) (lf 8486322028001467220020) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972254741) (lf 5682263784414951669772) (lf 48933972254741) (lf 48933972254741)) (lf 8121147481)) (node (node (lf 32437539397651) (lf 8486466127796380549144) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482805) (lf 9150422830154240180278) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 6493974574551758274586) (lf 50033349713947) (lf 50033349713947)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 2886000675) (lf 9150666010240467468316) (lf 2886000675) (lf 2886000675)) (node (lf 15369609413) (lf 9150621000632472748108) (lf 15369609413) (lf 15369609413)) (lf 129757741613220)) (node (node (lf 1302673) (lf 819754097288069172) (lf 1302673) (lf 1302673)) (node (lf 2751782921) (lf 8633886968994110799916) (lf 2751782921) (lf 2751782921)) (node (lf 121509793849485) (lf 9150666047623862812768) (lf 121509793849485) (lf 121509793849485)) (lf 132507192090831)) (node (node (lf 1237015) (lf 9150341748868272947224) (lf 1237015) (lf 1237015)) (node (lf 7449485359) (lf 8486421107193269551156) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 6051252709085342334988) (lf 48934106488855) (lf 48934106488855)) (lf 210014640521278)) (node (node (lf 1286173) (lf 9150611964845915668504) (lf 1286173) (lf 1286173)) (node (lf 450613) (lf 8855392018564662329398) (lf 450613) (lf 450613)) (node (lf 14832853149) (lf 7010510435711887654948) (lf 14832853149) (lf 14832853149)) (lf 3244337))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 99517145063587) (lf 8855247895680004816936) (lf 99517145063587) (lf 99517145063587)) (node (lf 14430036163) (lf 8855446078252865290324) (lf 14430036163) (lf 14430036163)) (lf 66527500755045)) (node (node (lf 3288604689) (lf 1035930175722176523) (lf 3288604689) (lf 3288604689)) (node (lf 792726454291169416) (lf 8412634126500250615852) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1958095) (lf 1071941381562155034) (lf 1958095) (lf 1958095)) (lf 202317723664432)) (node (node (lf 7896026202252887867526) (lf 8486313005409049673752) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16040583343) (lf 8634040095779488186420) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 8781505939988143390732) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 720662262378037388) (lf 8412490002516081475612) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 8634085132875273601078) (lf 1531963) (lf 1531963)) (node (lf 6376054863) (lf 8191246172719034187814) (lf 6376054863) (lf 6376054863)) (lf 3522881))) (node (node (node (lf 11342651529) (lf 3416479) (lf 11342651529) (lf 11342651529)) (node (lf 8412526040113757855906) (lf 9150503887250951602216) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14564237449) (lf 8412724221582542372950) (lf 14564237449) (lf 14564237449)) (lf 1630363545429098570)) (node (node (lf 10403094675) (lf 1035953265466703883) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 8634058105779951190060) (lf 129204361715875) (lf 129204361715875)) (node (lf 15101173905) (lf 8191029983444245594120) (lf 15101173905) (lf 15101173905)) (lf 991349)) (node (node (lf 5972959257) (lf 7896044216647034552344) (lf 5972959257) (lf 5972959257)) (node (lf 797232803100295312) (lf 8855464075059188760628) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384921) (lf 8191327227616722354196) (lf 14564384921) (lf 14564384921)) (lf 3326231)) (node (node (lf 10805829787) (lf 7896026204447548293148) (lf 10805829787) (lf 10805829787)) (node (lf 4228341815) (lf 8412670162993851039802) (lf 4228341815) (lf 4228341815)) (node (lf 53332690018337) (lf 7969876249829001691198) (lf 53332690018337) (lf 53332690018337)) (lf 3375445))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 8633895967397272535068) (lf 12819095707) (lf 12819095707)) (node (lf 105015844126878) (lf 8412724206189379584058) (lf 105015844126878) (lf 105015844126878)) (node (lf 193520556769312) (lf 7969885257028256448574) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 9150539916047970631720) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 8634103164865969160278) (lf 58829979639883) (lf 58829979639883)) (lf 130307900137643)) (node (node (lf 1220629) (lf 1117019159478976523) (lf 1220629) (lf 1220629)) (node (lf 1053944579064430763) (lf 9150611975841031946284) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1080987069697327248) (lf 6494001586253917896712) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 8121147495)) (node (node (lf 88520954929289) (lf 9150422813661565763608) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080961228892078224) (lf 8855491096656953032756) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16711885013) (lf 7305658333195195957270) (lf 16711885013) (lf 16711885013)) (lf 3375389))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 123705863938201) (lf 8412724189696705167388) (lf 123705863938201) (lf 123705863938201)) (node (lf 1613893) (lf 9150548943038434689100) (lf 1613893) (lf 1613893)) (node (lf 57731139264549) (lf 8781650087062056714310) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 918828891648401540) (lf 963856091224653852) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486285992611741450374) (lf 9150620980841263448104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 8855473103149164445786) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 15906480301)) (node (node (lf 117110136316053) (lf 6715371531134182948888) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318390243469) (lf 8264979113515059462196) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 6493920523659648335884) (lf 121510599237781) (lf 121510599237781)) (lf 17181909208)) (node (node (lf 120407194837147) (lf 8634058094784834912280) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 8412634131997808754742) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 855768598575562778) (lf 122610379350219) (lf 122610379350219)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3441003) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 9150359772062875484200) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 8412679184486756958292) (lf 125908377247941) (lf 125908377247941)) (lf 57731273252903)) (node (node (lf 1695879) (lf 1053941277911760948) (lf 1695879) (lf 1695879)) (node (lf 57727649128485) (lf 7896026213243641315372) (lf 57727649128485) (lf 57727649128485)) (node (lf 8707854107422429315212) (lf 9150639028225121796196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1080995317913796814)) (node (node (lf 84023517546408279848181766) (lf 8043555118842196099096) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7449468967) (lf 8043735278220454035508) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 7969732107153134878732) (lf 119311441649815) (lf 119311441649815)) (lf 141303889133792)) (node (node (lf 10477894764999764770828) (lf 6641584557038233780252) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 450585) (lf 8486466144289054965814) (lf 450585) (lf 450585)) (node (lf 14832803997) (lf 792723701350400036) (lf 14832803997) (lf 14832803997)) (lf 3424567))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 7896026211044618059816) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486173379) (lf 9150611997831264501844) (lf 127007486173379) (lf 127007486173379)) (lf 66528037642341)) (node (node (lf 10805715081) (lf 1035944469373550603) (lf 10805715081) (lf 10805715081)) (node (lf 96768365985928) (lf 8412670155297269645356) (lf 96768365985928) (lf 96768365985928)) (node (lf 16040714439) (lf 999903578733396030) (lf 16040714439) (lf 16040714439)) (lf 16175194289)) (node (node (lf 18143619768329) (lf 7527091320773662916632) (lf 18143619768329) (lf 18143619768329)) (node (lf 3288702993) (lf 8486484157588052852788) (lf 3288702993) (lf 3288702993)) (node (lf 53332287332377) (lf 7010438369321756573716) (lf 53332287332377) (lf 53332287332377)) (lf 3244301)) (node (node (lf 1302559) (lf 7822230220953321111580) (lf 1302559) (lf 1302559)) (node (lf 172627285327898) (lf 8855464076158700388406) (lf 172627285327898) (lf 172627285327898)) (node (lf 123710025162959) (lf 7231979454286396899370) (lf 123710025162959) (lf 123710025162959)) (lf 3227975)))) (node (node (node (node (lf 548875) (lf 3490135) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 8412634117704157593628) (lf 14966841503) (lf 14966841503)) (node (lf 516129) (lf 9150611983537613340730) (lf 516129) (lf 516129)) (node (lf 141302345490593) (lf 8781560010671462629438) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120682653817520134) (lf 8855401018067335692328) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416455883) (lf 9150621006130030886998) (lf 120410416455883) (lf 120410416455883)) (lf 1071986469458493610)) (node (node (lf 46732801187861) (lf 6346382606463792283672) (lf 46732801187861) (lf 46732801187861)) (node (lf 26941055131685) (lf 6863008549512073887796) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 7969849198544423469064) (lf 6107619411) (lf 6107619411)) (lf 974935)) (node (node (lf 119307817394313) (lf 8412670144302153367576) (lf 119307817394313) (lf 119307817394313)) (node (lf 1482899) (lf 7822257256844736544822) (lf 1482899) (lf 1482899)) (node (lf 15101272217) (lf 7305766419586253045782) (lf 15101272217) (lf 15101272217)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (node (lf 1008894837821505688) (lf 8486529180390187106332) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 13758931139) (lf 8855446073854818779212) (lf 13758931139) (lf 13758931139)) (lf 13134604253569890156580)) (node (node (lf 385041) (lf 1035920280117379083) (lf 385041) (lf 385041)) (node (lf 1384489) (lf 7527082324569524437036) (lf 1384489) (lf 1384489)) (node (lf 182524098199564) (lf 8486529217773582450784) (lf 182524098199564) (lf 182524098199564)) (lf 7584211051)) (node (node (lf 117110136283269) (lf 7895963151853741735960) (lf 117110136283269) (lf 117110136283269)) (node (lf 1062946280693907596) (lf 8855274923874838855732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120960776315028) (lf 7453151215494289850380) (lf 120960776315028) (lf 120960776315028)) (lf 2105581)) (node (node (lf 120407194820755) (lf 8486511163792654336024) (lf 120407194820755) (lf 120407194820755)) (node (lf 7986405399) (lf 9150503894947532996662) (lf 7986405399) (lf 7986405399)) (node (lf 122060556427418) (lf 7010528447911373914144) (lf 122060556427418) (lf 122060556427418)) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 29140078370853) (lf 7822230227550390878248) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 8265123246295321624660) (lf 1630279) (lf 1630279)) (lf 131407143297191)) (node (node (lf 927837191354318982) (lf 954863185621057590) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7046832169) (lf 8486322023603420708908) (lf 7046832169) (lf 7046832169)) (node (lf 7449731147) (lf 9150666053121420951658) (lf 7449731147) (lf 7449731147)) (lf 1080995317645164718)) (node (node (lf 100615985504407) (lf 6862999526919656341528) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 8634031088580233429044) (lf 12819243183) (lf 12819243183)) (node (lf 122060287959190) (lf 792710507210866700) (lf 122060287959190) (lf 122060287959190)) (lf 3318163)) (node (node (lf 1279039888305586188) (lf 8486258964412544385052) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 434201) (lf 8265123229802647207990) (lf 434201) (lf 434201)) (node (lf 53332690034775) (lf 8191210142822503530532) (lf 53332690034775) (lf 53332690034775)) (lf 3391803))) (node (node (node (lf 9740061028098951421958) (lf 3449251) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 125906229469349) (lf 8486322021404397453352) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564253893) (lf 9150639019429028773972) (lf 14564253893) (lf 14564253893)) (lf 13282160193960349040680)) (node (node (lf 1319057) (lf 1035945571099918422) (lf 1319057) (lf 1319057)) (node (lf 90068884478223274941366282) (lf 9150539918246993887276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174932173) (lf 5534689829625983565832) (lf 16174932173) (lf 16174932173)) (lf 974965)) (node (node (lf 48929945346057) (lf 8264961083723387158552) (lf 48929945346057) (lf 48929945346057)) (node (lf 97318524526761) (lf 8412724202890844700724) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564384981) (lf 6493974571253223391252) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 6375612447) (lf 8486313007608072929308) (lf 6375612447) (lf 6375612447)) (node (lf 12550758555) (lf 9150620988537844842550) (lf 12550758555) (lf 12550758555)) (node (lf 1008928926708973774) (lf 972870984980430890) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 8412670146501176623132) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 9150666026733141884986) (lf 1597507) (lf 1597507)) (node (lf 15101272225) (lf 999903577860980798) (lf 15101272225) (lf 15101272225))) (node (node (lf 95118293082253) (lf 810731504870522904) (lf 95118293082253) (lf 95118293082253)) (node (lf 127004935774371) (lf 8855419032465845207080) (lf 127004935774371) (lf 127004935774371)) (node (lf 129207314784459) (lf 8412724223781565628506) (lf 129207314784459) (lf 129207314784459)) (lf 15906726117)) (node (node (lf 99516339626131) (lf 8264843990133075312664) (lf 99516339626131) (lf 99516339626131)) (node (lf 1351106279510458404) (lf 8043600170231632674868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972369477) (lf 8191246156226359771144) (lf 48933972369477) (lf 48933972369477)) (lf 7986667575)) (node (node (lf 972865490711134344) (lf 8043744270026546003992) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1532067) (lf 8486340043499488362550) (lf 1532067) (lf 1532067)) (node (lf 1794139) (lf 855766399552307222) (lf 1794139) (lf 1794139)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 8855473069064303984668) (lf 1335331) (lf 1335331)) (node (lf 125907840311491) (lf 8855464088253328293964) (lf 125907840311491) (lf 125907840311491)) (lf 15839568036)) (node (node (lf 647215) (lf 1035922479140667403) (lf 647215) (lf 647215)) (node (lf 3288670247) (lf 8264952087519248678956) (lf 3288670247) (lf 3288670247)) (node (lf 14832738507) (lf 8855473106447699329120) (lf 14832738507) (lf 14832738507)) (lf 7449960527)) (node (node (lf 7822230218758660702340) (lf 8486258962213521129496) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288719403) (lf 8043699249423435006004) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 8781316788803793485836) (lf 1761367) (lf 1761367)) (lf 7449862207)) (node (node (lf 981871590655615122) (lf 8486529178191163850776) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12282290327) (lf 8412670160794827784246) (lf 12282290327) (lf 12282290327)) (node (lf 15101305051) (lf 855771897110446112) (lf 15101305051) (lf 15101305051)) (lf 3522861))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 8412526037910170271784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504854511622) (lf 8412724220483030745172) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 130857387475110)) (node (node (lf 3288473613) (lf 1035927978913873974) (lf 3288473613) (lf 3288473613)) (node (lf 92919941079177) (lf 9150422824656682041388) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695947) (lf 792710508083281932) (lf 1695947) (lf 1695947)) (lf 202317723713640)) (node (node (lf 118209782210711) (lf 8043591147639215128600) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452267) (lf 8265105214304626065460) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 7969849200743446724620) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 88521223348365) (lf 6715389547731715719196) (lf 88521223348365) (lf 88521223348365)) (node (lf 991273) (lf 9150566945342316298294) (lf 991273) (lf 991273)) (node (lf 6510338079) (lf 7969849215037097885734) (lf 6510338079) (lf 6510338079)) (lf 3522875))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692565637) (lf 8264979106917989695528) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564253833) (lf 8634058128869695373398) (lf 14564253833) (lf 14564253833)) (lf 1925227)) (node (node (lf 5570207763) (lf 1035951068658057312) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 8634040091381441675308) (lf 102815948431523) (lf 102815948431523)) (node (lf 1974477) (lf 5903633718300100444168) (lf 1974477) (lf 1974477)) (lf 974931)) (node (node (lf 5972893717) (lf 8855256894083166552088) (lf 5972893717) (lf 5972893717)) (node (lf 132503030833321) (lf 9150593965840568942644) (lf 132503030833321) (lf 132503030833321)) (node (lf 136904298930391) (lf 8191210134026410508308) (lf 136904298930391) (lf 136904298930391)) (lf 3227927)) (node (node (lf 4228112407) (lf 6863008536317934354460) (lf 4228112407) (lf 4228112407)) (node (lf 516155) (lf 8265060181606887161914) (lf 516155) (lf 516155)) (node (lf 1008928926440472734) (lf 972874283515314224) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 8412679153700431380508) (lf 88521357631641) (lf 88521357631641)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 1071964470836527172) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552835717) (lf 1035911484024225803) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617059360931) (lf 8486529186987256873000) (lf 100617059360931) (lf 100617059360931)) (node (lf 129207314768067) (lf 9150593986731289870426) (lf 129207314768067) (lf 129207314768067)) (lf 16175177933)) (node (node (lf 99516339658901) (lf 8855139800492854706200) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390292645) (lf 8633895980591412068404) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623812) (lf 5903624713299868942348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121032793)) (node (node (lf 50031738724379) (lf 8634040080386325397528) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557072917) (lf 7822338321638029361206) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275530) (lf 7010483408616565243930) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 11208532131) (lf 6715389554328785485864) (lf 11208532131) (lf 11208532131)) (node (lf 13758931077) (lf 9150639015030982262860) (lf 13758931077) (lf 13758931077)) (lf 1892455)) (node (node (lf 1433745) (lf 963869285364187188) (lf 1433745) (lf 1433745)) (node (lf 7046766631) (lf 8855247897879028072492) (lf 7046766631) (lf 7046766631)) (node (lf 13758931085) (lf 8634112179761805312100) (lf 13758931085) (lf 13758931085)) (lf 132507192090799)) (node (node (lf 47832447000599) (lf 6641602569237720039448) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 8633995059783214399540) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 6493974566855176880140) (lf 52232641372183) (lf 52232641372183)) (lf 210014103650366)) (node (node (lf 18143888236565) (lf 8855473066865280729112) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691421737) (lf 9150539923744552026166) (lf 3691421737) (lf 3691421737)) (node (lf 15101305045) (lf 7969759141945038684196) (lf 15101305045) (lf 15101305045)) (lf 3375413))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 125905424130211) (lf 9150395800859894513704) (lf 125905424130211) (lf 125905424130211)) (node (lf 15503777987) (lf 9150593983432754987092) (lf 15503777987) (lf 15503777987)) (lf 57731273498665)) (node (node (lf 9731940489) (lf 1035940071326973963) (lf 9731940489) (lf 9731940489)) (node (lf 96768366002340) (lf 8486421102795223040044) (lf 96768366002340) (lf 96768366002340)) (node (lf 13893198023) (lf 855771897982861344) (lf 13893198023) (lf 13893198023)) (lf 16175194349)) (node (node (lf 7896026205551489900678) (lf 8633886957998994522136) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8781505959783715651750) (lf 8855401024664405458996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769431) (lf 8191327223218675843084) (lf 66526963769431) (lf 66526963769431)) (lf 3260681)) (node (node (lf 990879889489084564) (lf 8633850931400998748188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638576050203) (lf 8855446061760190873654) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376054815) (lf 8191327237512327004198) (lf 6376054815) (lf 6376054815)) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 3441021) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 7896161319033439420456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1777801) (lf 8486511197877514797142) (lf 1777801) (lf 1777801)) (lf 1630363545429098538)) (node (node (lf 1220755) (lf 1117018060974129252) (lf 1220755) (lf 1220755)) (node (lf 129205167055019) (lf 9150566939844758159404) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174915729) (lf 675614717875765256) (lf 16174915729) (lf 16174915729)) (lf 958565)) (node (node (lf 5972893705) (lf 8264979098121896673304) (lf 5972893705) (lf 5972893705)) (node (lf 1080961229026328744) (lf 9150611980239078457396) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136903762043033) (lf 7010483406417541988374) (lf 136903762043033) (lf 136903762043033)) (lf 3162395)) (node (node (lf 10805829783) (lf 8043600157037493141532) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309471) (lf 8855392020763685584954) (lf 105015911309471) (lf 105015911309471)) (node (lf 193520556818520) (lf 8191237178713918963774) (lf 193520556818520) (lf 193520556818520)) (lf 3391829))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 8855256896282189807644) (lf 14966579355) (lf 14966579355)) (node (lf 105015575691422) (lf 8634085135074296856634) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321433) (lf 8191246185913173721150) (lf 15101321433) (lf 15101321433))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 56628540153895) (lf 8043744278822639026216) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 8855464093750886432854) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411765419)) (node (node (lf 29139004497941) (lf 1117021359509012586) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944578930204834) (lf 9150620983040286703660) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5839167571) (lf 747672311913824264) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 119307817394327) (lf 9150503878454858579992) (lf 119307817394327) (lf 119307817394327)) (node (lf 1499317) (lf 9150639001836842729524) (lf 1499317) (lf 1499317)) (node (lf 14564368537) (lf 7969741119849947774998) (lf 14564368537) (lf 14564368537)) (lf 3391773))) (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 123705863938193) (lf 8486511165991677591580) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 8855419052257054507084) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 999917871512141912) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828892453732493) (lf 1035913683047514123) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8486322021408760414342) (lf 9150638995239772962856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 9150621008329054142554) (lf 1679437) (lf 1679437)) (lf 8855504637150434525356)) (node (node (lf 99516339626117) (lf 6862945483724127797272) (lf 99516339626117) (lf 99516339626117)) (node (lf 130304007577765) (lf 8412553066105004310580) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 7010429357724455305228) (lf 119311307415701) (lf 119311307415701)) (lf 2040024)) (node (node (lf 102814874558611) (lf 8855419023669752184856) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309031) (lf 8486421108292781178934) (lf 4228309031) (lf 4228309031)) (node (lf 121510733373595) (lf 8781559990880253329434) (lf 121510733373595) (lf 121510733373595)) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3457387) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 6715425583125804515368) (lf 1400995) (lf 1400995)) (node (lf 125907840311429) (lf 8634040113371674230868) (lf 125907840311429) (lf 125907840311429)) (lf 61029808136231)) (node (node (lf 1433759) (lf 1116991671687872519) (lf 1433759) (lf 1433759)) (node (lf 7046766629) (lf 8043600165833586163756) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 9150666049822886068324) (lf 1695823) (lf 1695823)) (lf 1080995317913796782)) (node (node (lf 84023517546408279781031942) (lf 8264916047727113371672) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 8265096207105371308084) (lf 7449600047) (lf 7449600047)) (node (lf 122609976533143) (lf 7969759128750899150860) (lf 122609976533143) (lf 122609976533143)) (lf 3162371)) (node (node (lf 1279039888305635348) (lf 6715371533333206204444) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 991287) (lf 8634040096878999814198) (lf 991287) (lf 991287)) (node (lf 14832738461) (lf 7231979450987862016036) (lf 14832738461) (lf 14832738461)) (lf 3178809))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119098552453) (lf 8043600163634562908200) (lf 95119098552453) (lf 95119098552453)) (node (lf 127008023044291) (lf 8855473099850629562452) (lf 127008023044291) (lf 127008023044291)) (lf 62129454227497)) (node (node (lf 11879456905) (lf 1117009264881107028) (lf 11879456905) (lf 11879456905)) (node (lf 1400875) (lf 8486457131592242069548) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 999910175803162698) (lf 16040845519) (lf 16040845519)) (lf 16175177905)) (node (node (lf 2214797335) (lf 7822239225953552613400) (lf 2214797335) (lf 2214797335)) (node (lf 7583703085) (lf 8634058110177997701172) (lf 7583703085) (lf 7583703085)) (node (lf 66526426865689) (lf 7969669061156398088212) (lf 66526426865689) (lf 66526426865689)) (lf 3162383)) (node (node (lf 2214846491) (lf 7896017197248293535772) (lf 2214846491) (lf 2214846491)) (node (lf 12819325099) (lf 9150611981338590085174) (lf 12819325099) (lf 12819325099)) (node (lf 123710025162911) (lf 7305766430581369323562) (lf 123710025162911) (lf 123710025162911)) (lf 3260743)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 8486421093999130017820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228259873) (lf 8855473085556978401338) (lf 4228259873) (lf 4228259873)) (node (lf 15101305049) (lf 8191327250706466537534) (lf 15101305049) (lf 15101305049))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952419553286) (lf 9150548923247225389096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509478091) (lf 8855491115348650704982) (lf 129206509478091) (lf 129206509478091)) (lf 129758144315562)) (node (node (lf 86321931657363) (lf 6641530511643681980440) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941055131661) (lf 7527091336166825705524) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 8191210127429340741640) (lf 5839151123) (lf 5839151123)) (lf 974903)) (node (node (lf 720660063086346376) (lf 8486457120597125791768) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1532087) (lf 7896044233139708969014) (lf 1532087) (lf 1532087)) (node (lf 136904298930329) (lf 7453340372176197894166) (lf 136904298930329) (lf 136904298930329)) (lf 3522845))) (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (node (lf 1008894837821505680) (lf 8634103132980131954716) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295802051) (lf 9150593979034708475980) (lf 14295802051) (lf 14295802051)) (lf 13134604255219358924836)) (node (node (lf 647185) (lf 1116985074618007559) (lf 647185) (lf 647185)) (node (lf 2751782949) (lf 7822230229749414133804) (lf 2751782949) (lf 2751782949)) (node (lf 1495237412451287052) (lf 8634103170363527299168) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7584211047)) (node (node (lf 6641530511650192507012) (lf 8043537104443686584344) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1062944631225090188) (lf 9150422829054728552500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118761551593620) (lf 7969660049559096819724) (lf 118761551593620) (lf 118761551593620)) (lf 2105565)) (node (node (lf 120409073901723) (lf 8634085116382599184408) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 7896161326730020814902) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 7969786161343779700768) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375405))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 7896017203845363302440) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 8486484175180238897236) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15973802182)) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 57727649128457) (lf 8633895976193365557292) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 693631316280950796) (lf 6375989319) (lf 6375989319)) (lf 1076488969238724782)) (node (node (lf 118208171548823) (lf 7527082313574408159256) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 8855392017465150701620) (lf 16040468655) (lf 16040468655)) (node (lf 118761685827734) (lf 7231979437793722482700) (lf 118761685827734) (lf 118761685827734)) (lf 3326211)) (node (node (lf 88521223397525) (lf 8855193845887406506012) (lf 88521223397525) (lf 88521223397525)) (node (lf 991285) (lf 8412697182392592056374) (lf 991285) (lf 991285)) (node (lf 6510338139) (lf 8781505953182282924068) (lf 6510338139) (lf 6510338139)) (lf 3440955))) (node (node (node (lf 92919001325701) (lf 3473785) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905424130181) (lf 8633895973994342301736) (lf 125905424130181) (lf 125905424130181)) (node (lf 13356277897) (lf 9150666041026793046100) (lf 13356277897) (lf 13356277897)) (lf 13282196222757368004648)) (node (node (lf 1450129) (lf 1035945568885194763) (lf 1450129) (lf 1450129)) (node (lf 90068884532267569981440010) (lf 8043744281021662281772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1843407) (lf 5903624711100845686792) (lf 1843407) (lf 1843407)) (lf 958563)) (node (node (lf 5972893719) (lf 8412535036313332006936) (lf 5972893719) (lf 5972893719)) (node (lf 132503030849709) (lf 8486511179185817124916) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043093) (lf 7010483405318030360596) (lf 136903762043093) (lf 136903762043093)) (lf 3293455)) (node (node (lf 2080595991) (lf 8633886960198017777692) (lf 2080595991) (lf 2080595991)) (node (lf 104466155389082) (lf 8855491097756464660534) (lf 104466155389082) (lf 104466155389082)) (node (lf 8265145767599913156766) (lf 1071950177185366058) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375437)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 6509830173) (lf 8486457122796149047324) (lf 6509830173) (lf 6509830173)) (node (lf 4765294659) (lf 8486457149184428113996) (lf 4765294659) (lf 4765294659)) (node (lf 17248821409) (lf 8781650082664010203198) (lf 17248821409) (lf 17248821409))) (node (node (lf 112710479126669) (lf 819738704125280280) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617059377319) (lf 9150566937645734903848) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410416439491) (lf 8486511200076538052698) (lf 120410416439491) (lf 120410416439491)) (lf 15906726093)) (node (node (lf 117108525670547) (lf 8412417942723020161048) (lf 117108525670547) (lf 117108525670547)) (node (lf 1351106279510458380) (lf 8264961099116549947444) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 48933972369429) (lf 8191327221019652587528) (lf 48933972369429) (lf 48933972369429)) (lf 2039929)) (node (node (lf 972865490711117960) (lf 8265105198911463276568) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1532051) (lf 8633913996089433210934) (lf 1532051) (lf 1532051)) (node (lf 52232909905995) (lf 8781505945485701529622) (lf 52232909905995) (lf 52232909905995)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3408231) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 9150620974244193681436) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 9150611993433217990732) (lf 125908377182403) (lf 125908377182403)) (lf 15369535652)) (node (node (lf 81605370723245044590002182) (lf 1116987273641295879) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26940786663433) (lf 8412526040109193527340) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 9150621011627589025888) (lf 13758980237) (lf 13758980237)) (lf 110620845065368920025317422)) (node (node (lf 7822230220957683957892) (lf 8633832914803465977880) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 8265060178308352278580) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 6272586616372495335436) (lf 52232775721031) (lf 52232775721031)) (lf 210014640652382)) (node (node (lf 981886983818403986) (lf 8634103130781108699160) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642742935) (lf 8486457137089800208438) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853205) (lf 8191327234213792120864) (lf 14832853205) (lf 14832853205)) (lf 3178801))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 88255274378863047984037892) (lf 8486313014205142695976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 8486511196778003169364) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 130857387475110)) (node (node (lf 2214731785) (lf 1035927976698888203) (lf 2214731785) (lf 2214731785)) (node (lf 97318121824393) (lf 7896125292435443646508) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695943) (lf 855760902866583564) (lf 1695943) (lf 1695943)) (lf 1657386792662138928)) (node (node (lf 6715326495144419672198) (lf 8264952076524132401176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819226791) (lf 8412679166894570913844) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348821) (lf 8191210129628363997196) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 121506840682645) (lf 7527046286976412385308) (lf 121506840682645) (lf 121506840682645)) (node (lf 991257) (lf 8412724203990356328502) (lf 991257) (lf 991257)) (node (lf 6376087639) (lf 8781505954281794551846) (lf 6376087639) (lf 6376087639)) (lf 3350935))) (node (node (node (lf 10268844169) (lf 3375485) (lf 10268844169) (lf 10268844169)) (node (lf 125906229436549) (lf 8855274917277769089064) (lf 125906229436549) (lf 125906229436549)) (node (lf 1777861) (lf 8855419057754612645974) (lf 1777861) (lf 1777861)) (lf 61030076801099)) (node (node (lf 1812127763) (lf 1035951066443415563) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 9150548925446248644652) (lf 129204227498147) (lf 129204227498147)) (node (lf 1679505) (lf 7010438362724686807048) (lf 1679505) (lf 1679505)) (lf 811091)) (node (node (lf 2214797321) (lf 9150404799263056248856) (lf 2214797321) (lf 2214797321)) (node (lf 132503030833297) (lf 8486529193584326639668) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622509721) (lf 8781505944386189901844) (lf 123709622509721) (lf 123709622509721)) (lf 3277079)) (node (node (lf 6375596055) (lf 7527091322972686172188) (lf 6375596055) (lf 6375596055)) (node (lf 516151) (lf 9150503897146556252218) (lf 516151) (lf 516151)) (node (lf 1004422578034032798) (lf 8781650074967428808752) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3227987)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 8634040082585348653084) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 8265105227498765598796) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 8191327255104513048646) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 1116976279532273688) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005875298467) (lf 8855464068462118993960) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300482) (lf 8634103167064992415834) (lf 981897982156300482) (lf 981897982156300482)) (lf 16175177901)) (node (node (lf 117108525703317) (lf 9150287705672744402968) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390292621) (lf 8855256909476329340980) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 6051198665889813790732) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13872496543863466164312)) (node (node (lf 85231410240267290920763402) (lf 8855401009271242670104) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1387172460461588500) (lf 7896125297933001785398) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224275482) (lf 7453250302382673575962) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 8264916056523206393896) (lf 11476967587) (lf 11476967587)) (node (lf 15369674949) (lf 9150666036628746534988) (lf 15369674949) (lf 15369674949)) (lf 61029942616135)) (node (node (lf 1695889) (lf 1008905281637974068) (lf 1695889) (lf 1695889)) (node (lf 57727112241161) (lf 9150395803058917769260) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738445) (lf 8855473108646722584676) (lf 14832738445) (lf 14832738445)) (lf 132507192058031)) (node (node (lf 84022336846697872777953286) (lf 6715389545532692463640) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243499) (lf 8855355988668131672116) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 7010483400919983849484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17249018097)) (node (node (lf 18143888236557) (lf 9150620972045170425880) (lf 18143888236557) (lf 18143888236557)) (node (lf 3691421721) (lf 8043744286519220420662) (lf 3691421721) (lf 3691421721)) (node (lf 15101305037) (lf 8191120070829955956772) (lf 15101305037) (lf 15101305037)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 6863008542915004121128) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430101703) (lf 8486529211176512684116) (lf 14430101703) (lf 14430101703)) (lf 66528037642343)) (node (node (lf 10805715085) (lf 963886877550231636) (lf 10805715085) (lf 10805715085)) (node (lf 792726454291169416) (lf 8633995055385167888428) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14966972619) (lf 855777395541000234) (lf 14966972619) (lf 14966972619)) (lf 132507192107185)) (node (node (lf 7896026205551422750854) (lf 8855247886883911794712) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1450033) (lf 9150548929844295155764) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 972854492306014220) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 990879889489084556) (lf 9150359765465805717532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 172627486793770) (lf 9150593966940080570422) (lf 172627486793770) (lf 172627486793770)) (node (lf 123710025195735) (lf 999890383721447462) (lf 123710025195735) (lf 123710025195735)) (lf 3195205))) (node (node (node (lf 106507) (lf 3473789) (lf 106507) (lf 106507)) (node (lf 8412526037914533249156) (lf 8043735271623384268840) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118760544960648) (lf 8634085150467459645526) (lf 118760544960648) (lf 118760544960648)) (lf 1630363545428901930)) (node (node (lf 10403111059) (lf 1053968763756265483) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 9150593961442522431532) (lf 129205167022243) (lf 129205167022243)) (node (lf 1974497) (lf 7010483398720960593928) (lf 1974497) (lf 1974497)) (lf 958549)) (node (node (lf 88520954929301) (lf 8486340027006813945880) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 8634112153373526245428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101272277) (lf 7969714098252183502870) (lf 15101272277) (lf 15101272277)) (lf 3195163)) (node (node (lf 12819112095) (lf 8264961085922410414108) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 9150539925943575281722) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457315872) (lf 882809987549134910) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p37508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15476242238b8a088a787c05f1e1d01f602d807c9cf3012c73c42a380be0a8a155c05f05550a9e02f82a6854b017c15242a980be0aa20abc05d02ad057602e815c82bf01740af415b80ba056a0acc05d02b138ce02f8e329ef30d6c77d484f83fa01740bf884e9eef1d1439947b190b61ec27bac05d03fa06140ab4f738af21c82790c1f100ae0ebc79045d98bae17647794f718c1208b2234c06108d13ca615b8f289edf16c42f94f2981b23ca27b6c3ab0f453dae2e88aee9cf7010473d477d90e61df27b4c47d03213d9e013844a9ecb03ec0154f6395660f3c57e4f6183fa03327afc14f0a9d3d76231854e9eb72f4c1e38caa8edb1c3c725459b8b36392a05bc76d016d2e561fa8b949eb303bc7abc4d701993d560778f5389b203327a8c3f713e91dd627280cc8ed7039c066476780a602dc02987670ed621cc43287570eea019409f82ad074a0a8a7a7c7e10ead3d3607180a69d9f3b3c05b4eb1867a3ac27a5c0ef1e8d3d263f187ed90ea1fb27a3c34901993d1602980b70ece21cc3ab8069000a0a0a7a1c37701993d0602480a29e7f03bc79d4ed1816e3b440a04f3d876e102279dc05f0696033279ac1f101023cd279cc04701513cde1d787a29e6b03dc1d78ef29e6713dc0664f3189aa1292797c35506111dc63b880b69e5b014c0b281408e97014c3a54f2b8ece02da036c05300d90a0e141828a9e5305ac3d1485f90f6217c37c4f2787ea297a5c7c3f7171d3c960b280d7056e0cdc3d14edb8c7a1b3a033c05300cd3af6029803500cd1e8e0298edb10361e8c144800f000a3af276dc0530ebe1de476d4ecf9d9e0a3a3d6c81b0f591fae3eb87ea8ed31da405b4f23809608f413c47658eb61d92790c0f7027d0bae1ee82ea9e3f14342e6859e9d57017c7554f1d840a3afa78dc08305d53c661a5837a9e2f0cc4197834906113c5644487cd90f61f32789c5550c313ba607083251dd13c46121835106113c3e1a582a29e1b1cac434887b10f13c2e23185528ea71d4c4014eab86963aaa784c889102321ec4084f079da61eaa435c86d10d51dbe3b780b69e0b2034412888e8ffb21ec3fe4f038e1a174439d4f0181f606e277fc3fb07c13bf625e80a4910b221c4428e9a80fb03940c2807c9df7136c0664ef989ce17ca3cdc0dd0f351e9e43987a69def181c2a74ef58476191c148479f90ca1e7a3adc8650eb53bce02a80b71da2051a3e5c8870f951ee6076861504611ea63d487b906d51d8e43a87628f6f1edc1b54e4b8df21cac725885c9de33bb439d4eef8df63a6c776c72b1c962212775ce3910513ba602380a09dcf096416e4ee590ea1ea2767cecf0f3d3b7e02b8ede9d970124052479b807a02823a6c03d007e07823a4c79b0f461d243a687570fd23b2a3f2c76b016d1d2e05b87670ed61d243a587570fca3b2e76580689dc721943f24ee18f46206c3f44edf84760a2a76ec41b0a7a115a76dc065000604fa3dcc8750f713b660ff84049daf13540664ed59da202da766cecd016d3b4e43287749da31dd4767c8650ed53b363b68e6f027d3b2e00384508ee721cc3b94ec980aa00cc06b81651d5b019405b8ead0ead3b1e10284049d733ae43cd4ec583de04fa761c8730f353b0602d807c8eff21d43bf4ea981763aa23f0c8730fc13afe1a684048f231e4410d484f81f2055a3bbc777109e1e8275ec13f00ca3aee3b98eb990e61d5a75bc74d0f453ad630e867b0eab21043aa88769d672224421c87b10850a0e3d180b70e9a1dba13dc27b00360a0a758c23b05113abe07f81b88f6f02dc3db8ead90e61d9a755c23d0545216636b87518ea22162754c0bd08093a9e38187391c7738ec38f4403803a00a413c44018806031c2004ea588723a8e2e1852a8e4b15bc39247538ea621c2750c07b05c53a7e10a85fe90ef21dc3954e9d833a071a74dc7030e753a662bc87269d1b1cac3008e8d10f13a5e39f87209d2b0f3c55b4e93848200aa748c04704f93a3e387873a9d1b21ec40f42238446047c0ee4e8b8ae235ee2e2811f0a591efe3958d7b0f7d218643086f88f131e243ffc86d0ffd203e443880e9d131fec403c887100d3a1e1f7839506053a1643687be9d071c542af813d0a813a061a983009cff0d441814e7d8c661cc42954e7b80b6039c16c807c9cf30e8407e812e8c2f108430b4e7789ba10842524c3981f204ba618cc31186b30d432c8665187530d661f865b187130c661b8c350cbe30c273ac7410e5139ce05d80bf0be539c63f38e6f909e1dda736c0c5005539ae37e862f1cd31cac4168d7b90da21f26bcc4e7019935a66bd8d690a7635e2733c5cf0c0108ce05c80c1045d08b611980bb045939962c587289cc70e0c730c0c7045d397e07583809cbb0d3c366461789ba127a308c6170c221cca72cc26d0c75152e235854a8be3107c72c45ed8be203242f64e5b89b217ca72cc4b31caf135424f4e5584ee098c0154e538b8e1cca728c4831c9f1674726c72b101e392e44388769c93090c1804e47890619fa722c869105721ec4154e43862a390639587b110b621fa2dfc5bf0e6538fe24185a29c7b13bc28080cc9c77219c71cc887110938de71b8c5b0ab2320271bc55d0ac6312271ac3f307bd38ce1218351055538c62e6850d0b3938be1e383d514d215745324e2d878e0f545384e2b86ce0c5238fc6fb0e3d) (ReplayFast.packedGroup 6 0x21744208680838b071447981050df60204042807f10ee21e4407878d1fe6072c81188e4838b071447b81050df621e43c685b50df6020403f887703961f2c453901f11b640b40d58eef0b9616b281bc51f206b200c43c503391fe40c6356867ea05b0e3c1fb88d6a03f0204041901587ea0f8a0e2c1c5103e210e37d8846838b04140e288e50ac6407c479808500fe020c2fe85cb202a21a43f887fd1086147c37b84ad0d02237447f90278b7212542d550198b7640a280ac1c511ca158c2fe85d111de172c082901f11e61c0c38f902d113a409c28f85230dee1094818903311f640540909019118540ce3328427120213d446e5015a066044480a5033912600ac1208636a063109481885ab0e6216e446e84270c6623ea818c08500fe020c24e849111fe23742568681205f20d43f7502d87920f4446b83871185409e402878f038a23942b185fd0ba223bc2e58105010201fc80c88c3023a072c45350198782235c3c5c1510af615322fdc7fd0b43174440f85fc838b0414040808500fe071480c88a7042a227409288c303961e2c3c2878f0fe6203c413902d0aaa17ec2d09026a05b17f41e085cb0ba2235c477902b82a215c42a65029835616b20e2c105010201fc0e2808500fe1e2c3c787f3104e18147338555204f23cc2db8ea50a562374255c4250955409621f8e7c838b0714811d019114d40862e785a0a03f02040428ff30a12204c80ec7ff0a3d406e3c7872aa03304ac80a5017825214c280ac3cf1185404e10886049e8701fc041900e9e270dbc7a1422784223c4a10fc227043e0332808c8b5201f0d9c18b500d887e14aa805c46b0a5540263e58784a00f0be43454ffb9ff6229a1f2c8770f960f92786cf0d0e3d40162c28e96a0071a5c35088ff1ffe23ea800c08500fe12b27ffc08501063fd27fec12b07453fee040807f1ff3085c0e44ff7810a020c34d869311f623fc7fac61d0d013fce28485a29fe3015c3f48ee31d6e1f94005828a9fdf037c0664fed8b7216c27d8c0ed1f613fae20d8fe988a23d3c0344fe7840203b47a9486580aa14f44328e71028d3f9601a80d9059e01a27f1c5c103c53f8601e80a29fbf0d3c37284db0d913f762f485aa9fb7080c07f81b29fb31a942624fd7875204fa7eac103071206ca7e9ce75045d3f460fa83af027d3f3e2da85df0b553f3634a868e8f530c3411c87a891070cf411d83dd075e220a7e5c5c50e653f261a683809f8f3ae41454f21875e3c843bb82889f8b00cc0354fc3909a204c2ce4f079e0e0bba441c88305dd3f063df839e9f7f017410480cc9ec33b0c7b04fbd8416055a7ddc34f07021a7437187329f731a5c3474f61874e3ac2374c05d1ec11b9e37486e70e653ede30d862c9f6b0d043f24fb38b2a06827d8c60b045d3ebe2e187329f5b0f740f8819e9f5710141c784069f530d341068f549af308346bc4fa781fa04c27d2c68f0d953e8e2b68ea49ef3105c22747938d7603323b1c0f902bd086e104805d1ef1024610d80910ec61e4a7d0c01308a13e7e1d2828e9f3b0cdc32086d30d6d35e61ad8d789f371a4c3474f9987563b127cbc5c30a5912fe07181d9097e028a7cac7cb10ed3e4e120827c88530a2c3ce87a50fbe1fac41f842908a6156433748258a7a051a3c8c8250f213e461ad86cc9f1f10742344f8d8a6a18f42344f8b84820a027c4ceb70ebe01b2441c8830f553e1e26b84689f0b1a641954f8381f2055a7c0c7db0e553dfe1ad87749efb10ec31947a9866a1ea41764f7b8d2e1cca7acce690c593bf60718efc9e6b1a641964f2d82e60192795c1f310493c960328ebb1d893bd61ad84068f3309543cc87aa9dbb3bb439b4ecf90f23b2641185fc9cc71fd443c48878c1608c2441c79f1d6122060b28ec490ff0a3c43ecee108a11d9e02f87668bb307e42ec428380ae0a0a43dc0571d9d1d2602c874890eb07a476442eb81060baa439c3431e6921b602c8ef490cb132c76e486381d6398a430c0611eb1216e0f48f2c90a707a4792406980a601a2032c05300c901ae029806a8c5b1bf4316419f8102067a144c05705110bb604182ec834302040d0445380b2114a228c05908a1023e03f808e889f0164227445780b2115a22ac05908a90a3602b828c8523015c148428b80ae0a2a147c057051d051e02a8146828301540a0414380aa050a0a2c055028904fe02a813e890f0214243409180fe02421cfc701073d148e37f85228a431bfc290451f8dfe147a177c08305dd122604284888a3b1bfc28e462f8dfa18ba314c6fd0c5118ae37e862a909b21b4430483990da20e2405c86d10151f1643687c4905b21b4416484790f6218a3f8c87b0fe11e1e43d87868a232194288479990ca1e62412c8731e551d1e43987468fbb21cc42647db8fba1f6a3eac7dd0fa91f0e3ee87c28f6b1f743da478f8fba1e3a411c8251045205e4128816901b20944064803904a200a3fac8250fe91e36412878c9083216c42347f390b61fca417c85b105d1fde44387f6906b221c42047d7910e20d23a7c7d70e9d21463eb8852907f1f5c41f481b9036214241ec81b10791f7e43a87de8f2f21d43cb472b91061caa43cc8810e55218e43c872a90bb21fc39547f990fa1caa37cc8630df11fde42e86f88a231fdc288474f8ff2144200ac74f00291d1e3a380149d63015c7584ec581ee)) (q (ReplayFast.packedGroup 6 0x34fe42e8d398ea21b620decd39037a35bc0e08d3e9a7334e46ce50878b9e167a842cda11b6206fc6aa5083844a077a3a9c7530a3d4206426888aa0ff1d4442e4f0da06a14726b5c6fb1e1934e66b581c31a7106f60de81bf1a4d41f61a88243054941ee75d813e9e3303ac1698f18a0f30d2c11e82d3054941de3599075908e222482e507385d221dc3e583dea0e3207c2ff506f81060cd43b7506d8992106c22b8f49091141ae0778504a0d3191c22a506781ee336a832c4a1094a418e2dc85aca0c30d0c0fc87e485630ac411b8254a0bf04841d1416d82da051282ec70b0e71412e07581ff019941160758201019937461a4831d1a1308fc1804d079a0e342415d8dd0a08303940208ec09a0f0b3415a82cb1a0d22164428866a067116c0154ff780ba3fda817c61d0c59404636b875110dd403e30d861f17c54006697816d1a313fee784859e9fef01842a84ff3809604d23b2c64d0555023e3b2808e9e87208c43c4ed586a60332768ce770c2e369e34b868a9aa703cc07b8d1a9a6f040c0dc4cdb80aa3b4266cc23906223c6a667c0bf017a1b2a482c33504720c34176490189a218fc22848ff840603fc0af48fb83d23b540a248f786960b5c1bf48f3902e223c40a88410d5a19ec477c6f30e6d0e1607080a486fb0e1405e837c91cb0ba43568dea91bb171c04f81e291b7236c46e8a5d0cce2df246ec66b0cca295246dcb8914b619a45bd48d79c721cda461c58f1ce922d61d48d86915b186c31548a78a0e155c28f489d8c961f5c41448498a0e2122449c5570ba23c0c448c5ff1097208c44748498aae3c0c28f87ff11151fbe1fb8e8e8fa316f439947b38b7a14aa3d7c73f0e4504e607d81b2826704e400c8132891b1ab439c41c5891a0714424448d891a07163fa808500fe071447b84f3095a23720e2c78d038a3fea255c43f0c65123643c848d0f6601fc04186fd0e0223ec4618635049209cc18c88b4891b40cc47d86fd10f1071624688f7038a24143a084ab0e4112363d788e50dfe0214040848d11e6393481047af810a020424688f3204220543f9880f095617143d7812b11861f3e38088768f5f021403f8533084a10e425788dc895712344798555038a24140408085095623dc2c785750b02227447788e50e1a141c2eb8ff31026205c405888f0a821cec09e83f511ae0e3c46d44ab8aaa07144828081010a173c8108811103e17fc10c85911139123625588fb0dfa0204041848d07ca236a246c7af120212ac47d86fd00fe020c42e848d0f624042255c7d10f5e240403f8083095622d41b383170f661fd4800863308762372255c5bb0fa21ccc25581050f9e123446d47cf838a24143a088f70102020c1fa83e30f9e1f543ff88911e0623bc3f785550ade18cc47284250a451fbe0e28727120912360e289050b761f44399874111ee12ac246808100fe06ac66781ab038a24142dd87d10e661d0447b87af120212ac040808500fe020c2468d3705f2217447f884120611f463d7890100fe020c3e888fb0d4640cc45a884b0f6a403a3e8c7af1202021404187d10d321a9447f902f11b91f4637e8e41116a1ebc7a189008f5f12ac2dd88a6895716ec0e289050956240439f87330d363fdc47d884119b512ae2dd88930102021403f808309561ccc3d78cd9116a07840f181a5035606a410888db07ea0f8c3e887cd10821f64818841311fe0d7c1b48331065a22b4133824105e600ac202849d1aa512ae3f79041200223ec46e86fd0955367e37f885c8fdf1fbc3f98835206623ec66dc6fd10b933662dd81c5120a020404280830e8223dc3d788b5013e237480087ef0f9620d481888ff19b206ac80a88da8f5f0714482874111ee01fc0418367062e1ebc3da880f0e561bf437f88fb208a2392246c5bb0102021404181d119b223fc453890120621ab442488410fea400446e8d9f091a1b1466d885c9b3f367c6d383550d8d229e0e28905010a01fc39f87330d3e1a6c7fb869d116a23ec425884911ba1e3c3da87f5114e412a66cc1c5120a336439f904f8d261cca66cccd9092a16c266cc5f90102021403f88dd095a1fd443c8cd909aa40ee0718504908b20b4422502d8e7e1cca453c105010201fc04181cb0632229c129812b1185400e42e87510db5210e07180a489571d5480141c5a05a071482788e51086155482a88f3010202142e185bd11ba23dc81088150fe612aa816c1c5209e239442185550a59210e4218869207623ec381871f0cca240481684ff11ed40b681d88fb108621a4381871f0cd222b482788e5103e07141eb889d0b0e40b4108905511e6416e2e785fea0ab16dc296504fa0aa2374827903b11f6210c43487030e3e199427a8900a09f415446e904f11fe1bec04080850ac6156447b88ef20ae23cc82cce4d1fe5415e24a8fcea0ab40ec47d86fb010a01fc21390539cc612ba828c5d11e0610342ff44ab810a01fc255852ea09f40ec47d8fff10821bec42e504d8ffa20ac31486f70a39412e4728427095d412628387fd0a3940ce04280830d361a548198900a08f06ac0f050458102021481088f30b6e10fc298504390ee20d433f5041810a020c350869b0d2a237448088ff205f40048179030a07f10fc297503b838a0f541e788ad2076230a81ec43f0a6540ee13683a2a0731d0c399502d838a408e03d8196a03f) (q (ReplayFast.packedGroup 6 0x46b658f83c7171146ae2ae8988a353085c0e351a785e206bc0664f159e2a1ce28d2cb49169a468e37e919ea34325841e3894aa33f187480f519d879e28ca8cdc3cf147146661e788fc9b831bfc0868dc0a32f0d543655195842e45a28c9c5630aae2d7a8c8c8c9078e22ea898c3d514b13db62b1856512c13a263838e88913b138489840d38cb2227201bc0d3006d192638586489a930aec7b64d439a92350a830c05720c121960fb88649e430d0c7904f29866e3ca22a1c7070a85359e34c8d66a21f0d2c88750df8d5a437a87ac1f321e943be1eb90eea1af16e486b42b180660ac2834c4d120d1412e1a6904a9faf07d47eb42eb867e0baa436c34110d940a62db9028a25f081c8974f3d84123cf247bc0e711ed463e32c88ac8ecb0d643b2518d841a3bd27d8c2011f61462e34d86349ccb1d0473251898d2a1a222bac7410ae912fe02284be9c930d44724516fa2de45fc0525187808e0a028c2c4a12307107c2985181894612840149029060d45fe00d801d22fb0c0c06584a0a2f7191c3a451798dee168a8bbc01d22eb135425051738e6240a28b8d171014a02a405f9029094545c60228530a2df02f405f8303005212828b6c4e706aa03328b5c61f203d45a6395878f0391459e25687f322cb1c0442e516384a60c628b0c85d22bf1fcc256515d9c820c5a8adce410631425e0859096a13b094484e45818b021c828acc70d0e6d455e2b6852aa2ab15fc3d951538dfa21da8a8c72d0e45453e2c2852aa29b15ec2a8514b86960aa28a4c23d054d3cb634a863491ab0eac46a4e2982ca38a2018c3ab02d60aec07980311e5a04fc05880ab051e3ae40324f2d80620aec3bc8e6f1d6e1d7414780ad1e593aae1698eaa9bb7105c229476382ba1d8c0cb47499bb61d228a3c16b00d5451611b82af0511450e10685f2a1e308ec8785141809604da744c5070a861564744513f87ae0f3c4a6513d884e40ba2a1c5590a0e150a676c5bd0a5905d60ba8ceca27703841928380a2730b640738382a26f31a42138c3a811f00bc0474fe1816a02cc14487770289276e06e8fe093b3275c4ed842713b109f611f827ca26b081c09c4e3b8e0638ec39b51338ac635aa898c68720c939fe1218e7e811f03440478064a25f137c2d485f286f71a5c2498688845703ac115823106f60e0c2e0912d8e864462363c23d05551b1636280cb0d8d359e17c832a913b186c45686af113933ce679816b1acd23862ad855f0ac2317246fd12d11c2157446f512d8ac6156447551038c8e440a895c5c703c544a62e185308c0b142428e40918ffa207c3024037806e02427a1cf430c09449e30385950bdd184e35c86548c1f183c3098732a24b07dc891c53d028102460e18090a2430ebc429511f85d238d2324c6af0c91447635783f720b9446e11d82829dbf0cf476f51198d3e1cca771c7e71dc639bc3f280090281419e10b88a89fd3186c3144e2986863cda712c7030e6d388e24a86889bc30fd474d44878836121a6efc1ef20cd23d606080b902c208c447a4ddb802600147f44d818422063a6b1c69b0c6523d602e805b11e9345e283851c9a2b0314060806100ba153c2fa4cfb80c2017402d8d1719f614ec68a46038c061c9a67ac16f19e923d647188f502e233be0b38cec91eb0174471805b11db33d40b18cee91c705dc0b9816b1ac5180e3d79119018203142bc85f50b0a155402e805b1bb6445c88888d511ea238c4768d810a0e08443014ddb818a030c030805f0c7a1b347118ddf1bb618fc6f04e239c52388c3208e249c5319143238e28a233164488b8897113615541fb8e8f1d933b2444751178186030402f805d077220761c784048c07180c40e8e82a22b16ec39951138d4618ea888c06100be194a40ec8071039443e16b8ec100360a8a886c6870c9d442e19b82829edb05ac7b647498e920a2a884c38f0611441e2dd81e2a20b08dc881c3450515440609a812f21ff171429550fd923e0f3c48750fb8d82193a79ec3571e791b3e05f80bd0d9d43e620f849ea1ef091415150f58b320682879c1ef01ee051a878c33d052143be1e983cd14b943b61eb89748fa71f4c40b859e902b210440a50eb92e2196c4b750e98e0a1c7a7c3cf8708fd439e2c28ea4a1cb187431450e383fe3b5286fc5cf21be1bdc37a90e18cf63acc39b50df8b9e23cc86750dd8e061c7a86dc6f70a3218b286cc73103be077402280a4a1af125426250d58fea20c2869c08d21a321743f984b0a19f173c2ce4e639cc612a2866c6ab0c3e19ea865c6a5013e0cb2864c431088600aa7b3c0191ecd431e2c19054a18b0d7c36b50c3905a215a7e3cfc700d1430603d82e4a17f187c72550bd8dfe0fec83950bb8c361bf47254d81827a36040bb8cfaa1733d0c2ff45758aea1c8285bc6f70746041429046f98df242d6401851ca1671a6c39950b18b963bba857c6a90d2142b62c3852ca1571aa439c50a980f615ec231847ea14f1ae437550a580f60652851c10503c142862de856b0a593706395878f03953526188830d1a91350e6a1830f1b81427e30e862aa13b199c315509b8906167284cc5090a3d425e283855b0a3d3a26744851ea12b1874174909389061a02848c85d0ea21b52847c85910b942362be8720a11721744178628a113210433e4feb89923faa3aac2e90eaa19f26ceceed0e71) (ReplayFast.packedGroup 6 0xe3c5f85131817a032c1b784a1065a00740514e45a4ea27ca4e2c9c509ea0e541cb9130938b19fc27a8481138a391465c83cf16e1391637f928f19663914617528f879e1bfc5b68e45166d271637f84f5090227149478cc5233a30f2947c5630dfe0f3c750cb7923820f1c94c865b163a0f5c1ba8b7f05363a844ae49c58dfe19fc27a9019090227149478a331c8a284a947c6ff042e4a3c395810d0fb61e3c8d481cd0332021c1f7832d07e24a82947c6ff16fa2d04722c87910ba109c3fa882f095e4a6c81749c58cfe13d480c8563251e0f3c4f589e30c3a109c7228669138a0dd4195832d04ce140c05152a186be104a722c6291c8a437294fc8030a454a76257929b84924a56043832ea37f41348df528f8ac61bfc8e2522796722cec3598eb4a35f0f3c8d7521987762eb2909c3c7161d47be1ba91d385ca471e4ed83308cff19fc17a84f52262009c8ba51a7879629ea8cdc1990b5944c631a863304ea107c73684a094970f545255071a19218ca62cc1b10b59287e2aa85590a92287a460cb7922d62dda33fc2e709ea4a44240867f1182316483891a3079e484c6364c59918219fc17384f5252240642408c592262466a8cec4271cc5466e909919a98b3230433f82e709ea4a4480c848118b244c62aa854898b3484c8e98701203e21e437b88030a3e043491348c18cfe0b9c27a92912032120446090712346286462391310aaa316474b8c6c98b3157427f8c58a2631c041e78c6d205a16d494a8c58a0e31c04630916b18be410c611c6a90c9d230633f82f505e213d480c8481118240b42da8c231857155474b4c238e020b9c8d391a31846287c8988a109847468c380810d233a308c8388c2aa34f469c6428caf145e41c610b85d1251a41c28d3c70105ce469c5128847143a174444487ef221228028d3c701021a4072460c67f0e020b9c27a9019090223048d1919b234e28e461e8c91021a109c2839218a34f13fc947519ba3461c048cd810d079e30f48cec427206b40d429148c18cfe0b9c80c8481238e1d0c2da85ad233a155430c80ed09aa23048d3519da3de04348ce51ef8e020f3c6448507206d471e8e982e7244e0f3c65991ef191119fe17384f52522406424091a50cfe40b42da9213238d4a5e2138d16a38f1bfc94b8b7113de471c5ad52978dfe467c5b68b570aae4a5a33fc67f23b71d0c2da8732a263141c2138f0c8cff120427a82e72516469437f92910cfe44c41eb895d236315ec2a45131a086407c8cf86a90c3e193c5bb467f89024064173928b234a0bd4178929d0e5e19fc884929a8cff120417391a525161bfc89886eb0d520e3c8d8867f0e06476a94ec4f50b5a135425080230a06469a94dd2390dfe4a3c94b529996f219a452c5297a33e27ac5b68b57252b085c949c5d121714a4621084dd094144c61ba9131233e47e2947c5630ab231fc8cf8c7aa51b1c04423528b96fa468c5c3528987760f3c5de528787762ef2942c3cb15354a0e1dd8a08a5030eec5ea527f94ba0f0c590527d8a1a392a93dc5cf07ee3bba93cc1fb03fe0fba93bc7030e16330293ac3cb13a149ce2e78ef0a4e31874937ce690c5549b610b8213135549ae10b8db6a4d314ac296841f022e00aa2cec5d70b39499e416902ea4cb1c342eb8ef0a30700ac0979182a4c70f344dd52618192101a92fc21712353d96295852d083e3d9292ec5d118e1496e1e38bd6a3a70f3c66251998df61bf45be48c1a4b623048e9919f2331496e37d8701119148fe06380c9247d49661e58aa8a4af009c00e8134a4ab0f545265253803a09fa928c3cd1381493e291851d073a436a926c151229948a65c4922916e9492e38783f70e7149261e38b10a48f0f1c58a524581da0874066524387ae2572157c2af0c9545e64018830902b0dd416e46f1a2f21bbc3788681102a168a8bcc877203e203c8bc5241883e18ca6b7c3491add48fe1848029094948565a29215169948f62bb8548a47709a431a523987ee2c7291bc3c7163548d61e38b16a4670f1c58f5231871e477a917c38f235d48b633286d6a03b407c80e87f8a4571384365501d8dee4072914d0df16d5489e380919f233948960cc91a8a4470434910c2170399487e80d81cca43b09a431d521b8a12486681a8520a42f1c2c3578736a42b2d3c86f8b46a42715e42a4521181de0e0a907c2171d1948361e583bb14e1482e2e785d11881482628490cea40f0e5c01552058bae31f2901ca5307aa2dd2900ccb90b9e32a28ffc217217147f61dd8bcaa3f70f2c1e78aa6a3f30f5452a43e58e020f928ddc667237547de8988b868ec71d8c0ca5191a3220f3c8fac3bb11b13e067c08412a3e70fd41ef4c0187ea30028f8c3f5181947be2ab810d042e024604888a6a3db3efc0c851eb847e18d28f4c6ad1d4d479e1dd8bdaa3cb17448f1c70d1de147861e783bb17cd477e1dd8bf0a3bb0f1c50051db9082223439c51d9878e2c628ebc44704ea18e28eac3cf198d474e1e78906a3a328ec0868c6ea39f1bec37f8b50a39b1abc82e48fb80aa23ea8e5c6451c7547262aa8726a38f085c2ab8f42a38b085c7a151c3879e31b28e0c847237f21a486e51bda03646a28ddc369200546e6434871e918323048cf88c4a36f0f1c4f051b58432243a6b7c3550dd535b66b6840b1add46ce2388654a3632e1c8d7c3c71639)))) (q (q (ReplayFast.packedGroup 6 0x120475a86a9233d283629e8d3093bb27744a18701044e022c2408a0d22d21a748a88c1c941b1a7c396872315d927761e7894293a720b44564943844e1a7c34e917301162abc59889e5011a1a6c5a486fd0d3a4074598458f81ce443a045c2270d3a4a4434d869f090245cc045858f145e27bc4ee8a0d1421163e34e869b0d3e1bfc2c792a7021a4aac0868ade8b1f1bfc61991691601022e240858f12862bd4113869b22e6274c045872d079e1c8c51949d39286274c2c7515f907a1fa24e9c08d13a5407624091609287022c113917312861a7439683cf0e46284a4a1c08b0b1e089c34e869b0e5a250c129810d15b31bfc7e04943879e48922c7d01d1286163a4ebd29f1061250e2408adc8b1f089c34f869d22e6022c398872d13ae043437f88790f1a16b40cc81c704222b641e782130c322b842c78942a03b089c34f808b0d361cb41e7919c8117022c11391730902457c57a869d25221a6c240901ca2bf1a7434d8b3913d6023434e869b1672274e240915f1b3d022e113869f0d3a45cc34d872d07b612044e98ab7155a022c3918abea34b174439b519f8d3a4a4432750d5879e282284bc56316dd3c362e88ef09b831bfc7864c5f8dfe317c43c4d6fa03246da66cc1510a99317e4019096844f13d41134c2b96b6305e3c5895c95cf1acc5c14a1f86f20dc406649e388c615224ecc2170426255a33fc4af21aa18b2113d019044e19fc4f289d922d628524ecc48114321c0442e88410f32285c9488cd88cff19fc11389d915d230640468b4d0902459a4ecd16b044e19fc24089d90e02120442e88410f32278c423888910f21fd450f8eb50d5235bc948864f182d287e9488c5f071e193c5078bb493c74a442408ae519b22b9a4eccaaf16622d2404686fd22c1089e80c92910cfe089c4f189d914222774506916b145d28361298427141a28e437f88790ff2200c416862d0dee30ac28e4a0d8dfe21e43fc8803105a18b437b8a1f0a3927668b5867f2032089c4ec86ff10ba21044238889252212045068af50f3228b41c7864f1402283e354924a941b217442092910902283475a87990d52193c50749d98dfe12044eb89d91cc5278e4e9916b13de12044f189eb15eb109c37f88790ff2467c3fa882d095e0c4489e4227a2d619fc1138dc1021a1bfc948848115be45a49568c3295bf1bfc56f8b01084e21e440185230a421554283854915e93706240916b254d089e8b5822695b721744208798844f089c33f810d0dfe120443c87f5079e2b6c6e0872f2349370656d86ff10f21fd408684811b8246966b786ff0e561f0c8d292258e4630da6e0c6ff0e561e3c08687430e7e16b40cc8dc1011a46a46174adb8dfe1cac3c7810d15b61cbc9124adb8dfe120456d8add233b1c8c5824add8dfe467256dc85d10824a442408adb1d6a1e64354864f15b948963a1873f0b5a489457f51c38ab2158c63d51a584a60e7a56cc21715b1089e113916ba48245d2821c3c715551e6630f86b30cf5089e113929109021e642d383ef07e20e3c37f9043233a4072821cb1920ee1c3c4238b77111242ac32747998f32120482186ff10f21fd48b5917d884e12a28b5c7af1681410e8168b7c8f334a4433f84810f3216d4821408b8dfe022c8cf504387b6410c8b5808b203945ae37f916b16d91e6633f8798a03b1bfc9138cd998463ad23ccc48120860f6c80e917d0117109c30e86ff10f21fe475a87f5105a0d04257913d0c520234045823919b219a43cc517da03a120494886ff244e3ad4354917d0caa1bac26a80ef1e7646060d785aca2fb1bfc3a18b3722d7158c8e2501d8dfe120480e5169811a4582821c6ff233e407643c8b39156e1fd46b7c08d0959089e33f917d22d2089c821916b1ade28642dd902d238535be1e787011cfe0b9c94884811ade40728b5c67f13ca16ec26a9180a087089c33f917d22d20b9c8d2870122d61c0473f82e72522120482151a5890219fc173917d22d2089c8d2516b95d230649578c60a087468c8b590432552317a958c82d22792116422913ca55b2b7c955c2531f81230627080cc844f19fc8be91691cfe0b9c94884811ade089c46086ff203a406451c501da33e407c821861f0d52195c6604cad844a04d2460c2270cfe45f48b48e7f05ce0f3c9488481118240644f748c18dfe4aaa113c67f255a35bc8be86ff22d20b9c94884811182089c6564d6f8e7e135425080291ade0c0a656cb09187a4abc66242278dfe0b9c9488481233e4ad411385b5208645ac354864f1959089e08682e7090240b437f919f19664ac43a1822720394ad624082e70dfe467c0868217256230ac80e52b3871e2e92958cb05186e1cac046878f0399230637f92a7233e410c61188c0a55f094c8adc08d22b54ab633f917d22d20f3c240929105ce1bfc73f92ab254f1bfc95352aba33e410c46092a98d52195a8bec025004e45f2953cabb16f22cf48bfc42720a702348295169a2fe490425091eb1cd944c655d8b3d011a45a24e2c047014519fe27a90190cfe271481685a707de0e541c792a72262101a953c0bb0192128400e841f01460cb419783750c6609fa951d249250f4a1c5a85249879e49224e2c9c525460f3c952c38f250d4a8e5a8838f24914a861e79282a5370eec5ef52998cb643a2942c29b0ca527168ed89c4a407480c1e79284a51f) (q (ReplayFast.packedGroup 6 0xe5431b8279264e00ac994932d0cbe4c92996cb3f16d22e14995c48325bd4ca69149321263d4c9e05c80c50a094c96954845d0ca6193c211829924554c8e1eb8956a6434c744ab856116a94c7e37d91c0a63b15a42ae8952a63717142985229970e2dac5a0848324514b966b192e4a63323fc0c75207872a481a98bc3cf07760f344bb531583ba078406f8230a62717347285311879e4c3e1dd83cb14e53cc679884c4a61b0d24181530b84de18da984c7070e122f02981c877101e38fa60fc5c5183e40a40d585b109be4ba42fa9157088a4bfe20f84a0a5ef1ab471252f18b8a455a86fc48321bd072e2e281ca983f10fc97f83cf183e1c042e28d6325ee4c0c35692f1260f17443868edca5e3171438093030d5a4c1c978930515dd4c1e3808afd260b21743a891d8a60732a4978887918ea208c2e885fd0aaa18cc980c72d0e414bde97b8caaa5ff4bfc60f4a1785ce285a97fc70110f2208c2e785c50bfa1554295528f8b9e1fbc94752fd8ba215747648e24a5f7171408f85870a654be614d8650a5ef45443194c1f983e0f3c63f8c9ca5e70eec5e64c7f8b0a1c9a60fc43f18fe0f3c97589430e02171497986ad10ba21dc4208e39101e391c61792f1183e45662eb91589c8f1ab42418e47259219ec17383f10dee0fbc0cc8e3ea5eb492c5d152f3985a32ec24192f110ee3204407859c9933175c7124c7f99320f3c65c843f0e0217149788c7f0bae21dc71c87ef071e2f6a978c56f0a554bbe357865f0da94bb61e7929aa5d710fc6b152e9818e08347434f7d8d423df2973c6a11ca54b963508f778b8e3dda971c39f25c3092431b52df90ee203c42e88410b9e408486781990dee1bd43408ef1232b0b9c8ca52dd8bae1cda96dc3bf13654b665ee8bcd0d5a40c4964867b05ce0fc437b83ef0332168a96bc3bb25ad1676286859ca5af0f3c96ac38f17bd4b4e1c783bb17b94b462c48726a59f1c3439c52cd87760f344b641cb8b12072a965c3cd13594b26356867b0de61ce2963c10d1f810c6638087f910ba3a143d8839f0632428e04390a28afb15f439352c5820a08440ee52c3871e2f4292ec5910e4d02462ab8090a3cf1abc36c51d986ce1b628c1c395005544c61298e6a9d3f174474f4ea1842a42e2615c8770e161abc2e888d69457173c90b49438d4218ca045c08b128527be0ab855289f30e3c8f341cb823e14ca045c08b0b6e072c2d68c59205213e48c141cb8f5e072a413c55520a9072e27a808b0b6e16b40cc9029039249745c389ef16e2072c10b86fb226221e4750878d23b1072e0e4808b205227bc10b86fb0b6e16b40cc8c59226228ac3c788270396085c1e385ff07ae2c742e88c2aa4bb1c040e4808b205216dc2d68199079e28e465c88790f1a46a4082810720aa161c4e0463b8d3618ea806c253201940162e7925c8393022c80281c8a5830fdc78152bf879a26a295ec3f717a94aee2e787eea5731c3c94152b7880e3a1a95ac5cf0bf94abe02280e101414ab62eb85cf190507260e48942a5570f1c1eb894aa5530f5c4ad528b87aa293a941c3f71de149860659260a03f0b9c80f5237833246561f883eea2e3175c63d500d8ff23a14416839f246e18b269dc08d1ff12b9e12e8634839313d40e4869b22d528ae34d91a9020a14c48c28449083e39b433fc2610c69072e2aa900c839313d48ca808b20522b9c2db8c590b5a072c0e48701230619fc51589df04a61fe4416902f084a14ac2aa85871e86086448f467f811616dc8148c590b5a460c8ca861d15ce072c0e4848125062bfc6178253011a19fc21291710a5614c42c3822d136604bc109929f1a754a0e2db85ad03324aaa920c3bb15a54656045902915ce16dc62c85ad039607243808b05232a13e48148a330e0216dc2d68199196621e410b878d23520414083852d255215549495195946606648c18c371ade32ca0e4c1990902466455f919509f227cc5be919916ea1fe443c928b042e20b43c681c7039204141888531084a40ba8cac9f30332460c5a08b751adf02348ca41cb879e072c1c78d6e83972b9c04590290b6e16b462c84f50df60664240918310f21e343fa81cb042e49028c1c4d5094200a4011801d2306160c7b241cb956a2cdc04684af039648de21281050a612b9e27a8ae6a3b346a42aa91d895cf1a7c04585b723b616b40cc902915ce48dc2db838f25364a0c955c70110f2208c3c687f9105a085c8d48105020e14b42988555084a17fc2e892a9073a40ba954c9bb0ae23222953c799196d48de1e78ae6a3b3041482a4ae7a52212048cc91d916fa3ad4354864f15cd47668cc838f23b24a442408eb50d521acc3279236a53f16dc027804b0a6149068d481050a5a15547a152278d661e64759905ca1970bc4865522586ea0cc28fdc7991d66458285ac3bb17a120c685a8830a33f14242838c7895bf1a6c56f519da46a2dd28b9c6231c9545a68fd91f6a2cf109c6e051618d661c2c39b510f8a12370280ec427209930ce3fc882d21b6392a60cc3cb152d2c061248ae9810e0b9c1974adfa4823cc250cc08d0399285e0cc83ee9423158c5eb49dd84a649c2045c08b128713d4113c4d50945022e04582270d3a1a7c24091731286277460c8a1915d202348b349dd9286089c8b9808b13ba1a6c50a870109023ad450886b3142d284634d8a150e02) (ReplayFast.packedGroup 6 0x3daa6dfcb1f0b8e1bf4873838904a60e5414093811b9a0f9c6df83bb27064b7c423867926b94e0e37e91e3177d4e062e785d107762efa9bfc70f1de12c7e1c78b1ea6fb1ab439e4b1f871248a42e3902d26fe0fc41f7839506060d241aa923926fa0fdc58f537f87124dfc91486fd1de14dfe386870f16254df630e86fd15662aac558870f0fde1434840431984a60c629b8c11f0b1214b26fbc4f707120e5c6fb53018b9e17444ca4df78b8e3a1c9b89300963f37dc58f53018b8e3a9409a801d013610f49808f309bef1ab41b38df69d0f07747439314a6e3171c2c29371219a3a1e06381ff1d0d4ba61e683bb07962492816c69d2059440630e867c82ff05fc2a744f78b7606ac27b8d15203215e42f485b1252212842a78027003a107c9a58389220205fc42181de9a2b16ec0d590190b624ba499c44f78b7606ac27b859121ce406468a8fed0922481a9bdce6921c94de63da8832a1cf046c04d81e089ef16ec0d5838921ce40649748397219a13dc1185377879a26e2844c85d0c3a42229bac3bb12d5192e143864aa6e710e497d53718b8e1ee48664f3389d23cca3bac0610ee94dbe2aa85fea5634ac43fc4b3596c62d4c59a936d884e4cda9b5c3cd16a54da638a8e4a93bb1bf44ee53578dfa49c2998c54d0a9e138c2f950cd83ba077c02281349ee70d6487b4c1f8c66013c13c4677871219dc7be90cd035616ec60f901925d20e5c2d884df094217d400e934b0afa04d256fc3d514c1283e0648504917f116c2114677941e19dc45f838916e122fe33b8a0f07124cc45078c1f169a1bfc42388890fde0e3c58e4677941e22fc33b838916c119de45f8adf0ced2d1637f935a95bf307c5078389168a1bfc56f8b690e7e3dcc5a9932d8aae485642385a095bf1bfc3569305156522fe7be8adf183e283c1c48b470dfe22fa56fcf7d15be19de1c4867695bf173c5078c1f07124cb4598921526ae120c39f8adf19ce3dcc2f6532d8dfe14241c79369265a3a5c6b18555084a443a9b4c5cf10ee394471c9365161d4d9e1368636a6c30d8c36b521596622d145a6848324294bd61b3908ea58b203c2cf52a7843242e2507c39b141d204e40987ff0c0945462e885fc9c8f174490b4c51a69628ae02481e0941f43348a88e47219a307c5078c51071e3df438088471112215451592a70d5a492c8ec8ac6a54f0eec5e94a2b8e0221e440b8847111228ac96f85cf0332120c9538c1b26ca2e7285ac6ad249531463d790cc94574b7c84385cf09061fbc5ce4a0f9c8e433460f8a2b071e1c0443c8817108e222462890b518a24bd4843846317a2283c32750b5833242d4953c7010ff21ffc28485cf254e1cb439887210aaa147c96290b894571ebc380838f108e22241dd8a2aa5eb31448438bd1258231d2628cc5125762ee296ac3670dad4b4e2128dc094572f445f78a2b17d14a3e22186369c8f3df438090cd09f2211c43c88771112205c41a8e4722a340642e5860322a1391e94786ad071e4bd472392d4a51f1ebc9695151a2a24a3a9acc6af0dad4b9e39f8f72a5ab492c5e652a78c6610948e4910ea19b307c96a90cd16ea473c9b050cda19a307c33b81ab25ce4a9c96a85bb2032172c8e787450e664d9c10893590ac642e29b3d2e921b202f47d58e86a6b32d349ac8b4ea19b307c96a91cf108e22249738677254e4b545b98b71219a40629b2c6ad0e1e1cda9b1c6ad1db94b5696a870126c34b9c33b92a7203216ec3a2873303564ba42e5838f1d1a084486c80bd256d4d7e423935d91121cf29adc3670d5a34fa96ac3cf0e02211c44486772032172c3f792d4a54f06ac2dd92a6a693137c25052f7820a4d2a953cd63088610c41ca83971cda12842d850cd8b964bda33bc677219a2dac1e3838f1629433660f867726922d449738b4116ea473c2848b8709062afc464887710ba394441a87510b9a2d7c9538b89219a0d9c5c186d908c6308a9a4d2e70cee307c8e788bf26924d5c2b185cf221e10946b1932d26b31ab443b8e391c494d5e9958b30a6932d349988563256b3bbc20690b8917f2dc445f8b3710f221dc40b8e39106a391c5b992a78d364a3e3198395072e432233bd2e7079e19dc1c792808cef4d2495a928f0aaa142438088771c7221e440b867710ee20d461784831ca24a9c2e589e325594a3e38088771c724a3c65c52b5a6921c0443c910f084a21dc41a8e39102e4ad49ab8677a10e0e3c33b848324114d5e6178e471ac632ea95ac87910464ad465c5349983e4d229aac4630c9d4d4e2318652a6a31fcc400534f890612a233bc701187a2eb496f870f0b9e166c33b8736a69b14242cf534b83ba078406f80a4a6931c046298c5d18da4cac60e4e3f8a1238fa9a3c6f51b81421e2849086a68b0f1c1ea8a46a6871c243828bb6a6831c3c39c484f909e152a99fcc9d0a12317299ec3cb1275468698b91a0a67713642fa533989be17d299bc5071b814cd602e805b03254b9e973933389ea1d1260fc43f183d4cc62e78b66a65f171408f82231d960782994c5c50aaa14cc08f932116ea2d7c2af8960a64f187c355867ca64b25841e28b20a5cb0f5c4a94c1f8b8a307c81481ab0a5616c497484df0ada17d28a7c6530c9e0a643654c1f983e17148a752298ba2173c5a94c1f8b8a455c60f931b023e04ac6b192e524521bec09481172646))) (q (ReplayFast.packedGroup 6 0x4c92743ce8b0b8a0e3c1cb8395205206ac2d885eb1d0e4adc09480c3017a00ac1188491248f02940ef480d839620341c79241101a0c642e2861d201b1bf4806480d871e0e240e5880d1a2a2daa91bc3cd1365486614a8652a3bf0a4c718512b884a14aa866c4330a61410e386813d0fde40b678285409b7f04146df4c278d5a309a7ddc55d0dfa4c749949373084a21e459987f5269d3dae1eb893c9e131bf42e792b49d0748a495a4e4d8aba464c5a14e3180f60b826fbd317264936fe2128532901b0c640e586fd170e2c845af88790b9a14344068e511d062d049b98960993f4afc5b54afb8ada14b257ac25b04d600aa477c29b08ba194a448c3c714cd1c561e38a62863319dc0e5831918ca1bfc6598389108e22241c78be702fe1fbc2e78ca28633072c64f8389063232e457f8b75071e2f7c387861d0dfa1c5499f8e4a8e2b0e3c5ef88f9035616ec2d8848115ea30bc44892da8bd31c3c426431983961bf42f4831915fa173c42388890fde0e3c56943198bd2072c64f8389071e2bec57886fd10ee203c84381990a12187438a8e4b0b8e4b7c477870f0cf20c64590471595e22da457c45e9871205fe2dd81ab071e0e5c68a90190b6217a42f592b7018602f438a889109424a4400e934b014a077c0c4817e93af109c4eb913c99d31ab43338aee99cf173c8438f091d1d338e35693651d6619f264fc1cb07124a945a84c8f871232161e78b6c98eb0f1c638c3cf163131261e78b48988f4a6c5ba4c41879e410a613c66515dd30861e79246975701ec23f4b35884e44f48bc860495f7477c5c34af9a4322d02578d28116d52bbe37e884710ee49c442a88350dae0c348804ae384a62bda563c6fd2561269e2b38559132d13e634e8e5289ef0f5c4b344b1a6a212c20e5c1cb0cee13dc27c838f17ad13e627b81cb0cee0e241dd8b6c89ef072c27b838909f22dc227bce9909ed223e386850d0bae3fec39d44f7871e072c37e84f70712223c4d38aef10ee0eec4078ba31782120c2ce49a796c22c5c5aa83f724c9223e63f888e932b34e4446488f8b8e40b41c484f70c3a1bf40e58995071e2b1c43c8877134e205c71c883504a6223c1dd92d8932b072c571838f13292bbe9798b60958f2f741dd8b72932b2be4564899515e1026e04d912a942f0f144ab49a796c22c5c5aa8b47132b14249b448918b7606ac24890e7240d1c5611890cc8b371c54426457d8b963bc2111c8910e75072e74c84f70cee088c0e585ed0afa0e24802859b132a1c045bc848321be339c0e48b7a932b211c99588890fde311a2cdcc2116721c343808ef107ee4aca2becc71200a1c341c48b630e023bc41fb838f179d072e0e58223132a3a6437e857d0b9e4cac42388890fde166c3d78c8e8b371bf443b880f108e22242e7870d134e38c439b8e7f0b361aa41c7861b0ca22fa22bec5cf0dfa211c44487ef0f5e15f22cdc877101e1c342cd8f1e8afb0e3c5d541cb89ee26540e592e70af9072e1c489950dfa19dc11184f703963dac577870d1de20fdc1c78ac68397309c37e884710ba22244178a1703961fbc96186fd10ba20bc59a8afb16a717149b84b35a27a094c5a9855716692bee1c78bb0839717449148c7504a644f48178c41084a072a50bca1725720e3c57d4c278f5e309a5b4c48315e92c7e286931295f725ac58f8bbe942f1ebc4d24995942e26522cfc6f50b3d285e2e786fd108e207c8e485fc934f3c7c91b8f02932b3a6427b83890dfa26547b58afa932b1bf44238889260a1ab45b38c750ba20eec6fb48ef8b9e1bfc4238995111223ba2bec38916d20f342be89a6932b173c42388771112203c41a873d210e19f41f88a16911f1bf439587b51c5619e498242239d32088c0cc85c7205a13dc33b8995200a31246508c871e3e205c44787ef071e2f92624c99509ee171c816822303320e246248677200a327c6428b57071e33a264fc70d1e3e205c44788790e6e1c043568b78989319dc8028c9f18e22d8c356870d0e023b72623c38f17c5265611181990b8e40b427b86fd132a311c6718e4d1e3e421c9b88c4899c70e245b483bb071e2f4a63bc4250c59311e37e8c471ed636fc63b8eed19c536fe7b586fd15f72bbc55b8afa988f1bf42e38dbf0b9e211c43b8889101e3c7c843859f0dea4dc439b86ad188d36fe37e8847111236fc3f78df79bee0e3c5df4df78e1a1cdc35692c29b7f1bf42e8935b18e9338e3f7838f158931de3868f1f102e223c3f787370d5a0e3c56749958dfa088c0cc84f70b8e40b442388771112203c4ca89a50fde31dc78f838f179131de4d38c77163f08642af90b8934b173c2e88c76932b21dc40788471112338c3f789951e3e167c37a87370d5a0e3c5e34995908e22244ca821921720e242af936a932b265458f89a499c74c041c483cd24512c7e38686ad0e6d088e33b84f70b8e40b458f8df70bda0e2480282230e020e3c6718ce91de20fdc5f14ce98e02401467188471de222241fb87370d5a2f92671c70d0e1e2f0a55bc70d26c5088e2e38ab716ae2dec5bc870d06ce1ab439b8889108e1bfc6718ce91692088c7dd4b1f871e13dc2f68b1f0dfa171c8168dbf07e20fbc17383f710ba210418c8acf15a21ab48804dbf89ee17b46fb8b1f0dfa19dc9ae8dbf27020eec8f18bc6a6bb13dc7b58ef10e1a1c3c5624f6b8b9e) (q (ReplayFast.packedGroup 6 0x19fa9e9c5b70a5546663809198a7a31bf485c4ecd80aa3b32771c0551dc521f6323887d2205377e0408ddea79f010474953cda07205fa9e5c5fd10961cea81ac6ff20694f261ba826505c94f1e37e8846a78b20ac31753c38c662b9c86453c1824a4ee29dfc38d02bd4ef60768efa972f06745cb53bb87ae25ca9dcc58319d94ede1b384128f131424084851f0f123a722ffc2170bfd4ed603d81510af6064a985c3930722444447790c926164c02442c88521b94ece2e78e8ea627031c06486ca81bb03740525191a62646429d8c4370c6536be6d78df3082236c29d7d2ed24694eb61fa8ef0a74316ec9d04df7a34237da9d5c7d908254c6698c81daa7530ee41698634995b1c0c65653a78a1214829d2c3f512c54e8e1068404a74349c42d88fdd040e03329cfc6b90d7e0c227f9c1fb037132760f181df01f63fca63cd2ad18f23272952c32f06620dbc1844c27984e0f3c952539da0e632429cdc27725b5469e8d38b40a73330645b548139026482280ac2e92029431e17483149bc7177c2d64dc3823e431a6dec2e703320f8a6a5c4370a61351e35c868a9a8b0b9c9b543138626378c6a583111b850c4e6a2830d0626351a6a2cd45061e36f2560c3f707ea2b029cbc3f507c14e5608e8230a72706a42d6539186920d3c345538f86920c029c6c2e907bd4e2e1018158a713013c31953878d36429a9c2c23f060d307e1208c1e99e733cc0b9816319f14e0e10180ff02ad4e0620f802aa6f34c9455f42ed8cf20bb29b8c73b1d1e4aaa9b5c6a90d15473e38091ce995b1c346565369823a064a99cd3390b614d8e29e8ddea6bb1a6c8c4868f047e4c72736c5bb035239b49a8d3490b6139b62dd92710b5a12840d48e6ca68b06942d6533f883a4b6a793c3f71e4d4cf65af932b87962a3a92ac3cf24a94ca61fa8bfea64b2cbc1748b86a63b1a3c35e8300a62f0454015530187224c02989c05f018648c277ec0491df94c3e1058194a6030e4c01552f386b20a92945c7370e7a1c2c1fa8c10a4170f3c9454c798ba231e2626d20b18994ba60d485b094930f3c1ea8a48a5bf061c87183b8a5b70e341c5802aa5b3304c3598c10a58b069410e81dca587299c2e78a68822f171401581170a5940e62e09038a57f078c0f0821d03714ae639e905d194e173c65b52b782a20ee2959c11d07452e3e1fa8b8ea563158c5c652ab8e162fb26d7c40b081a36ba626cc430bae31324d1d3011346175c4cb50ef8ba2173c5434c27984e43bc99e52a5a1de0f54491529ba5360f0c1e2893aa53725dc1e98a72a50f0f5c1e383d512494a0654283cb16a1341e1fb83f51735222e2dd81a50b611f163e2888a9a0b341c16882cd057a3412523d2e9148e0f144914c8f8e06323a93fc0bf019208c293dc2010be93f662e38fd8a4e316ec2d5523387ea4732918c05d018248be20283b8a4272da49094fab841a3eaa909d30f24fd47065c4836914b92da61e793448d4f142478444f989f205fc2e086a7071e2da4296811f23813ef62a78fbd0a9147d632d8665170147061c491a18e2e0f5c8d0468185ce1a0273ac1ab0b611a9e1c784f907122da473a86a71d1637da353c17f0b82470435388ff1bee047c0c846a78d4e07728e0c17f044a37da73acb691cea05fa656c70b1919309e877896096d313e42bf817e8d0312043404abd817a02ec2034ab3960e094c5c146f984a6094452246a7823e37da2cbc61d0cf513e62cb8389071e46bc8e0838f0712165c0bf86a70e8613e455e83cf0c3a1bf4909842716d22acc55585090e121be25b4cb6918412af60bf85c10e861ccc27c8cac8d4f0e3c1c48597079e309c3538abc984f0f3c6139232a383165c1c4838f249146761a684068d4f19948f4840b0d4d43661e78b4e8bc71ab41b385e2a023109c8df476d8dfa4702353c6ad0bc7404486e4597a33a165c0bf85c10e861ccc27c838f07121bf4656876d250d165e8ce838f07121bf40bf85c115de1a9c39985e30b2e1db686c92810a12443c2138c3d175a18743b650d996822e1c55f8b6916d5178e0bf838f0b8206ac80c85b10bc6178430684a103be4adc00e80bd0149165e37e8c6d177a31bc629861d0eda1ab437e88471d6a22242cb9364995b0e3c1c4839702fe17040d590190b62178c2f092b7094202f400e90d9195a4d2a8cece6502fd42b62ef9018a0532c2c1298b889ff70f345a84fbba3ea2322784d2c510ed3a469bc831a932b265439c4c8f8e1a1c3c5e54aef89e605fa33bc70d0bae14347fd873689f73bb48e643198cb21aac57741cb89f613ac066417f863219dc0bf81cb191e32ca743c5c50a5931ee4d5856118f53a0e2ae8e82901b08fc748417f82fe0c6433b880c9d0715a44cc4d15a38631162ae8c44901b0e3c1c48c7482ff0c640e5867707122df4380838f17ce1c3c1fb817f24e6328a0bfc17f1a290c6618c838f03964bb41c783890396467418cc80d079e203418c81cb2461393608f90ac901b0c641c481cb245e2e1a18cc80d06320e3c0e58e4d1d164c5c745838f07124aaa726ce4d101a05fc1c48319071e3084784856324f62c420bfc3891d0e05fa406ce4d07120e3c18c8d15101a48a437e81cb18423eec95a480d901a39361e78318901b345418c83890dfa072c7268e8286330c644068e8b071e072c98b8319101a3a2c1c783890396) (ReplayFast.packedGroup 6 0x512c5a8545384920b92a28c3d7079e2562a27c65b137951368fa8b770cbe2dea995c3cf2655512e2138b40a893117c2a749d384a227423a7c9d30ff100563a78014a88f3d3c03544bd81c612f47a0544585560b6aa21c61b211551061e38a06a87f315c2b4898ea87b158c2b389ac8217286c08589f2a877158c2b389b0a87331bc32c8c68a86f055c01282aaa86b0d64171543398c6196c633543186e20a5c171542f810e4342a16c359019950ae35f93bca8530f2c5be54278e1e0fec6ce54258d321a2a325c7130c95508e35586d4a84302541984db786be36da89ad1350b55413682691b8a83f0114054541d8d4609cc31a541b84d21a8c31a54198b86111429554178afe112aa0ac73103bd28b63328a2ca82705442a754118b9e3892816c70d205a1ceaa07c5070e1a3c0c2e88557205950362c1853281bb1cc4196403d807a0372a05c0471085502685085bd0ad6501e026852aa80b143484d467d8d5a19f2a01c6ff0e022542a00c6b90d114fe61d393f8a7ff0d549de53fd923e0f1c48853fb8d2a18ca9fcc343051d3b861478ee11bb521fe322834310fd4fde90c922f005545ee268917a9ddb0344034467ba7ee210433d92c90dde3bb29fbc88d10ba1bb439c53f585360b722cfc5cf1c72203c2cf8736a7e71bfc42345818e8216029f8c66526f521f66948d211a56134411b841710f932fe20b823b09a221f2551ca9d27e22a84554865915492a7e5508a5d04a62912126c24d049e2df254eccbf15462a7c32f8a9c9547196c3328aa2997f198c334866b197d4fc69f88cc70cc233029f8c65d0cce332a161c033058533e6167806c82f7059c0bb817b19f14fbe12383009bf3137c87c4dc98b2a06d2161c2c300c933b62bf8cec9b77135497f4cef840e06ca441c1710422238c67742799a4e346468d8d211106348a062c04104fe031413c4a279b7619146e486271bf124665138219123136ee6dd86271ba5396e1058e5a9eeb3dd400c807ca717090c1a882a2a62b4c540fe81dc81ff03fc9c54c39807e30e29f6c4dd084211a29f5c641220a1e9441f866ca7d33fc422893e7801a004c14153e58d2a1a2a9f1c4951fd94f8607c815aa7bf0f1c1e78b0ea7b305440ca526b824a0e8a91dd22f260148c60278280a45f119c32951978cca464637e8d6b0de649ba844c1250b0e14ba81dd0810e753eee35d86889ea712742d54eeb88c6154270fd1cd1dd6463a6eece3305b936de30e882f10824f7c3154da9809e4e026ccc4b72075361e37e90889b0b01749034d6997da0eec5c14d5d85fa0bc40bf4cfb85aa08f415148f5899e3de2474c0e900b608347a948bd86a20332454c4c90836113a182c689060922960f78140904b07dc41248a18d0e465a44cc6992475143e34a84aa877f16dc2d641cf81b201a2062c6a30c65019e3ae8066806300c41e780c300be0f1c45d838f246100c601880c511e2073c00f80170b0a164409a41cf818a23c401888f50b222262062c0c5039e04f42e88602839f232488b83bf11b1031606281cf1f760e3c8c841cf8b2200c2062c8a5027900c606280c10bea04f402e805b039e064c018850f1142229644f88f90c0522862af8cf28a1f017402d819311ea2262018c05d00b6064c01888990ad233ca018c05d00b6064c030805f0aba33cc47c8cfb1c3e37746cc8d691b0a00c20e7c0c5018217d409e801f002e143c09b81351142174467d860311be01746cc805f1bba058402d819505760eac0e781d51b523574068802f1e49228600f80170a1e04d409b80c5018217d445e88a10b76017402d8195039e16b2450c8e90c064f82287c50f11d2180c917850f11d2180c06280c10bea04f405c805d00b633ec45088a5113e047c9f248a58abe05ac6cc48a1879e33ec301813d00ba23242ae8d99114a228408f8d86914b04f40dd8db68a1f04f406280c10bea16dc2d688a50c064f8c67d850f1192157445488a11b6f08cc93548a980ba36646bd81cf1b6e2252287ccfb0c0616dc2d6805d079e4f64454850f1af6073c6cc889f1b6f05946db53d9803e005c9ec53e5845e06529f1c603245f48bc47848a5827a007c00b85d1117a22949ecc1bb27b204ba9f0c3cf11e14f6602e805b04660652452c5d1114a35ec1e688f8a45f0f3c45e450f8aaa04f446f855f1af6227a079c0f30a1e15028e5c4810d11446634384a09e3f067478f4ff7a23205fa726c5c51c9937662c390549b0f05ac44a4d858c8e472a474c13d0ba2173c47448f98ba22262475c5d1119d234613682e09137030c060805f00ba0e24917413d827a23e41e393e4827b04f402f805d27c6180c2e58ff711d601846c285371b0e16449f0889a827b445c46886030b963fdc47593e300c2017c29e8539027a4f646ec53e3a7c64f9688b88d0a7c70eac9f14ff78af23fda9f1c6030b96030c060806100ba4f8444d911711a24f8c2c8914d11d6101c29b83f71b214f8e88b88d101860304030805d074e101c6c653e1a22e0f1446847538ea61c7a9efd10104924f76173832aa7b7028c19853d98b22226a803c699200d237e29a88df11ce155c47c510986aa091c88453d78c9a4bca9eac38704fd034e38580d29e530eac7944d478d26351a7ecc09f1fb139d62dd8e74a3af1a948eb521d8d46487286bc69721ad378e2da8de2a72716ec9c9467f8d46))))) (q (q (q (ReplayFast.packedGroup 6 0x3b86072805b297203341ad8fe0885334cc15c847d1a5e0cdc32284791a5210a40c28d190a760eac77044299a660ae423e8d2f08f234a420b8645066e03947609041005a347ca3782370851457e1a780e50dca0e0a7bccd33298203948af8ec1031a34bc03e8d1906ae07fc02d94bf0e3a033469584c70a763f9c23c8f791a6245343f381f71cde52f41d28cfb28de18dc3938c88a2bf0d5c0ff80e500b60ab416b8d251a6652fc0668d2b09b6016c69a863f0da63f9c23e84d51a6234bc696871d0a6e22a48af8670a9830d5c0ff805b0082010c69494c1055a0b5c6928d33297e34ac20b866da77a34d4369866ca9830d5c00d82a3076e34641d282a50c7a016c07281ff019a131c0218d29297e34ac20b84511fce1f9c23e8d311cde34bc0fb94bca97f016c07281ff06ae3d5aa5ec53b02de0512a5cc1ff1fc152de2058d249eff19143208d2b1efe34d2a59c0db1a3a0ad405680cf00b63b7c1478d23074e0eac6938d1921c6086c26b8d3506d634aaa56c40f1a3950b6199834b069a3484693823b075e1dde148877721e524160f481eb096734641db8d2684af095c0748cea84af08e4124864d1a5634cc31e80cf017e00cc16480691fd61d5c3ac8d2d0f4e03bc3cb8d25061a241412b867528de107c25984a0a7ff349c1d28abc9f1f11f467540138cea0c22008c011002605043bb828a9f131f9c3f48e6f1d6e0504007828a8ed7016c3b54f4f881a349a303c2d108a23d3c0364077829a01740b083a5098e52dc675860700ee3e2469584d1296634d4a168d209f1301740a894b70c0e01dc67580af098e05340b083a51f124fb47c78d2d1a5234cc2668ebd019a0b4469a875706b20d547618d211d62348a7c4c05d296e181c0cb8ceb015e05340b083a51f1234d426684d31a5a34c4a568fe7054234827c4c63d27fe19346918d2121e20aec7c44607898e05440a684711a56133c3038d30a95b018ca5c94ad1a5552e60a68161074a52e469394b100ba03b4a5954ad874a05840a894bd1a62131c0a68471295a065aa5ec0af016a134c2678d351a564fb4239863d0c9a11ac6758d211a6634a415f8ebd1d720a3a7a5c337067a34947a58d22a977136c303c6070be952e60a8814d00ba131c26784d11a6234d46bc85f50c0e01daa5bc1852962349c2398d2b09a20b0c1ad8d3480ef03b403b8196a96702bc05a84c709a234d40668355069e348c692823b056e3e2414454b1881a34728a2c20b02b1446e3228d32a20700cc7f54a419a46347c6928329061a0b145204c1f9a3a28362088d2491d335e450641438582050a161c4cf11d234c20a1cc1f1a4205bc16187e70fd639bc3b08143028a000c05581f503ee01946938d3119d60d5c47442c3983e34840b7910319d6036416187570ee6050c0a280110166113a881cf7909a2133c69a8d3106b223a47f0c40b1a4d3de67bc84791a51307e0b78337075608dc8a28fe10f421e9473787eb183e050a336c63f28de24048af866c9b770b44035485189ba19523ddc08322350dae69986d307d6191c268847d1a5e1c74338883b0fc23b0c1b543eb857234ca1b5c4510026440a181c4b31b750a0e055864105723b7c3d288511f3a19d433c8d2d296239da0f9c4731a55002e369864105720cdc11a800b000a08ec691835306060c2418583eb06d6346c3dd875b00d233aca598d3109a607cc14154b386a623a27cecf9d09a2134c6958d3100c252cc11d8d2306a63f9ca5254b38da6190415c8337051652cc3d2883f0ce23b0c3ab94b587ae33e2141c33700ae0a0c3db823504760c2c69183e71d013d163208fc71e8952c60f280b3296a03b468e81e703da52c2a5ac4dd00c21b4c32082b9066e3b546918edf0f4a3b0c42887570d6e19d494884b31a523f94a59c47319d552c669885a91a353f1e000800b1f8d3ca67948d18a95f08042718463295b182c2fa54ab815607d468c854701fe05840c2806d19d53cde68c90011e6d52a62078d26a94f1fa43af8901000e01a2a52c4111a39528e04a81e2a943211ca5049b596ee0f344da494f929e0f341eb8b40a943222495cc7390e064ae2a2dc5670ad23152852c69f06ea516a6bfc57b214934061fb83f517252e561fb8b948d8f1b1c1544cf599ea34040b58d7e99eb05f467a549f9a0e4ac61fa8df907ee4ac2363c6c705c952768758976a937053c0c9549982aa15329a2c5bb2689525e32d8d6a929f261c1e7894ea92b0f741775493882e2402a48c3cf14a9523e0228136a91b0f3c52b4f45868a0afc7a2548b9cde52263ae806a90eb134c43a54878d72194260fc011089d272e60f827a9217272c4854df987ea0fdc5c849cb8432084c4e5490b9262085c48548ed840208c2471c1030365220e34993910d7a1baa2d2c8e3110623b225cc4b90b4a37e2a42c2171d39520e4258e66a903023408681cca8ff141c2ac851ea8fb10fc31b547b887e4552a3cc43f22ad51de38b8c269d6b1bf475a54758d4a394aa39c3f51b39366e14d82e29a7b34f40e08d9aa8e319c441f87a4a8df347c3138d28a8db16d42d8546b8d52361aa34c6a10c69519e0148027073131de37b8c772635519613292b2a8c7044c0a58571032551860138fed19de16aaa2fc2f91ace517619780e10145516e132832a9c83390418d54598af6408aa2bc42721c951561ad868aa897) (ReplayFast.packedGroup 6 0x347400581fd11f633aa004c00901ee05dc006c00d0ee6008469394b103fa01f40c2404381b6036468e800b19d500860068773008600240f28209040a051468c8d531a5603940a08d3500421d920b6c411081634740ff8d26828b07941048205041a34646a991231a6100360048757028a003467541459a66002419381451a4a0b4c7e28d1e828b036467c40438012010c675814505a6349469980d902da1d5c67c416d808600240a28ceb05a634941d2816c828b010c67583a5064e347c019806b0eae1dcc0a28d27074a1dcca58818583fa07ec68c8ec51a3505b63b98fe1028b07fc10482051a3a220468c404380120036005887f1a39002676083271a32051469a800d05520022006c4731a563b8441d83a5001634740a28d351a32079426880431a4a036c19d81850019002668c832703ca33ac506818d01ae00246978edb02da3c66737875d00d9051668c8245028a3b84771c16b19d53b8668c800b07fb059c68e418d9a3a07fc69382011a6209140a2818c801333ac19380d702ca002469a8145047a347c01980650eae1dcc7a781e5040a00846a98140801333ac0b280d7064e079443a82a90012000400180331d9a347c19d83411e9e34941fe8d228013059419382a901ae07947708065001241ea770ca0d00a60c9c0f280d705523c947568d1b068e08146934edb9a5e14e47704185830a34bc29d81f2830b11d4695853d1a6208340c28d269077031c87b4327818e3b6c41d8cfb064d20ee76d8ee310763462771cedb027634cc02182cd1a490c9e1938d1e9db734cc1688cea828b031c15293d71a560a8c1d2863d03ca3b6c69884cf1d82346429e81449d8308240fe8ec09dc334c476dc20d04023b067a78d1c828b05143bd87eb059105e6697900102f207f468e4a0d82ee34740fe88fb82d6346243ac4d10ecf11c469542c98a7a1152072c2ad01ca07fc68e82c902ca03de43f8cea81cb349c0728ceb02d633ac69383471e9e34740fd82011a3634c426987670066347c16980f701b234923b3c1fb1aa60ab4a458fd68593081468d808110fe33ac164876710ea3b0243fc2d714191d9e1068d3109a6081468d80811aa607940638ceb01ae0b249b187671a550b261648d3285531aa41d280bb018e0a8c9c582a9047a348c68f8083068223ec43a887f19d523ee1d48d26801b3b8c47d8083001a348c22b863d20f922064408d1a9d8308f468f4ddf88d634a207bc0f7010207941d48ecc8593032405d80c119d602b41a083470676348c6938d2521c60824102820d1a3a34646a98d3102ca0ff468f8033059201943ab877310b6449429c8d2b197f11c469743fd9d560ff46e847678102377c3b38539006a34bc47ac46d1a510a0e03080cd1daa0d5c1a68d231a423494041823b1efe0364141910a91d318fca23845490eb07fc1068d1d10ea34c243fc29506ae006c0058ec110fe34ac23a846123d921fe226864e8043090c691823d1a3e008443f864d04ae23a4695487f8a6a00a43038d2b0a7a14ec6988d2f041a52ea303c4e508d10ce619c8d2711ea348c05a80ad066603bc79d886109b613546958d351a5a18fc20d887f19d6181c9c58eab055a440c68f4607876e34640b5860690ff0b5c9c5883b00850ce619c834710fd23d619a834110ff349469a80ef09b63cea021c00b01ce0b5c0218f691d81010e6998041008618dc021804128de347c68c800b1a3a0b5c0b382c700e224ca41dc00b1a3a0edc7a747dd80165292193c2c71a65061600594b0828734b420d84508017002c65f407d87523462005c00b00fa0b5468f84791a5211cc69583271ef2349c02d81431a3207f40c2866d8202055a0a1c3a902850c9e23c800b00fa0a5c2398d2b064e34cc16a82d71a4a016c69484170fba34640fe866c8fbb002c03e82d51a3e34a42398d2b00b63de469383a5028632fa03ecd3308e634ac193847d1a5e002c7bc8d270e3a01f47ba8d190a760ea453984299d32299203ecd33064e11f4697871d08f201f4a3787270c6e2a820a1c1f50a7652f40a1877b1a4a1fac1a588f51fce34c203ec3a508e634ac699832708fa34bc23c8d29082e002c7bc8d27008208f403e93d51a3218840fa94bd0ef21dec41e87eb0852240431e92f31a690c9e0058d33055a0b1c1668d1f1a4a010411e8eab1e324f5419384790c65063639a8d3481cb0b5ca5b400b997e002c0c682ad1a4234cc072805b08f234a426d84731a56105c3ee8d2321c60d546938fe70dd234c468c84cf075e21fa3eec00b09b6063415680e500b61f741a78ee11a491f76690823b067a0b9c26d93bd1fce1ba40ff81fb1a3234c46938d1b04f214e41d787770cea3b6a005c4791a66348469a8641068a0634156904108fa34bc9f582d91a4a1c74338883b1d861f749fc828b2966349c00586751f3941066998d210c82063415686d31a4a0b6468f946f220a1e9441f8429197f11f469744298e3a19ba0c6cd211a6603948af8d35085234940c68e7b1d82347c02182b308e621f20c6c4291a4a34cc3208345031a06146978d19057a1c741d5828f0f4a20fc23c86411a5219c433786d128de0df418e84731a4632fc69544299a6619041a282b90da611f46978429030a346438e83ab28e20a3a214c4291a5634cc36982b9208211bc9f5cd1f28de4faa8afcd2122be34942148d2b09ca)) (q (ReplayFast.packedGroup 6 0x40468c802501960aac007c3ab1a41003626b8101001e39bc3ae847319d6003469080671a4a0a24800846d081234a2144c04319f234ca06dc47108d6036a033c00905d900362398ceb001e39bc3ae87791d6e02c4177800d1a4a02bc033400d8162003414440dba002036a144c28900d10bbe15b818d05130014144400f8202346400781ef0675003e0808d1901e204fc0078ee284f30afc7e3887a801f002c23a800f1a39019e0808d1901e2019c1a7834b069a0d2469a8d211a4e348c2388d330c8243c475b84730ef233ac8008fd080cf040468c80b101e2007c00480cd0ed6033c0758ceb1a3a05940f4813f1d9a0006737800100cd051e00482791a4a051c69082ed8696218203ec10100f9051e17681011a320ebc11d82791a4a07d40418055016203c4013801f0012051c3d587e505de1ad469a834f030a033467580eb1a3a34cc0b282b90f450bb627184e505d909e613c833b8206346a0a3ced30f3e051c7c690f084f3040468c81f507e20b9c0788199085606842ca8407067634842428d2d1cee19d41f58278890b03c40808d1903ea10ac0d080b101061654203833b1a420ebc2ec8d310476009c25a84690a6a3bcc87984851e0d12d6a5794ac880f138c26e8d310b3234b219dc0830162040468c81f500aa0b9c19d80b71cde41bc40d8027004a101c69a84b50c7a3b446998d2d0da619e435b44b5820234640fa80b101e2009c234853507523bca203c3590c9a101a19dc025067634d42668ed11a5910ae3c0875b08d611cc6948ceb08133f946994407855611a41d2853521e50bae3c187ad0f021e7c11d83af05d60d8414443fd86ae3f8207bc0f71a65004e26380f1004a139427384e11a5634c4696859921ea106c00942b980120ae415f8d250ed633aa19fc01f0012033c77d42358a8e08d2148cfa1052108ae1158d1c85db08d469a425781da03bc60f42358e6a34c205ac4d91a61004e24483db002502c605881011a3102c6199801f001208d419f8d35004a0bb41c982ab0d82033415182571a5602c407880b500f233ac0b581cf801244940a08d310a6a14ec2fa8d2f0c12073a1a3c009104a04fc0a38d310a6a14ec2fa8d2f0c120ff205ac333001208d419f8d35004a0bb41c982ab0d820a8c156863d04ae34ac05a80ad004e00643bd8e6f0fd61d7422882c908aa001c20d84171a6214d429d80691a5a34a42fb85f51a5e33ac34185a927c6505c67d8634868703b407780e91a3a3494675816519f10cfe1a38d27066600241c9840686770e4c3b2425787260bb4199802500121d9469a833b10c2349211ac2ed001208d469a833b1a4a0ce4699423585da0ccc078802504ae139427384e11a5634c4696833f05560e9411a8d190a7a209473888a8846b00941768333067e0aac1db8d27221208d219fc0270032007c90382570c7a138469684e71a62139469582ed066603c401280090612348c19f8d2708123cf41d2833d90ca346212bc2ed0666009c00c801f004a002406683270612348c19a8d25067a095c68f93011d550cf6364837905490c9e00f80270032481a176cd21003e0aa61a28d350012136c7a5428d868a14f43238776846f21846954235867e348a0e7cd1d03d23f5c9ff813e831b0adc0e7418589ca00241a7876a82f30d3c77d416d8f4a3b0c3f5875708a2001c0354169830e1ee20a2c34105d9039609d819081b73af4694400f82d234ba006c2bf1a6500260048d211a660af40078d33001a33ac0048d2101ca34641048d2701b64fe2072c0e5001a33ac005800f02da349469980091a4204ec1d581911cf6347c11b80db051903960068f8e801f1e943f58d33001a33ac0048d2108fa11cc23c8d2f1a5634a43228ddb0a6e14ec0078d3081b719140f9400f84163462006cd330012348415f800d01ae34740fe81fb03fe346468d8d27075e28340c28f211cde0014a44400d801a002469082bf03ca003c695864527d20d0c69380db1e320512007ca0d001d036e0ff82091a3a059468c400f801e34b404280091a420afc06d8d31001a039469781791d7a23d20bcc085001234843ab875b0ee641846938209040a34647cc8d1a81cb002469082bf01b634c403687570eb61dcc8308d270412081468c8d1b0a72354c452400f8012348415f80db001a0794238846b02f234a403680350eb21d7c3ef883d01ee34d4007833d066e348c692868701ca3f7a007c1790012348402b81e51d5a020468d8203040a003a07bc2bf068a3d12072c4630c7a11ac69484711a5e4a4473b84a709e612d47be80e5047e51bc33791c3085503960639181061100861238308801b002469082bf004234d405780db1a62133c695800d0eae01b4238817881b7002469081e5041608341008d1901b6349a010c0af016a002469081e509a621d4698820b041a003e79b8d26801b3b0c3be8773016a0024690800d0c7a3b7c145828f1a4608d400780211a320ebc69381ff041a3474698885b0a7232fa010c1e50192031c101820b1a3634c42658d2d08421a1c18484a507b63eca006c7730f4e02bc0048d2103ca0084693800d1a62082c1008d1901b738a468e402183fe0824102820d1a3a34646a98d3110b6132c29a93ed1a59003605780b5001234840f280c90b96132c696842108e23cdc1018d1b20ca227433a8d2304765252004c00d0012) (q (ReplayFast.packedGroup 6 0x2bc3b5834d1e9d02be69582ad0fba349416c8d1f05ae34840048d3300b602d40098d350c8244143d287eb015e13540a140b58fba349416b8d2100b60aa469980090fba349406d876b098e0b5c69082ad0016347405a8d35030a139c6958d310c8a07b49f440b59a6600243ee8d2501b61dac26382d71a42015c16c8d1f055a002c68e8641220a1e7c0a087e503da02d20a0cd331a4219043548085038a214469640db8fba349416b8d21055a34cc0058d1d06660d3c1a683491a6a349c691864103d61eec26881f281b30d6ca5440cf83ee07e425940ad80123cfa055c245076a0aaa031cd1903ea3cda016cf2919d5001602e80d71a3a018c0218d25015e02b40678009016205e44308f5500fa34d46958d310fd218fc75b883d0156036469782d10e3a23a4337802d000a00cc310828b1a3e348411e82d327aa3aaa06cc0d71a3a00240b440ab8002002429a853702b2061c69740118086349400480630162218469580af015a346447d80110a7a34c47aa805f05a2348432283ab02da0a3a008c8fb1a32010c692800900c602c44308d2b015e02ac05680d91a623d5426c805f1a420ae432280111f12114206cc8fb1a32010c692800900c602c44308d2b015e036403e82c900be191469040d98fce1fac7378761224a000c6dd40b199d6010c69280af000200241a7834b069234d46908d230c820afc76f87a50fd602c4695890120d205b420b853502c234a40ac8477200102c667580431a4a0d2c69082bf069e34d432083491a463b7c7618757069a349c05880b702c201ac01a8dde816f0004004823502b102c668c80431a4a0d2c69082bf069e34d432083491a463b7c76187570f4239bc1a68d2702d63f5c001806a80cf33ac06b8d1d00ce34840218d25015e033c156800900ba05e469a864127f23b0c3ab81691a5e05f4035816d006a377c695407d8012033c0218d2502f234d443080cd1a561354480841b1a59019e0218d25019e0ab4004805f06960b4c16b8f3b02f2218468f8ceb09aa34d4695803301ae34b468e841b12021fac3b0806b228e05f468c81691a5d007e004801381de05e2000c0010675003e3438f2e801b3fc49f384568003003c03e8d35001a34840808d1903de02c4004834f067e00043b58d4919d5000603e8d35020234640f78081000234ac02a80b1098e138427387711a5a34c43f5841b0a7a113a007c1011a32003469083ab1a4a02dc0068d21000234ac0808d19003e00240078d270026131c16180cd01da33ac4298d1c80273494021807d1a6a040468c81ef0102000469580b101e2002477985350a7a14ec69894bb1a5d003e05b804300fa34d40068d21020234640f78081000234ac02a80b1004a002406c876910e6003c033877f0fda14d429e853b1a460f6c6988d2f00260c2433a86871a5a106c24485950bde1824a5640d98202346400f8009098e033407480ed19d6448468e40b7808601f469a800d1a42040468c81ef000234ac05880f10012032c1ad83551a4e348c1d783dd05d6003c0d084cf0b2a34c42fb8ef71df101f60068d21020234640f780011a5602c432384d100fa0364692804306d602dc67583af01b6349a06cc07d01960004695800d1a42191c0808d1903de03c40048349069a348c693823b285a0f741d7828d0a6a14ec4368d311a5e1e743bf9127034101f60008d2b001a348432381011a3203641d5807c81b3040468c800d1a420eac05bc0011a5613440808d1903de02c404080550ee21fac3b78eb7001a3484323829080fb000469581011a3203c400f8009019e033426c84d51a622194696400d800234ac0808d1901e2007c0128009001a01f406780431a4a0d2c79d81791eaa0aac26a8d351a620e946968d330c7e219203ec07d0202346405b835106ae0d2c6918d271a4a0ea400740b7801a00941c982aa80fb0004695801f001213442678d351a620d649de8f55183d0036000864f001a0d5c03e81011a3207bc0008d2b01e2007c00484db277a34cc0668d1d068603a43ab8ceb0ee605940e7407d80020cfc3274067800234ac0808d19010207bc07880b11de614ec697853d1a623b340b080550ed21dfc207819f1a3a06ec7b8400f800234ac0808d19010207bc07880b11de614ec697853d1a623b340b080550ed21dfc7d681bb081e3dc468e400d9a4e000400f80090c9e0d6400684c7019a03b40778d1d29523492006c1010002193c1ac833f1a3207bc0408d2b00aa02c407880b71cde01f44128d3109ce0d1a000c00d000201f4693400180020364690800f053200341d280270032007c004920707fd003e00681011a32019c00740db869a0d4c6928d2300860adc3dd4067801a0e940128f0f27160a8c6928d2306ae010c0338d2681b3040468c83ab0019019e1f981468003040468c80f1004e019c234853508e211cc6759001000202cc05781411d76036a000c02700ce11cc675846b1a5200d42388101200234cc23485351a3203c400f800903d234c40fb8141000239bc06780d90eba0334692806b06960afc69041e980ce00340808d19003e00240f48d251f5203bc6938f3b075e34820f4c06708e633ac69981011a32007c0048043059e00040f481f51a3a349c0768d79050634d2000c02700ce11a429a81011a3202c407882890282000466d4289820223ea033c00d074a) (ReplayFast.packedGroup 6 0x1a5431c42cb82a2100c0ba930085930b0484f42c58a2a392a161c24925650afe41c864a857b1bcc855868a8573155c94b42b787ea3c0a159c5c503c50aa637186df0e650a461c983912192358a147c54d0a92054c819428d9d360a2e44487cd07c10a26030933e836706cc0db82070b55037e06f80a68507077c02281dc84f3012c02381e084af116c2209300847744d42d8423784e6444a11ad01b1d3908ae02280a2816709cc39880b30c71086e3a1904e83f30a6c95b8151071e15342a78ea909c6083423380cd26020d34037817505b507de2bd8f5c83eb4ebc62341f38d2e388a0f8c02906020c1c1aa837a83df3a4431541ed8d320be419741e98af62eaa0e7c69d0e8616fa0e2c7430fa1068634f82672449067e34994011a8e185c886418d8d72401a0c3c6bd0f250616213862882f71bd481b417988ce193a0bac04b0082064a0b6c109206d051e47081470ace15a4621416980be0d644604165a87a50fa0a3c8e1190623842b28c4a828b31cc2e88c968287269464d4141828226cc4c98557134105060a089a7131505062b191aa822b334490f40f780fe0cd418787b681b7196430d86d5218618a206ccb7f0cbe2e12067c17b19e902de129901505d2458c0e0839e816b15c429640b3886e112496d40b18b721cca057c6990d1102b63348a88810b156494b407d8d32509419586a9218901de2e2852d08ee4c6a034c1dd11fe01ec0c74067841a17d2032c019022a4d2a031c69905f21a3a02cc4951f71010e34b86a502fd00d637f86a6805b31e439b401f99e605bc0be817480230fdc9d2400d8e5e078a005c34f0dca0e02004c4b722ee210a003c6c50d9a13843474005891e1a5c344400184ae0002001c4cf0fc21152000c001000e34ac0308003000a348419b800b19d6010c029800909ae003469980cd06aa348c04180110fca1d6c00f4011801a001c695806109ae0024066835b1a4e0d54691800b19d6000c0028d21056e07e40f881eb002234c468d8d1d1d623ae4a55400d9a6a001c69584d70002000c0028d21001633ac15b8043001203dc699828307f2349a000c0071a56018400180051a420cdc0058ceb056e010c00484c70002003403190011a4e3b54691802d1a6a11ac694803500ca1d5c6998ec30c823b7a016c02d1a62000c0028d21066e010c0058ceb056e000400680631a4e001c69580611af100b600180051a420cdc021800b19d60adc000800d00c6349c0038d2b00c2002426984cb1a6a34b41ad8ed6801b001c3b34001800e34ac030800b19d6000c0028d21056e0004004800d02ae05641d285471a62134c2658d351a5a34cc76b83551a463ac47618757003f3f946ef400d800e34ac030800b19d6000c0028d21056e010c000800902c201dc0af85471a62134c2658d351a5a34cc76b8cf904360d543ab8d271ec2348a003c00100120034059801f000e14d40ac807702bd00360028d212236000c19b800b19d60adc0218748800f007c02e800d0992001c696400d800600146908337001633ac15b804322360032003c0091dae000c0028d21066e002c67582b7008645ec69a8d3306aa19146918edf0f4a3b0c3f5875708a6001c0c6401f80060014690800b0059004600283a71a41001600283fd0005001602f8003001633ac0048ed71a5a004469582cb0009004602f80091ead001602f8d330836000c021800b19d6002406684db1a6a18fc36994a7120220f43f586710ec252d2001cd251a66002400180051a42017c05684d71a5618fc0098d34800b000c00486410c8a34d4695834f0ee9000e001805d00be3464690800511aa445c0014005a222000e0058ceb05a2007c69a800b19d6002400280031a4219541a280591e8e033469180b1069a3b7c6938ec30eae01b40b080b71a3240040fa83af10ea09e2001c005003e34d40058ceb0002002479d84c708c234ac26a84d9067234b4698841b12021fac3b080031d56347c019807d00d600440b081568007002c675841b12021fac3b080850696002414d80cf00061d2c03580d702c208aa002c00900d23484056834b20f2347c002807d046d00160058ceb001200440028161286e0edc6938067048a0a9203ec00b19d600cc7f584d51a5901a600f8d35001633ac004834500b23d1c0668d2301620d3476f8d271d861d5c0348d2b09a21d22034c00b19d601b40348161006a02dc694846d200101661a2800b19d6002406584c700b21d2411b4059801633ac0008009002201f400287e902c23adc7cf81568007002c67580030066347c75583a5076a0cf2005c0e900b234d402d80090016004c692400b80b234d402d80091df6016469a800b01b2347202ccd3300b218fc0f940599a6611cc23c80591a4202bc68f82b310f902be2398d2b09a234cc05784791a52105c22887e91d6e016469080e900b600241b58d25016a348c15e8ede816b3d1c1a4831d09e20dfa02cc0db038a11cc69584d1015e11e4694841708a21fac074805900163474004907d1a460d040a089050ee2010c6928f3b069641e427882a5016a19fc1bf4141815e41f46918d332296452469283291a3e0b141868a4281b711cc61140b59a6602bc23c946f1a3e11cc69584d11a52105c22887e31dca03a40048d23148208e479d834b09aa13c4696837f06160512057c4730fba3494004800b1a3a)))) (q (q (ReplayFast.packedGroup 6 0x271c1e389d0948715642b18a888f8b07fc11743b18f8a0ec2520caa906ce2912261c4c31e8128a603184e1200d28361cf8b74939b0f3c3bf49a793860f345c4495d9c6e32ec649855718dd241665885d1190d240634c82f70d150c8619082e491f705ac0b18cf082e735940b98cf691eb0be479a48e384ca0e8a470c40d07e2102c69e8d6c91ab138488c408181023caa102c20507d2238a462c5d716a9015e02b89d10cb6273202bc65d0cd228da02ac05500ae3622460c10f03b522f645e88c112ee15644b448c18ab6159c5e548bd92ce2ebc2b08bbc914b22940ed48a991c61dbc06085b90ebe4b6a452d1070ce122865348a730ac6298a243c4871e9222a2412c6a3104907be1b0824f03dd227629b85391b19221e04f86a51e61220614982e090ff161c7cb487d8b0e3a923c4c70b0b9e1cea10ac2150aca1e2243dc6fd26f500fe2bd8151032203f401f487588764fea439c0b50ae21d043b3841d0a5521b60a88d7e851b0fd4146486588760b3a42dc4e1093d21660ce88539f2a3bfa428c26906ea18ec25e8330903320643ea9396909f179ca4c47df88c61d023c2c19d1d3a1f7c3c2483d85e61a3209bc027003a04da01fc15103224f6401f81368fcf44fc3f3483b8d861a22412c67f20e1206e0ce85090fa71f4c1f0428d833a0a32406c6170a9d1fb686a89e08fd70fd47a847e984b2099c015408f837e023a085c3d712a1041e3f4810b0212041c5a847e99326247c08689608fcf2cbc1e689848fcb48dc5ba47e390ee1f7e3e593968fbb0e4c83847d1879e47e23ddccbb0aca31ba3dcd25917111ede87e87b707ae27ca3dbc3cd21f91eb6a148aa08f570f3c52547a5996e458465c47a396da085c4f547a1879e2ce2244c4890fdd1e7e71983288f3b4f7c57c4407880e28a410989ae8f2726c410b891c8f0732ec10b8a3a8f0338cc155835927c91dfe1eb895e8efb47545bd477ba6ee2dea3bcc77914aa0f34499477987a60f2c4ac4777a8a226ec1e68b7c8eeb091c7888f2f0ca11dc60d985b08edf040c0db4769878e2f0a3b3c113024600aa1fcc5b707f1123e175848e8ec31c348d2475f892251822fbc201110d13e601285f68993188427c44878992121a22ac58708a902c635280b08ebb0c84406400b81de002a3adc5c321991d2e0c08c388e9300bc77647418ae2504a394c34d1db11b8e26a8d988dbf138445046c980be22f235bc56d207d1ad62db85aa8d4f1a4ca00467184063aba337c05b279d1936712928a8c8f1c047c046459d364dc2320c6932639182634f92a48bef006473645e98e0217a22cdc7010b3517be2e292688bd74a1c94d45d98b764b122dfc5c721cd072633a81c88b5309ec13f823f01b9162e6108af089bb012c74944cd86964112099c12f026601349e944cb9fa61d8a203c21924bd0ff6213856320990c3609280b481b30ff45c3830d16e2036420385d109962d6a203c3fd080d132e1e38b1d07ae305a263d347226513162e2811f0b0e40f222bc15103ed114e1af86da881f186c15c865922f206121fec4570e46114c396840f07f9114e1868b710ba247245bc93d10432114a25bc5bb1fed12d62e893ca89671a7c7e5448fa8ea05fa244c84b0bfd121643b87cb07c111a63829496881f114c20784579d322d6a207c30d16e215941dac6ff242903662e5870301b2115c1da840f170d0ed639385910b0a0ed45a64457861a2dc42ae855f170e114e92e895c881f1bec1868ecf16e10ed6283830d16e225742af82192086224c1da8b1c81b3114c4ae8b5b01b2103c203c407170d115609184410a5d101e1e384071639114e06c83d70f5e2e1a207c73f211903665ad840f16f23a645c38b85061a2dc42298b7f01b21abc71d85550ac640945a6445388c61146329864f06b20faa207cb8516b6103c3328e99170d103e5c2830d16e24f1c40f88551112180436d840f0e750c361868e65170d113e37f9036861b0f1c58e87030df60c342e583b51de110ae217852a8837047c0cb44178b1a065a204c5831af50ffe0ce8f0887fb12ac5a643eb89ce1b2a186c30d0e822e1c1e38b1d076a0c343a08b870e0613fc5c286fb108e22241e38b1d22d21ce48e686a925f22dfa1b5c40b10b10c361b58b87061a490a1b5c58b06d505b637f816c86d70c344ae83d707f90c3618684f316790c361b583eb169a0c341ff8b5a861b160c18643ff86d60fac5a6858307f22d9c2eb83ff11862e1c203c3b51ddd0ffe2eb92391dde0ff63948b8687f34f4c18185aa87d713fc5c2836b118a1bfc2c6861904221fe439588770ffe1f6c71c83eb276e104c8e68abb06d22dfc52c872728362e1c5bc83c7010a2c740fc8b5a86d713fc5c285bd169a1bfc2da8b6710ee38e41f59265239a2d6c5bf83f9163a0f1c1b543f98b1a231446181f923ed0fae91c83b587ea0ed21eec6a50e650c3681590a1061a1eca1dbc5770aa10ed61c78b2a875f118c1ccd14f06ff136c327436b8aea2e1a0e3c10d038d0d468d683bb079e2fca1a3c34719961acc66643478d5a1abc66443458b721a84248843509890d0e9d0849b019a0cfe2f59344867b0234720433b82020e6219cc72f0e450cde21d8d62866b1a3c344833386aa1b3218ec6af01b50c36427861885df153c07c8fbc85db172c66c42eb8d2e394a16bc11d032d0b461e58a44859f) (q (ReplayFast.packedGroup 6 0x7e271ec3cf164d38de328865308c21b2a703c38712092a761248a8b820a0e7a482c3cf16f50f4638b8d99120a19ac7038a9d1c6e2a2c231865305420e1c23183d112661f7c92688f1007d38de38e8e298df64852703cd991c0e2412711c38728a1381e1c3865f0e321c745bb8dbb079e1e8c5938b5707ea377e2e882229b770a6c9a94db7829a0332482cd991462302c38c871d07ae085c4dc83f50446172c3c589049b532bd41704d99870e32125bbc3cf16ed0d7614c835c9b131ab436a4d8388ce1522145c3fb27660674145456b8ad61eca6bfc5df0a9935e614188429adb12743444d658d3e0dd41954d53813e171c0ef4d4985ce0af269ecde30bbe3f6c2a64d358d5a2332699c2e70d2119c62e0822503ba19c40c84d31841e0332361c6c10d860332697c04704fd12ce37e908a818712cc2e280c29a5b04142974d2b884a39aa694c50d07fd349e1b683730199349693582710eb6311a691c0bd1cc12aee17282e3138a2aea402c80503c134862e68e8c9a3f1fa41c14d1d832e064c10e815e9a37027c95f4d1986560cbc681c0e1070533f605d8eca99f7013c7c94b4da7064c52053c0e1014d07be04681ee802f005c5a64cf9802e45b2578c01715e121ce00b887289bb005c26e44cd802e13323f4c0170fd11d9e00b8766904b005c41247dd802e1f72165c01705950d0e00b8342943f005c50f4257802e095a059c01701650a4600b8290851f005c14741f9802e07e267ac0172475061e00b818699e7005c6d44013802e004a678c01727ed33ae00b942a99b7005c9de4cd1802e4f0a65fc0172489326e00b93a0992f005c9c04c87802e4e6a08bc017022d31ce00b92de8397005c0e54c47802e4b6a621c017260130e600b8f3295eb005c57a4c23802e481a5c3c01723052cae00b8f648bdf005c2f74909802e4322483c0172089240e00b904a91fb005c78948f9802e3fba10fc017043d23c600b8fe691d7005c72a40cd802e0332473c0171c7900ae00b802a85d70f741758aee91bf09249ab4831823a07721fec42707fa1bcc37a88310c51236680e91b891a7159c0b648d18d2e234245cc8b9213d23463d88e2b05ce1a2a467c6a5013e0cba466c7511b6e1b5a464c3f1256d22ee1748e2a91732cac41948b1871e463434548aba72203841c048a3802e3d4c015489f879e036244dc57120a922562dc8f7a903b1a6439948059fe6078a219c4331d45180e00b8127262d0d26075834907050f4655083d114a914e608081588a3f33f40bb8d82899705ac0b38d028467141c227413d901e3c7a061d04f02fd03062db853081731aac96a40618b2a127a02fc0a503b5017635580d880b714e46c94031813e1a94198402387ee224a00bc05d00b6180c01186fb078e0f541e79117117622ac01888cd002e228c08e92b3031e064c13682250aaa15ec469813d119e2e1c899850722e6370200bd11700460f1c30183cf1176005c018c587024a4cd200bc02303760f541e391171156180c06080b900ba016c4668031032a08bc02f805b002e0b82018c1bb222e008c1e3860300ba016c2c6857b027a08cc4678217031e041404840238996017c02e802311920eec46c83b90186030440e40238996180c030805d0062008c478857b229a23ac44a93348063132c45883c3070e2362011c4cb00622424301805d00b6226c2aa85870b1a239c09e86ff0a0e008c44f851f1009227e02f805b06be0d9c16d82651171226e26580311212180c02f805d00b64cd40ca8105024a08444738507004623e49db841311720d7c13282da8063132c44d803111e1226e301806100ba15ec2a74895823a3ec2018c4cb0a6a00c4030805f11361c340118903070e236432a83c3113e1aa435c88b111fa1ce448388890c3a20ac44a4805831e08447c0451f8996180c0118105023a147c83388050fb6104a018c4ff0061226e2658023113623f49758d6311ce10942838dc109fe237a44fc05f00b60f0c1dd88b111a2232244dc6fd1cd2186c2658711112a22c41e183cb1136236244ac06100be016c17082490c5a109423f84ff0aaa12d409e46038996180c44a83d7079a226e44d88c8912b132c301889f079e226c44a48f980c2016c3ec87fd0a42109423f402380be01741f883b907ee236200bc06100b6008c00b847f09e61844318844a91d7017402d857b0329225e095931a8c07180c1e383d7112d180e46c83c5113d132e88b8e651d3204f430188eb09960f1447c44cb9d32308c06080b900ba016c2c893690995308e7328e990061307e29c8d90982f186c32c8628945701345154bab85f20fbc1c7820d1dea401a5c3c7070e12233a5c2c73116f12dfe3298f730c9d2de6344868f06aa4fba5b8c35300412d9e21f85850e421cbc2954b5b8b8a14ca5a6c0fd09b92cf611e863496733c4419548c5a45223145b04b2b8f6a431a58ec19d111d2be622e864e8cf71ab433d436986c20da4585453d8dfa1bfc632453b8afe16f42994147884e43420a0c147028114e629d853d0a72381229dce070a76383a16ac2d5078e0f0c54742d594ca0f545e542a386b20a8a062c23d05aa11e4062838705460d6457c84730c9d2be623c82d5047a45241c380c495e31d9c2974abb9e220cb2544c2250b82077252cca5917ce0f545354a59878e0f0c5504a4b94960f0c1ea8a089497) (ReplayFast.packedGroup 6 0x36623d1c58720aa3ab49e940ad815a03cc71140ad871e3454056870501e6241c3d1871d023e0e1c62a8db70ba20f3c593858700f60fd40cb821104451e8e38e8907015a1c140798db70ba20f3c1c387a3164e0fd41114db7879e0e1c5ab49079a2a241c62a4d1581e636640798e23071e03cc6db8d1501e636dc1e78e71070e2d22738cc55015a1c140798387164e2d5c1fa807b1b031744283902d1092088c082813b1b0126364d58563131936de0798e2318aa0acc03d943111e102b607980ad1cf536a621781169af30f3c95440f381e6196c05683cf070e4aa2079c38f01e534be1e78b5881e71c741e78c55056601eca1888f102c2196c05683a51a5e0e1c5b78b5901e639345a540f38e0603ca697c65b015a34bc1c38b6e9a5f1c0c32d80ad070e2ca45ac89ed07ea174410b8222992b10bc29748f180f615ec9ec88f119b13156056838718aa2ddc331949098ab196c334948c965b0e441524821a2e23252403c3bf09be0fe22a1c52d08ee14c2182c3050d190fe62db823a815b0e1c056415399da14bc298856d0b6e17b2056c0ad165a0acc0a983f910421afc40385430ca5208632882a10a870a7c2c384ff03d617b410385b70b624f4c82a84550226325a1fcc0ad165a0acc1fc85428a7f067498143f98d72161c27a83f9044e201c410853f188520862c38071088211fa403c45d08aa310a2a1c64f05662cb40568543029a194414f858708ba11cc3b381928a8707ac15086508a7f10bc211415388c615b42a7815502a61afc0f541538ada278c231854f0ca213fc0a944059af2077a056c38701590f46226854283d713c4202413fa0922222079c5d10df621dc43c8ef1217238e4403880303d603cc3b040ad98aa0a8415983d11a5e115c056870302c21c5c1d284ff09e2140c06681e52406495490585d125fa17f440f88210ffa202c079d47f0a0e345c079853f0a8204fc7389492815b13fc0564c55856613fc1e88d2f08ae1c5c90192551d62482a056c0ad14fa19a4622cc4518a929f653e855d150102b68e185590ac602b2697c3d11a531c5c1c38c2685eb0bd41954b2b921e2caa08cc12d0231322e2fa82070b61319e1958d2f06592cb61e89476937b08840ca4153853e05e40a9802b121e16dc72d490fa80e14b23e2c7310e5e1baa1e8cdbb056613fc1e8446188c225442b08b4288c315642b38952880b140c06643d1879e10141e8838726450f461e7840507a20e1c97243d1880a0f3c1e886fb0ba215741eb8461070e47fc487446191de0e1c5968950880b23bc1e783d105660a6c37d839308c201ec1f894311b360b841af837504922bd420287c513d22d1c55a833d10fa2cda3e2c6fb0e563bbc3ed85d10826085c4f3472989021ad21e8c38707a1118614d928507721944272814d0d7e033450f80751b350f4615983d108c20a6c1e783d712a63ac44ab44618a2623bc14d807b072650c46cd82e106f2092457a846107e210148a087290aaa1f140cb4729879e0dd41af816105361bec38c8729156a27a45aa93c7067a141c778872b0fb240dc2ee87b5082600de01b831a8e533ac44f38217278e4eaa202c38f0e5210140a68e6d031d118614d9285077211846db43d187ae0f4414d89ab1d6226621e8c8ef053601ec1c98da905360f3c5b68eb116ad0ace1598d2907a1241e2b6807b0e823a2c815946308aa4f6422f845b0056348c483829305c5257e22d854e8b9b10bc01542b387a219a433285cd1d6e115c15945cd9b760ace1e8865b0cca257c4de83d10cca257c32d82b31916319c9e085cc8837089420d4e55820a113a645c3d10cb619944af8c8b0a0e1564159871722ce13cc618495f8e2e39541eb8e9b079e0f44332838712bd3ae607d81b693e314342eb89f09d373a6c15949bd87ae26f2159c3d1056634a61c385cd879e47d2159c3d10cca0acc1e783870efd0ace15983d10cd2199438b86fb1d722a645468ebb1506161c1e788db0712049453b90551a52173454a4d298b0e41546948a949d770f4433486650e2e085c1e788db11260fd41c48a769d730a6c477807b0726366c1708e930fd239be077838085670acc7374eb787ae24e2758c5070ba215744f84b2d8b8a310c220901693e31c0c3298651089a1aa429f8f051c490ace159838707a219944e648c1918232042b089b0918315a42ae899e856723bc14d83d10cca01ec1c982e115ea0acc1e789f085670a6c1c988ef00f60b843f48af51b363a4c1e886652276397c15990d9071e01ec14d82e1072623bc57a88c1077204ec1e78b73165a2d741fa940e8567047c1594eaf8ae6054403d93d90442239c14b83b9071e3afc1714e918ae601ec11293d89c0f177c2a443d187a2381a08cc11900550f461e88e9082db141c0b643d187a239ba756c42f0ecd0f461e88e9b1c450c5e0df83169d3723bc14d807b0726366c17087e91d2614041c04e93869e1942748c65f1cf70e1c5bb4e6f8e2e39561c38e549cdb046c62143d19b320e1c1e84e41853e194a1e8c905070e0f4271ed29f1f150f4638b83d11ca9230614d88ef00f6366c46082e087a30e3c32f83d116ee514403d8d9b05360b844778e3d1c8223041dc813b1c9a0f3c1fa8b57281e2d22460cea9069a1ca478e8381227623043f44e69879e2d5a730c3cf13d50f461c783d09cab0f3c46d4e418af6))) (q (ReplayFast.packedGroup 6 0x16ac7ed92910aa10c5e2e28e8b180d051e18b81471bf23bd644b8e89888210bc6234df9828e0c5c0568dad9c9a4682603c4630ada0bbc57d4c05823a0e3468e4bf9824e09ac6234bf5a68a07aa587c33f272627ba4fec14f03ed27d60569286828f13fc0a342d780f60b5a38cc11d28b1180e1c68fbc828f1c7418b89f509ea051c34d8d6323163344212843104da13e438b80ad1d124a8a093c3a3024e311a0a3cb0f062e05fc37d88771c721c640a389f5015a180c1358c4708ba193c3548739171e1d846fc46038e3202b41d189fd071611743014b0f862e118c32786a90df605fc43b8e390e3202b439c87370b960f5c8d8801093fb1bec0bf88771c724acc32786a90e720f5c008414789ea27d418b8717015a1bec9518c75234207d49ef842700f63d0c81a8147042204140439459263127d618b817f0823333c74d8f1d0821275614c81ea8eeb2fd45fc8c05227a301a208c3c70df63bd477b90731e0d0f062318f5e862f0f0474d84ff062e1bec43b87cb0e060f04056871d078e0e245008a0513aa27fc4fa87eb256a405417492730b9606648d189fd090216ca18bc4ff07820e24791871d1e3e0f04056877508020f5c1e38317081610446d68f29161d36b6116896312e624fc1748dac961f430412484f5161d3ca62818f209e4702b41e0838906be1c7418b4f2180f604942c38197032607f411743178df60f1c790884710ee21743ec87cb0f62104c10b8b9117b62b2480a82e9062d3c868e28df89bb304946ec4f1f815a1c5c52584ff015a1c5c37d871d14b219a41e391c514d13c760568f270cd23402787c3a307162dfc22e81189e0f02b452f866917252c3e0568b0f0df621e43fa884711122b0c5ce8bb9011a456c3818f0f0e712c3e05686fb10ba20bc38e8719161e3c1c5f1842722ce1bdc3164f0790f21fd44238889158e2b2c39c808d1e1e456a587cf4317450f060568f071efa358c21283c1078e1bec58789e121a62aaa1e0c0ad07823c1c8c592eb049202b438b86fb258e4a8a783c3cf015a46dc27a8f07079e0f1c78e45cd80f6118ca31845503d248642e64f1d815a1bec5878aab10f21e3441180ad0e3a3c7427f92349e3b1bec10b8d3b256a416c0cc85cb077e2c521e0c71707821fb278cc17505013c4e2c393d29e1f19e42564f079e0e02b49244f07879e3c1c05691b69e0f02b427a83cf078e1bec5878b1915563c1621390d29df70f3c5554ef7815a2b2c3348a3c9deb02b45f1866914dd3bce383870917893bb61e38ba69dcb0f1c53648518d3e214262acc5506553b8e35494108e53172c3944ee187f2415276fc10503993b6e3528fae9daf0f1c8764ed58e2e0d42769c26d25653b462b885c3086602d63b380b49d9b02b48d04ec5840e17d2761c3c71a513b065658a0121a62e9275ecf270e713ade1e78b129d13443c6104e7d8b6a1dc271bc3891c0f1dd48524d2987ae25ba667c0ad16d1316e01e81e293e302fc1c0495ba38e0b7a48cc34f05c511c621a894288070dcc03a82e4854b41f415240f381e6194a1dbc1650cbe27c2150c151076d02b605682a108060f3c21f936708e24c2c52889190cbe2d644ad856128f638a45b74919815a0a84201843f26ce24644e68a51887e161c73e4471887e15b473e4403879e0a840568a511e5a09b4667865f08e2100c5a5447194a2316c667865f015a29449fd842505423cb413683cf08e234a45ac4ccf815a29449fd842505423cb41368919079e11c47038b4e94a30f3c48c8a51199e38dc32f8387169538de1c38b4e999f0e1c05682a1079e2944667865f08e21bec06c8b590d5a156428392d3243a4c1455c4e0796ba34a62ac9336999f0e1c1e7891908e22d742838a51199e1c0c37d90bf01b1333e1c38b8098b702b415084038d2a4fec14d8653083a0e4c2014a5185424c2c056477f9f9e4a447034471815a0a8423889191b7634a413683cf0efe197c95449f1a876316c2b4899091e31a5479693fb0726506c5738cf3071e2de2238c151054202b4238826f0af6198e2a7863188b6310a238c2a100f60b8414b88f0889b09bc12e802a880718d4573826f00550a8605682a128f611c2150c38707aa246471b94771a5202b433186a30806310c694804b015a198c3188ccf08e2163423f844d0d463df434a840322ea13bc280845702ea065c09d86e9044a0a841c78fdb28da1c7492a920b13e23a244e4810d14a1198e69480ad0c6610c40278c4288a318dc23b86350e621cb431b8f2d0c3211ac2284471870e2464238866308e2246471bc3cf14ae197c52d4d299a5218dc05642a5854a0d2c1954d299d6e02b2331c66b0cc60f3c5c04a7d817a032c2824a43948629f2667c63700e20314329845d188511c605684710fbb1a8c33f87dc88e302b41bf89191efa3aec34a8505017a333c07680e91c6e193c238846b0c6e34a41c38f23032d0dfe26b837e9d7718cc75bc4430862310a085c3cf02153ac610e81ea9d5b41f4979868a9d371a6c31a82771ac639ee2188c469ce324243194e238d7643e26dbc57b28913666281847908ee065c0c98d230dd126b6062865292330a4405642139232084c10b89ac9a2b4d240454c55938a0cb227ec571283113b627e84ed01990ace05f80c9045d02b615984ff01592b6e1fa9264920f120c56d40f3818a11fa056c0f3015a) (q (ReplayFast.packedGroup 6 0x89420b4aeb98d62bac88f8bfc8d9702b40a386ca95a32fbc0bf8ad105d22e621c2c42d17f10c9619283849ea3051c0568ed69e8f15b47a2c4630c052dfe28685d707fd202ea2789b88ed315b44f143d1841a2dfc1e846cb9e8238b21e8c0ad07a21c5c365866514b11b2e0a38f4707a33d140a38f531ea216340a38f530df61fe43ff880b0d96199403d80ad0e3a0f443b44f5388c613bc8a74f519e8a163437d87f90ffe202c03d871d028e02b47a786cb07a351fc68b8105084a064c23f813b07a13d3e1e38bc89e8b08340568f451e823d2e7a48b3496ff3d247a08b7e9e9309dc9474f47815a38b27a0cf411cf64d9a7a2ca310cca02b48ee8a310cca02b438e86fb078e47145eb4abb88ba311a518c147015a28c4a2046cb878e1b2a518c147015a28c41e38aba94631bec1e391c517b928b6518865f14593d06137928e9e7f177c4f14f3d94a6158c52644118822158c2b48966896f3cf425b8bb29e7b158c2ae8bae996b2f742b18bba996332c432d8cb4946328d432d8a309e772d2c2ac8b589e6f0d9c19e4f29820a3c762c690229e1f2edc2ac8bc49e0f02b45f2865b17d508361068a1d079e036405683c70df64d6c5554ed58ac63b362ac8b54943b02b40a38ed48cd302b45f2866914e1285650a947f14393a6e5ee855d179139e623181e9243210b421e802b029607da667cbb50ab22f0a657cb730ac62d3a55dc0ad0d96158c5ee49d78e0e1c245e4420d815a08345b4495b832e03e40ca420d828e506c10646cb815a2eec3328bb4864f136c365420d815a1c5c1a8866518e9051e10689d71dea02b40a3832713ae3a6c27a895a93af275c66749f58ada14ba4ebc147064e506c6574327828e083419389d7157609c44fa8b39988e10bc8444abb815a3c3a107c401045a083a299c441009614ca4ebcccf064f13d41934531885604bc015842f0a6110ae2c3842b0a590c9e0a383271c0e08340568dad064e051c281820d13ae271455d442b8b0e10ac3b34abb8a060dd434f8f1d18aa1f1478886552366402a4ebc3750d3e2ce2193c14709fe08341938f2901861b8457c8c22864f051c2818375041a1a7c7838845064e1fa422e842f0846089c3d18e79018121161ba8ecc841b13d44228f37041a3a6c0a34845828e083455d884513ae3cde0a38845041a3cce1ba8265214a3c4416e4f3188c633c25fad0051041275e4eb827116ff02b459acc4708ba2dfa4ebc147015a0e2c5bf860908ba026462348458712083666781472836140c1068cae8d7f2db42b18b48841b1c7410644b78ab22f02106c1470d3e0dd41068b3909e212dc06686bf05320c8417144b7815a051c38b869f06ea2aec59c8249018e12dc2dd8bf5034a08040ee810518ea4a8c9ef89d7235d12de0a3869f06ea02b459c824916690c8623980c50ca90836278820d019a1afc14c8650841b051c55d8f290642082410681ff011602b4611845d084611e423b819523410c8655d81a3028e13fc2788f2906ea1a7c05683ef18460b9c22e864f0d521b8425b84a3084611e4190884506613ca604c81a09577140c55d484584922112766c69f23a53a6ea0e8774957713c40a38e9b10a22aea4adc3750d3e256c8524abb9d362aec7664b3996720b72766cecd1ded256e719826512b53b360a38f291c0e3b32794c3891d992aee0a38e9b00f64f2465781470d3e3a6c1ba84f518aa0b9c03d93c9015a3ca41248abb0d52211638b8c7525464f7c8d7884522012aee79481471d362aec34f837509ea315417880cd00f64f243e28af90e3a12847958249015a2cd638b8c7525464f7c8d78b3518413ca60a38f291d353cae0d785b09577051c74d84f500f60dd434f8aba9e530dd48604f2396720b7a78ec3750d3e0cc41968259273d3c1e00d825927b53a6e0568ee509fe3a6c66783891e0e02b438b8a590cd20f1c5344f079e3a1c0c05687170df63c3416a4e9b999e3a6c05687751de7118c5bf46c78d8e0b8a772ce9b16d12f661e38a5e974f1bd4384870526862f645d34c45a38631125ecd16717c12b363828ef28eeb02b456641478eea3a6c0a344f984c639c40138c86882325b42b38bb2828b05142e79204828f1dd4208869b09ea02b40a38ccf19a2009c27c86fb163646bc610890727bd1dd62088775028e393477b498d8a12426a3bac775028e3bda0b2c1650cb626323bac71d082202b47728bd9256609ac0a3850300f613d40528719043a084427f817f04923c1c08e86fb09e207ac50f82e306b21f149a5819910ee21747a187cb105e0f843ba471980f6047438c93189e3f4a44181847e9e0f02b46808f058cb62e52208c4ff08213b960a38cae8823104497581471dca140c2088caf1e423bde05683c707ae43aa657c0ad195d3b9620892eb17b302b40a38acd8e2e2b32208cbd90822051c05683891636196c63a869b072e3342657cc750cb62c6e1e383cf16352f6620880ad161b0e245b44acd94b202b432d86691dc928be84b8b4a94072f642b18bb688231c7420880ad028e28bc50183c70d363344056802700321bec4238889079e2b3482e86b3188e0362566c3f5071a2c32501c6fb1bf20f1c8e28a02945f13d40a386fb108e22240568703159a196c68087390d6628bc8e28cae959b1bec77683c717c22b345db8f05140537e61e38bd8931b516c4c64c078b5a) (ReplayFast.packedGroup 6 0x8d409e871706161fb41e783d503ea4f7c63a821726ae21ec01d84251e26161c61084831fea165c1a0823904aa14bc3ca81050f4e3a7478d4dad827a36b46cc4e078df6217441785630a36439492d4d998e2e07d49ef8c7507fa4a8a11bc125046d35a611a887f824a21fa692c1251a49352e41587fd1a3b18a437b85208b87156446c430d8b860c32678c5711d4533aea0d9212801300247e74c078b6a177c1c48c06997b1c5c0fa85632545321e47e9421019902ce09280b296e33b545a1855d168d2b4630e912b0c5108de2229128816702cc11b8d4b089126e603d93c885eb00a41ba87e90d3e0bd2208d351077d08d656883d7078e2dc411a896708221c5c9f98889079e252c2f5838902f213fc4b18971246625d211ac2350e2e46847a085ea846b0f1c1eb8b710aaa04f44b78c871372468411a856b084a21ea11ac9110df625b410b887b084a4f4c297838912d6041411a8962990f0f1c1eb896f078e0f5c5b889690aba25b42aa813d18f721ec21287b29373197c8d049b7936e26e2638c9510ac6255a5e9cc0517a52dc65b89286869300c41a488ce980b225c21b89d497bb11c44ea4bd39ffa33ec44b40218d3e02f41bb80210655114e2298030976f16f4a3c4baf97764c9c5db4b71a34205e41e3813d1ad60f5c382897096732ecc5db878917612c7e661911d19792bd63018aeb88b6311a568c3c727752aee136946893b30d2c155415d8d36396202fc15d11fe4f8405d81fd00bd22ee4ec88ba889311246234a2586963a4a50ec7010fed106e2c1841a87fb158c1fe42eb8b8e0baa474c5bb208d1d7e1a68e5e8ddb16e43af45f781da17da29ec6fb0a79131e1f38b7081ef158c26340d581aa03da0bdc6ed02f5134626888e893d31a64a2f49d7963635a24eacc87024d1a0646786811fb1245e93689170432289245dd1b513d1201e0268fa68e1348b476b465f82563a1a0e2c69f038907a614c836d05b505e60bc8e3702f207a41e0c8e3024209941e0832709ef2aec32741e9871207a21fcc8cf00620db418443d187f212840648139100d07a60f48179070e04f437d88e3020a0f4423182ef0aaa35ac37a8709206e13da1e8c38703d2197a1e0c29906da0b720f4c1790e2e07a42798edb1c0e1d120f4c387071a07a409e88bb0aaa25ca0f4c4630ada3ef20bccf41070e0e240bc84ff03d10d76135905e83d304f44eb8baf13ae05e41e8840108c607a490c84f51ece0c1c278846303d215ec03d83c12046526c6cc8cbf19d6287c1ae43c188c615ec0908cf1078227524ebc3d11dea2b42335c9ef22a9197e09e89730e2e2f221e8c3d109fe05e21e8cb3907a205e409e86fb0bc6155450e84f510ba0f1c41793bb213e4394124842507460e2c33543d187a2178e09e931e87a3155409e86fb10ba0f1c41793bb1a524394212865e82f30e1c1c4817907a20ebc57593c113ae04f437d88771ad61f2c2f185591e9d2bae4eb813d1ad60f1c74d43d1870e0f422f1caeb17750f460bc8ed68733046457a83a282f30e1c0bc418588ba0e620bcc179030a01ec08e838d075e1c0c68e8555163d06161c483d1027a1c5c0c283c7117a178c56091e9159d178e09e93bb0e2e22f42f1418587a22ce42b98f4482f305e4279813d030a01ec0bc858d0df6211c42a8bd308fe1404277845d0db60d7c86082e304b609ac14c802b019a08844ad4bd3830a109437d884710aa04f436d835f2182092473583c71d8106160bc84f307a204f438b81850aaa3d145e4c3c7117905e61e8813d0df6211c42a8b39175e118c0bc84e9229d2ebe38189651ad505e603d857b08c611fc53e83270db605e41af844b04d6430259cc6fb108e21a409e83c7082243724fbcd6b0e0e1c249848baf173e0ff45e14965878e12da469c3c70821061637d87f9105a211c434871f0de61bd438488d309ee061481b8965021227da469c7090dea2ed44b788d314010f4677a83d0963f04f46b5448b8916453a45dce89071622ea1e8c3d127822b460928587204603b479043d187a228c6744915493df10bc08c8cec87a30e1c09e83d11e8e25ce6b587070e120f5c4b443d1870e0e2c2aa8ea507a2109445dc52f0cd74f4c08c845d044e108a32fc46305de14ba1e8c3d11e8e28721e8c6fb078e4fc45ed856912e5083698983eb13dd04f6106813d0cbe19ac1e883c7015a3d047a58a6c87a30f1c09e866b0cbe19940568be114d62ce445d858d14620f4411282d718e928c645d8b392782083245dc3c7027a19ac056866514d62ce432f8be10df62f5c51883d110ba1ec463a8be328ca4acc1c48acb049222ec5c94a3194622ce409e80ad078e19945f1865f17c21bec5688bc318e204946ec887f179e2c7c5d24a3196720f1c09e8665015a158c5188bb4967302b409e86651d852b462b689e30b963b3a518c20d08aa2ce250ece8318f5281e3568760936f42d44db46cb997e1c62334c5731e7d17362c6822505ad051e9a982a326a904f60a380ad0e2e0d440a380ad078e1b2c5f28f070cd22fbc50e8f51027a51945fc8ad108ba51ac327413d828e0f1c36586691ea202b47838a1d17ba1bec5038a311bb20e242e6887717a62e6409e8bc88d97051c05687170d960d4250eca1d078e3d442c68147015a1b2c3348f07278201ec1e88f53180931ae396832a97fb0494850441780f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28cc6518c0d10b22f9a3bfd2010efd24762a981830a910a26026828891bf0e340ab48cb8372505245ad0f9066922a61008ef8913714ac398863890ff093c19e4827809a107c62348079342175c4d447f78926311a3c3c6c305321a2424c80cc800f001c345451f86aa0c021d5c3870f0d0e9e28f83ab074e364228fc8b51ba9132e265851e8f0f4efc0c9477f947231b4609881b195104c6013801d02611d4e7d383a28de324449b2891c8c131a8421a8638809b013402783a2828726940a145e397f60ba457244fd85d22bb20a1cc810bae050a208c0ed0a090b0e40383a2846b15dc0a88d7e83df15cc3bf417b8822107c2d8417982f635aa00ac4fd02f20f1c00a82c282f300541e384fd17c607bc3818235027a1bec1ea8a6f278205e45dc8be9201e1fe441682c5858a3fa20f7c3c7002a07bc2f184fd07aa2aec53745e383de0f1c00a8bdb046a2f8c27e887f1772158c1ea8a6f02f211a45f441ef878e00540f784fd05870f547a08a6e83df00541e38ba9016628145ed8235027a1bec5f183fd177213f409282c3159e07bc44d8bd10e561e3c69d8389172d07be11a83c7002a02cc5f184fd058604f45ed8bc703de03d2161c13d17522f6c1fe8bb9024a238c30440b3878e00540598235044a04f427e931f07aa155416b8a6e81670f1c00a8235016646bc1ea8ed314dd02ce1e3801517b608d42f18bc71d162ee42b180b317de2f8c27e82c3232d18261ea8a6e8bc70f1c00a8bdb0aba04f43838d6a816700541e380b309ea2ea2059c3c7002a04f411a80b31d162ee45ed83fd17c613f47698ee489fb00548d740b3802a0f1c5e383c7002a08d40598e4d177102ce27a83c7002a2f6c2ae8707027a1c7c43487fd1a2e10945d483fd1ac62f8a00ac0150bc602cc09e86fb1e8238b44238855111213f22f1c015027a1bec423888910aa1c5c1a884fd8e061ab424680f788161b5a00ac4ff0029008601080a30c1102e60828752816703dc1e387170df602cc52c817917c241dc1c48d008167005411a80b901ee02cc1e3813d09fa1bc2162c6fb058a35aa27ed35704920e24959887b0df621dc3e5861d074604844548de30496178c27e46f1827a0f1c05986fb07aa03dc11a935704924acc00a80b90aee301c1c488770f9621ec30e83a3020a237c38d8e4b0a2a092e4fc8b8d176206749cb40b9817203dc12580b3078e04f43788ccf1ad51bc61e380f7049602cc00a813d0df635ac423887b10aa0f543788a6302f23c3ca1184ff17751bc62ac8427173d03de05987172546005409e80f709e64f7a2cbc707096f15646b540f798ea109c43d40b3802a08d49e08015046a04f405940b989e60052059cc750b0631ea00ac0151efa02cc00a83c7027a1c5c37d80f7096e211c42a859707aa1bc4450856302f22b2450180b909ea32d2378c0b301ee1bec423886913f604f427e8597816603dc1e384b70df60e2442e8841002a2b0c5c683d505d2298c0bc84f5175d12de07b80b3002a0f1c11a813d0df612dc2cb8bd70c3a21ec27e88770bc7145438d87f68b2f08d41e38015016603dc09e84b70e2e158c27e8a5913f6238ca32838910d204140908a0117261e1ca428c470dda2f3a27ed3571ad6092437a8e55074512de37d8bb307aa298c43c88e328ca0e243c68105024227e45c69485188e1bb45d840f7816635a400a40b3802a04f438b80b3096e07d495180f7084a250a25bc0b3078e08d409e871718ea07d490992a310f644cc21287050e0e2c6c8548eb68893109485440b3802a0f1c11a813d0e2e02cc27e81f51d6e10de38380f58aba35aa059c015078e1c5c0fa80f50aba02ca07acc75002a0f1c11a813d10f635ac212870719e23ada059cfa31d6d005600a83c70166178c65e871707aa3d0445040b3802a0f1c11a80f5024a02cc6028389086e155482a844913fe2e8c5648bcd1722120c0ce82e90de11126092855d0d6e1c5c7a082d4886f0f1c11a8015027a03d40928d6b049615c429784370891092e383871705aa05e456640f58e2e1bec9ef88790fea03d4262843f1e261fb46108483095a023477d40f58e2e33aa00ac3c7027a1bec2cb885d0ff22104435882707aa12dc29a89fb0c3a4d5c43d8fff13ee00ec1c48a1114322b140bc8acb0e36381c72588cb173a2b0c07a84190496425400a4acb974e35aa562ca6914c20ff45314a198b2e1bec1e3813d176a1fe4435882713f627dc1ea885d105e21e43c688df14322e742b18ba29433515c4fc8bb31586085c50c49fb878e04f438b8a590f4e05e48748be093ef165c09e83c7104e0f5437d823510ba1d4438b935704920e8c08288df114205e44dc8a03284632d246fc3c7027a35ac5d3817b02f2298a25bc4b713ed209e37d83c7027a08d42cb8bb50ff221ac43c878d0e2e04941c488df13f628045eb8ba514b22b2c5c981791a762f840ce90e9104e2f3a4fdd357049249aa46fc12511c649ac46f8a5883df1c1c37983c7027a2b145668bc3173e27ec0f7817914c92ed62cb83c7046a04f437d811d10ba1ec41ea92b3071209249ab8b9314d6238c56590731717102c8634a11971a2e445c983fd17151e9e5088bb48b2f04f46cc83c70df636b443c878d046a04f438b85970fda0f3c0fa93df18ea085c555887b011a10940e685871a59165e1e386fb1b5a217442088790f1a) (ReplayFast.packedGroup 6 0x84c1db89bf0cb2270a1dbc66510150466605822d07422fbc08c40d781de02c413681a1179e0044200822d01ae3d140a08db11c221e4c332897481af0edc07780b10342035c2c943b7816209ac1db846681af118c1358265045a0e341d08f0b0ca6193c14c820d17de33bc08c406d9c1236d468880d700da1d5c3f084771bb637fa1dbc0ef0b26118c0d080b104d6099411693830cda0e84329864f1c924c4c5d38118834302c4200826d01de14f4135822d03420b6426b847d08ce054c5d48daf076e28b427d87ba89af02c416c8401045a03bc26b8f45028236ba26bc0b1018a11d432941a1880202c4135826d04ca08b426b81a10ac219b4265831317e915860638bc30d8d135e067846782022bd40ad41a181620994200826b045a03bc2c98463074216941c686532706055c16980bb01420684161c1bd1771068611688e10fd502c611680ef07460e241c582c30ea604142009367008a01cc23381a105ca0b841b682ab01623a64393872327c21554396832f05ce135c008856107be1f54395866b8dfa245c66e456192fa25ec424897889af10041168bf51a021bf4423881f07ee1fac5c7816d1d3e2eca10acc0102da0f145dd40b185ca0dcc1c484010e8a0854008856108fe118c26b8505028202c45da456180221d149b385550b26118c32786a909b614141ee85b9179e4ff42b0898512ee26cc14589a8842b08b410a847f019e118c9f042158e8a4d9c29e82e506e60d7c1c4859308c6193c35484db0a0a0f742dc83d71a7e08522b0cea70a4f199476b4525908e1fe444487ff239a27fa233c07326ce0e24200822d05ca0b841a582ab08ce4f8429280cf0e4e00440a08dcb1bf636c47088627122d149603982e505c20d2c2c987af1cdd119e231800b0c9d04b609685f31ce6032c5d7415387ae341a096c0c701762eba077c0ef04b619ac077812d02a50c4e6808f051a0d083e30d8bda825b0e240778265025a11f42b6838d02b6161411685a51d1244a4060876f023104b623e856d27c214940778585025a09b413286e705c63924107904f0d261b84345420f880208b400a8c0b1a0e2fd2096c12d02a603ba0b3c0bb141d054e1d08e890a5d04b674480ef04ca0e24200856d071a056c1d085850aaa08b4136912902a603043b781190b4a11d4062865302ce340468389710cca251a08cc401002230b2077c38b01de3a9418988450cd63a24077831307121c9c1d1812d15ea4f842338ea513b601e41c593d30a563ae42f68731041e474c197811906da1dac184845913f2108a233c22d0802033c744801127a617b44d18db31dde4ff410b89b286270e2c335838901de409439383a3025a2bd41898e8927c24f4c2958eb90bda1cbc1078467110607aa233c5ed045a100400a8c0b1a0e31e45d48ce51bfa373431389a486273a242338ea500f20e240968af527c208b4054872708024f4c2958eb90bda1cc410785611c9223dc1898bfb0a561cc49e985ed0716059c14c811915f21e1c19343139582340468385270626199446045618bda08b420082dd07024e441a78651002a302c68381668a4f004468389710ac20f242b48bc088cf08b4752812d01521c9c1c4840107163a2408c8af527a6119c75c85ed134600446d18db31aae06fc9fe40ef874615fc2c2856d0a4e14949f080ef144e0dd434f84f523a5289e9b3822d0aaa0e2420087450e660f7434c80151a0e25d45fa8ba913b611d45138f110b1e0ca2513c0150ca6289a4bac9b31342323c25a40ef8746149423e8c0705ca03bc4ba4a27944e318c62b4a27944e0f145f34c63996e17446464c57996e2fb42448a3692eb0b84172897386960e024b8c9731a0d25be4ba89711c3e25ba627cad306ce2fca46fcc6d20e62ffa0fec1fd11bd30b679c81bd27f905f60be8d9102d634320bec16f02fa33da610c68f10760c02605c015002225244c289bb13821bf48394c078dce0b920b3cba91042059a233c0cf27c23e0c17780c70176119c5d74bfb921a268c6a18de882cf364c0b38db297eb2fd40bb816719ed2fd66be816b19fd2fbe1c48be9988e07c45d34bdb8dfa49ba5ebd08527f92f4671c9152979f26ec1e3896e8c831a4c3208688978f009c2db849d0ee12f0e06380bb07012ee61eb83c51411084e200822d002236d43c989171c3e084a5dac5ed1346383a5d7c38128892ea66ca81671b69103e4d089b3132626ec4df8987081e270a5d3cac3188d2e969868e7f05c52e8e2468acd197217446484b9f884e30f25cec6ed00552e5e61685631835208641081429727050c3328bf4800f2b0c53e80069673050c7774b038602001a572c49d1cf92b3e778870f25552b366478ef09037247c40389a91326206c4c24ac98ae62bd2562c53d29412b0e2498fb8957715b4217845b08fd29be99c85ac864301e43618320945b26fc6348565196d1eee3dd89c29433318c84c8ca09423126c7ee4a05999632ac65d870b24e5280e2138c6e94032ce462b93b3189d27fe653909918d127ee32c8665146e2fb465388591821208641081450cb24012410c1450cb2208210aca3b18de32ac60a89c3042a32ea4fcc4990a09251e51686fb0286202c7508cb0928b2c2c6668c1517e642f4637493f89b641aa486c93f121a25044a3828b1289049e0938271188d27de5818be518c6330c85e8c0a934b)) (q (ReplayFast.packedGroup 6 0xb8c3708e490d15044605880a100f6014c136853d04d6096c12487eb0222311c56080270312062e3208c97084211fa0c4cd010a7a1fe44168189172a0c4c45641898ff220b422e847f084a434c735862d0cca1bdc5cb8dc11835044668087eb0aaa15ec8cb87031ad60c4c623845d025a4f1c40481111a8e1ae47248654825b009c24e87710e623082088cc011eb6050c28683ff0a820ea45cc40a98dda311a040c6971f72147c34440538142014c1c5807b05c20b941b882ab0746048437284f680a702841d181110162100402980811a0e02a44a24111a55e4302054cf410a7a211c444838b060e0e8c09080a9030a311a054c3470d8a373c6f58d5b06224734583408180a6341c05880a11e8214f40c483a3024204445f4833901020d2a029c0b101423d0429e807b03120e8c0908111020a0584156801517d20ce4054876f0316014c4b280819e820e8c09080810896107448e8e5b0a9d020603d838b07460484854812d188e116c48e40538e561f543fc87ff0802372c6d08d551a1a00e4029806b01a21d5c10a8a190e063bbc6ce84d30d62020210ac1a1206a426421383c7174106861e3824a83174ac47a08d010a7a211c4348015253208545ca89fd13c6118c87d85f283130e2c05083a30242044408280b10aaa062c0c4857b0342462c17282e10a7a0dc49c782ab1a8e00546838131046606fa1ccd0bd198906fe601939d15ed06867a081bf1a0e068429e884711120d2c19c8131089e1bd45d1434b98f22b320dfcf410a7a100400a870317d202a419c876f0bda08543fc8d6b16721ffc5c986651b46355c6d981bf14290ce6190849d188d0c865c28770842b3d0468087030a7a211c6b58889062619946238af91eb630043548c98842730348398b048263237c57640b188020284092926b04b60e3405881311a0e0e643ad80ef1e721dbc0e085711929070663c85ed19ca368c6ba8d57038228849328a2282631624296872f0e4103be3ad85b7178e1dc424b91848163028409280150b0e14b42978731104e2de2050c389014102ae2da8c588143028473280ef0162238ca0e84ff026214f40558011042626144bb891f0e5621643878ef10faa26a42e583e10b6a466a109c4f3002a1a641098bc9263e033e2938bce815702840778e6501620994471875300e610040678d0701564f840be861517e902ae2b9860302fa118c7c180c701560b82067c0a101de3994058826511c61d4c2798073026213fc00a869904264f8410a8611019d08560508e650162005434c860e842715cc301846308be0cd469e8e568163028427f80a101de02c4124826d04260854008853d0642270c4a4891f10360d9c6478ef118160cf42e59027130d0c865e482d99dae465c5e74215802209242b98f45042a270c4df8e1f137508561e3896e842702c41368213067203bc124821508020c840be82d9018a0d2c1dbc3c511790d2e20083a71be60f5c627432181de02c4109824904da085429e855506420f5c0628475108e222418c86a90caa0d2c8e68c8d146e05b4634434b992631bc0b68a3a867304040ad432181620924136821301de02841358215080218541db4319991e367210ac7eb1a02341c10a82c387ee22f210ad1970429084e07780b104da09ac12480a10ae6119c7a282c3042505be00a86c5068e384c0b78d96842715cc7a2853d080215cc0be88471112084c2e58644842715cc10942c38a7a34045ca83130e9d06f64e08985138623944a440b181de1d4c03980a105ca0b845e1834b11cd02861c4832101423a64058826b04da099426b83390e461ebc39684fb04da099412d8307071a100400882c304d6092411688470e5622243ea8407173a1dc46238f392522125c8a7896f136e06f40cc83e1130626044a0831912fd06f62d681bd0b961bc448d44078022101c244896289f7100400882c3045a2de46238bef093a3ce43b78847037a222448a89112766244a203c011080208b42f689a3121a36cc6f482e9080d135e058826b01de3e9a244c9a31d1d0c860508e99016208b41d0838d0e4e056c23e85a4858708b433541538dfa2f6c423882111123bc4747870d02a5059630d865917b5054e3858bc481430e240504119a78e21a206bcbd125710286058826d01de09ac132822d08020c840a9801102320b0c2e580a105b211f46d782130281028607780b104ca09b406b84010642054c00882c30b9609ac08c822d02ca12247ea854d0282140c0508bd6858714f416188d326fe25da244c0b104ca09b40a980d718161a4c190825b018e0c0436386e50d15059607780b104ca09b4135815302322f3c190816485870b0c4bb891f091226ca161cef7110905962c98165188e116c2a941658022172c9e388890c8904669c1811882a70c840588265080209b4077853d04d608b40a983b705b20b0c5d484d71b5e05040b28a2d0e1611cc2be855089af100411680b104ca054c135847d076f2fd4161d3830cda0e8405d80a105850c8606b80b104da099412d83b71816351c1808e491ba2031c19082e2876f02c4200826b045a03bc1db84671e8a033c0a082d91b5d0ede05880ef0b26118c4d684630162099420080d7045a0e842d2864f27061ae427a80151e72341c16140d78712035a109c4730aa106866378cbb1092324a06bc0b104da09240d08bcf01ae) (q (ReplayFast.packedGroup 6 0x1f8c4c240959b1e41b46c6406d9a0e048498f405580063bd42c98535004e155420082ad07460b940828bc31cbe055c02a8bf500da033c81a899280ab004409084ca801f000c007946517f20074270807b00aa0254421800b0a061c64171821d02d1025627080d480ab5194329829910861b2a007c1c10e4e070402a88e304ca000c5fc8029001e107c44b84e1080215e49f081850e461cb4197832b012a07540e8836d1a61070602a800317f200a400790a511c6099427086df0e8a044434c914f0d89044619781d90e65035653e86cc81431bf4088405580062fe401481c1083e225c00e84e108020ab4050860300be1c9c7a081411086002c0fb86d10dba1b8428187330b7617b425186bd030e1ae415581e5074e0b741d08055062652746c881631ae5015671380551c42357c6fa8ded099e03520fbc50500f211fa0e0c687060d02860018bf9003a0284897847d108617dc00582e50742076a0c2c4e10b2617d42f687af093a4c4a090cd010a4e341a050c00317f2107c44b801d09c2210c00580a10aa6164c23e87af0e460b9428283a101da0032050c1fd114a0e8423e82e480671c3c1d8803280d701d4114819480671ce439b92bd0b9e492c5ef40038712000a010c65500160b8a001c003283a028492e802109e6000c1328845000609941858401014205841cd82ad00f601ac00a8d07078200ca035c0a100f6000c132838b00d602a2068c42108b20cd2035c0a10006099493588e3020a00842c6835d188e01ac29e8af908061aa436189fd0631023e6d28db51a22023c6ac406b9a0201ac189818480d7062c683807b15f2117420186c308fe27f421281210ab22e3a01dd45d0655008600180a1137202841ae800300421a94623838b04ca0c2c200816107360ab43a283dd00f610b40e0801501a2341c57c83471b9e3804689803b00d5070621687f7084611640c1c45d0669034635286c51e5e0cac197836d09763e94232842280430284001826507160c2c200835d02c20e6c1568183002a0084683807b01a200ce1a386c51b9e344c019806b80d61d643cb8255056208e46eb8e331bd50346050800304ca49ac0c1801507160d740108d070a7a0ebc0688c4683431aa418c41838006099434c91ef01420d740018699188e099493587450e66172424e868903060cd406484e71faa16ca0c1c6990d121b0483590c0824340d40c54003824213fc001412d802a341c003407f8ff2499c0964039802a01fc68384010736371c3128039062208e409888b715a6095438787951c96142c3a3412181420d740d0812104da182462341218142000c0d080532782048473280150a7a060a029c35d0fee014c12d808083433d040018e65024202840d08d0100064f0429e88771c7207046068cc7246633020e0c3c717c247345f241a1800604840d08e65036f005437e8183868e341c43b8e3920ba060a0d0c12101420d7400193c11cca070412481a1188e009c57241a18dfa1fe441681a113f630c40db84270c5a186c51a8c0f194a21645f541b7a86631ba0d0c6fd0e561f543fc882d1cd62f6c45686f3226e35ac0db81a08383028403d8121071602a20dbc515084e062485d8eed226d062638191370e262eb20c2c6fd0ff220b46838b9503161c0c30d82c48243028400181210a0206240c2418b87ea0fdc5c6418980f60e8481182211f62278c1d5418580f643044b982e0824302842c680038142497400141118dfe337c2f18c60816339dc24540a985ca27641704053874604845f4400381620284029824904da09ac29e807b0006044400a8d07000e1fe443b882d1c7202a43bf802f205e15ec2128aeb08fd0446001805304d6096c3fb8080800702c4029826d04d602840018111188e14f400a8d07000e21dc71c87f9105a01ec1248185031200bc18c8c8f0d521cec0c58c630c361acc3168b9f18d9062e013845d0caa3c7c16987c50ee1062622d847f084a40bc5848a3921a630f20c2c01510ee38e43fc882d128a463c0c28183802a0d1c9258bec8223014c13680b10a7a000c00a8d07000e1fe4416826b049202842aa857b063204b481786b3226e0444623412d98da30f49b68c90822309b429e80d186321aa457c402f98f2323c39d400784263312001c0531e7202c4050807b04da14f4135825b0492100415680031a0e21dc71c802f188e01ec013818b0a7a21dc71c87f9105a341c03d8007134a034422e847f084a18b40fb86f318f21cea068c53d134a1fe44168a0513f639ac8c79136805f15ec6238161004e08540db8c790bda07046d18d0f1aae060c068802f1b261fbc792400380a609ac6238321014201ec029826b04b6009c0c580b100a6096c13680a100f60c842008f390222001c001812d188a0622096c07b02c20ab429a845b03ee04b41e387a6825b14f443b8e391aaa34345658e05005e134495c4007804e127409687710e62001c34483551605000e058805304da028403d832108023ce4088824900060ce422e847f084a39ac0fb824a867314f443b8e390ff220b438e88ad1bf2158c50041f783ee396c4f140038a7a1fe443582ad1aaa34340c492990e9214d422d8eef0eae000c702432180a6044405880a100f609ac13685550af6311c0c4c7031ad608542e4824b209e1a4c3738188849714f45c98acc842b009c24e83208313) (ReplayFast.packedGroup 6 0x35e2008dae817f11f4008c3a100720e3432980030256001c732864f06b21b0410f8f2d0a7a1aa40ad80bf00220c6205fc401099604845fa40398712001c001807f007202860018bf9011f001c00e8ac880ff3f3c2ef8bf9084248f45874039823a15dc33840078712001a007c1ab0b7612742d8400780062fe40078003000e01fc7998007011e1ebc01c408f8862057201cc0030802003c003807f00520c1c0988af901663bd428180a1017e00e4212841f083a10b476580d725b200bc047861b10ba20bc314862d0c7e380c6f38d510cf20c4458440d7880238646f58e0b0222035c3218d9c8073000c007800700fe02cc77a813100520c1c57c8503082a007415684f50802028405f80a502764b64017808f0c36217443b882f0f96050c21386291bca18b46a782490071050e5d68ae1223e30f209dce0120ea44da098c003001e001c03f80b30f5e341a03fc503003a009c014837b0d261a24345849d00fe09941ba82f315f20aac16e407f814a0c049c780c70f8a01fa06bcc11011f2c1c66490bd17d900be63686b318d1001e003842d001e001c1bd8003005200bc23881f10262100444b81570142035c42388890276023c4fb413b801e001c1bd8003005200bc2388401112e07c40ab80a10262035c423888901660d1c74c8471027617b40a18e151bfa189c31181528287050c8e6814481af11c42008e1901ae04ec41085ed1c2d04ee2488fed027649c206bc47106f602cc200845b1d32035a0abc003112e003c003837b08e204c40598d07172a34040c5861b0dfa3a645c78711027f141c725413b834a4cea06bc37b068e382c44b80bf094e14d406b8e0d090e165456240d78922035a088cc6d09fa2ffa047c6ad163e2f8a017c26507f1001e014800f0802000c0038111083a225c9b3808f08b6116401780b30276055c13288e328ca02a409f93e1081e11d40b74157800e023c239856114fa2184363413b8276000a09fc0a908ea1c9a09dcb95171e1c4444b818b0a0e42ec680412d84922f6a047c45d000d00be00e802700521a2434887310d320c0405e80c7014a01fc2fa88a2800f00a40078003005e023c0988007025a0994054847b0e4d04b6047813108f204b2003c0270052242477a80b3003a10046838347000e0994a3280a908f62bd40a08e128263003c57c408f811e108a096ca7d1cde1b1a06ac0bd0d8d023e017800f0c9e023c03c80d481d3196446640d5844e125c282408f89aa41ac53e86c6800f341c29e81b7000d00be007802f0d121a64348802914fa0c0203fc1b9100a4e540ef402f883e1264017847f009b03a4282402f801e2be4014802f04ca11f4054402f8006003c57c802e80673bdc98f402f8932127401380290dc629f42828b03017603b4465400f8006003c088802f17f2107403f80d5025900be0018bf90006003c0888029083a1d9444b804d02621ebc0148f2f214a02cc20e84010d52341c22d845d26ce00cc63c853d017e17b40178e15011e37f44448623233e109c0c4885e826319041328814809b003c026812d88ba1b12026c00f00060444272804d0d32060a026c00f00521d9400e802700060444272845b08ba0344019804d1cba1cc405282dd07422012088c42117f1035634e86e11ca502fe6068be7160a0e6463240b190ba40d46e0882f21b5023e4238889189a1cf203fcfd917f201b60f88ac2801f01b403f8003070a003a03fc05f000501b600784f500062fe4249849101621b12019c5bb24e216c42738ec4801f00cc001800f00be015623b8726809b02f405f86cc8067000c0199465009a01ec16b821d001650d466d404d800600cca32800f0716013432080b31da64acc12485550b0e15ec29e812d00be109403f404d800600cca32804d00f6023a026c00300665194769800f0aaa01ec2c3857b00da14f4329829900be109402680b307d6341c0df9271026204fc017404d80060474a32835d16f2013439888ff26950136036818f0ca60a643608cbe80670134132838b00660dd4852939f1bb900ce019804d04ca015423c80cf927e0b92026c04d08f2000c007805f88462fe2026c0030066033c200800f0cbe11fc026800b0dc21b74171873306b216ec36386a70166180c683805f028205f45da40cf8066023c23c8054812b0d3c1c0408f801e000c23f8efd09b6002c53e8505064e0b9468480ed0d1e1cc41d081e280ab136c0fb40338802003c3548003055a15545fc8029004e0154185826511c63ff408284230b261094484847b01520b840f482e527920a141af83730e8a083464d869902221ccc18f81d303ae025404780cf01aa00cc09d83ad17ea26544e140d5a06a2ef2067c527019e0f24694408f811e34440bb8db4812b3404683818b0a4620043a8870880ab003c02a847b084501560018ef50b2610040078055012a009c01480a904da108c32080b30d9e341c06a8c0b0aa623b45fa40d58742035204ac055004e1554200800f00061a9c0598d071dea108c7a0842508f614f46058131012a0e8447d817301ab07f40ab8cfd114902561d18105206901560078055084611ec036c06d06b22462036c6cd13e21b1a02ac0270aaa100400780030c7a3bd42c98f41245e14d4211853d0532109423d820d0cea2de4398805504920e846288b4d0332154c1038ef90b2a01b404a88fb05b2)))) (q (q (ReplayFast.packedGroup 6 0x212207c4270a410216053838f081e021212bc2570ad510661c887a2881f029c056931f0aaa16f41c98391121e14c2042c0a7015a1c5c37d931f108e155444483cf07aa103c04284158df602b498f8311021607446dd8d78881f309c52482d924aa37840a881d10b963bac52b4085876202b498f8555010a0544427941319b201ac27185cb019a3bbc14b88c8810b0f3c37d8847111213fc0428b4b169e48cc59140858df61fe43ff81d1010a2d62201c3f51a91029e1ea80a6876f1a24142c5950c2d029e0538b6907121c5c79380150df60b3c43b86a90f960f1c52f82850d321a2c067c2e723e5029e38b8003080607d405386650cb61c741a88b1b002a1c5c00186fb078e1fb48ff85d100fe0ffa053c3cf00061c5c20181f50f3a0ff49518df70df60f1c3f682170b0e029c1a883b70aba0ffc067837987ba275a053c07b000643041bc837106ea029c555808d1a820acc374887903261e3476f4407968e3c4c5b0440389fe1c5c0018df708060d441ee8b1b0b7a38c414a842a87bb1bec42383dc8807000c38b83510cca1e7495190110ab2100c1ffc3cf07fd100e3328717000637dc37d81d1163643049aa835f0d52075a1ffc3c716250fe68aa8b1087d71a4c85343dd90aa4bba157c61b105a20e415788ac87a32cb495b43c98b963b721a9c693018e0d4c09840cf80f6118c067864e8783048c31843b78df63d0a1d8c29b1c610ebe129833c875b0d8c43f43aba42e14dc3244133a0aa03f409943a986ae0b6a0bdc5b702f507661c381d8873314d464743858e1a360212bc2570e810da62e38d1a82db156c0b6423984723e2a1aec3e711610d6e3d591a686b31c3425a434f956a2ab41fe8aae81831a6436d86d506be1aa41988087239612b2024c9e90092011400e80c100c628a424f434b96e60ff45a743399676109c5a540e78e8211543184095a3164fd414d92f905c2039c04a4335879e4c8a136c6370862110c621826c864f0c1c6b54325879e2d2a14ec29d05490c8635491ca863f16dc0d8817a863315c457843138d2a1a3c71193e486230f3c23043078e0e1c1469742df87aa290a16cd2550ab2482a16bcee120aa4f4c20f83d085a715c40a89330859f1bec3818d9c858b110c2188c228587161c57842b189024622024c9e9009207b2155c20701990a7683e829d1a31048636181208167507405942a78e66078c112874481670e1c15582cf01660a9a155c2a708622752153c38707121c5c142886500290a1613683d50006292c52c928724d61bec39587d51e4e1c0c6ce86a9037200545ec83c714c228f42139053090234cc8f9426d9e5a0052132c42704c909ae2da85ac84cb1204829425b983a0234576425587f606743e94007843a2014023800684970da4520423980063e4a064c0c9094108a69f686070d19087613c934a80cb16ec0d48064842b29ec3338c3e84272a9c3338ccc841b011c19241fd8d3e321a0fbc19925ed07c60018bd283d30f0c5f641e594f230543338c0c83b3000c59a41d78df6423a0eac24f17b5074e001838b054d06860d08c2e836f2ef40db8bca83a3109ca2141c19c5e35aa0dfc6951ce106f66488cb90aae31b20dcc3d50e2906de2ab8bde835b290c54d8a8f0aae2a120d0c5571849013623f84d50099062e62e8427185d06262e38886830b467c29041838d42311c223863882fb3b1c76c81de82570d6c09541778b5a082c53741738dfa3d620b7c5d71db905ae1498297160505a65018c3e82c721e442e8803105e18b437b861b0a4231a20aecc8d18d2155c65b415b8f3e0b7a0abc62d205e186c664415385ee00ea0a1c02b01f21532022c9e9008a07b209dc29b290d04c60c3868a82573b1c9d185ac824335b401541118d5e4bd2001c3870005035e315882f10de1c7c382870707ae266a06ac4e7066902fe361865081531abc96a40a1815a4c7a047c4190a2101fe35c935480d31bf4a21405f8d524382029cdf10a3635c201cc1ad0b5900ce83582e480234c3c3b1400780d22012001c00709fe0e240018bf9000e000c2e68029006600e44718307000602cc0038e651a0e100400886c5068e35dc013808f037a056c0b18d968073000c01980b3000e399468380290802004408e808f27c2014ca0e8039036e26ea01cc0b3068e1b1401c4053816639946838401068e1b149f08307037a00e60b7847d1b2e05ac68940338022001c0018bf9003a00cca32811d2566089402980391fc500ce0018bf9000e170400e8033017e0e2c1c688a30022000c5fc801d04ca2fbc1d080070072182c7f14039864a029401e80d48067001c7328f41000600445fc838b015200cc24e847908e6017a019c00300223ff41d1807f0a7a00cc05083b71a0e14f40828525007100ce5e480328143341c4038ace80ff000c5fc801d000e170403f80bf2566028205fc3a104ca0e344028bef269601a605280bb037100461c48010807331bc1198c928023001c01c80030b82004408e822500d100460018bf908ba0044471801d071a001c00185c10c9e194c1ac80bf26260fac9159271084606e4216934a817f194c3278359003a1b045f7821f10863f8a008c45d1e82193c0088003000e399401c812b0a7a02cc68381a08023193c32983590d520e84001812b0072001c73286c11e5a087c29e80110b1e02fc06b82c30631) (q (ReplayFast.packedGroup 6 0x4b609680848913131c9058145091213cc0a280ad0e2e0d6c0bc840924a9131e0a28489044a163403d8195029a12ee473836d852e0db4171448986720514279920b015a1c5c1ad817924aa45542128085049239aa19cc33909e6051219cc08504b2051419c829d8b7a10aa0a2c0ad028a0a747458489094213d414e80ad028a3a2c24484a10c4212ec2bd84b489771a9401888cf098e0a92244c14509160a72169d3b50236198a14ec14505a6122427a829c854b4adc1c882a4853b0b4c0a284891f461884352857b007e12d469182b310c60a7419892b703fe23e2244c0ad0c421284042857109690b4e25d814505a613340a28267091113362bd84e9007e11cc86084cb899a336225dc145015a02141248267232205442aa866285a73e8c042825910e616dc062d02b0e82138c2b882d32286080495b80c527b105160a28717096f480c905855d0141119e06080a0828b051418380ad08cd0516726887d010a09643d18587028912d60a8813d02ea310a251c0ad24161c1c23344a18e2e0d6c90183fd24a912661c38717049202b490592030aba464224bc90f1885122e9da811b091315ec0a88662890f36dc06643ab906e22241d5447d87f20f7479d42db80f6035c1c792b71d7e0b6a239c003007e01ec06b92b712060b6a1fcc3cf07f1119e0608d6a8673000c0428249015a2f6c735861b079e0ce206bc003276a0e4c8a040c1879e2dc204cce4d000602b438b89cd1af2253c30d8705013215542b6871f01ae21a443782490fe21d440609423113d0266028839108c9014604c826700e61104094805088cb36a487f428d879e4c820a2c085049202b47358425015a14bc082838f0dfa2f6c3fc861b1d0a05141cf89ed16520a345b2446180f6106a22ec0190352043c9a5430d8b8e0c3222cc2f7119d112e00188ab08960b9206ac0d50d11113e249802a889722ac8c3829505c500c6467803105e64842186c09b034e0c32223c5bb2726228a221c6c326a910f686e886f0ea24bba0d3c1a7021e0772068c45d01a10c361bd8da705fe00aa04dc11b01350ad624a8e74838331c42b38569168d020634b86e31f72020434482fb09b61b0c366413d8052494a08cc13d023219940e0800309ea38b20e0c1190cca04f438b84f506a104661e382b508860e2400192870e0604f408c843d061a070221ec717087a0f549618f271109046638b8443000604f494384470372046486e855905aa1c0c37e844b1c5a211c44483d51d7a1aa4357935514d9112e0e7813c888f160c0928f96888704f438b844303ea111c98f855d1f460ffa223c717088607d495185630ed9110e279813c869f067484342b5827a110c00a8b0d069e1c0c38b800325460ad489981f4856b000c38b92a3002a1c0c09e9057096e0ffa069c2b501a5110e09e8015092a110c77086b50aaa172c71d86a903e5110e00a8703027a1c5c2218003037235ac2ac82d520ae4ac4858902688870054381813d0e2e4a8c89981f520ae165c1ff443d87aa22821a7cea50afe0d3a211c2f908461072216c6fd04a6390a211cac3072e1fa220ec2f903da2b0c203c09d1845081e24a85b90b62409c10386970dc220f4276428b85162a521fccb4f0ab22d721e0c09d087a435a1bcc49500c50d3e24a8fa30d6a4f8c103933a85170a2c53b42cf8d52083e1738da6827b188410780030476083c1678665027a000c3ba8e2d1a8e1ae49c58650859f083c042824900064a1c7358425084e42240dc423b878e2b7a107d3df079e005438b820f0cca196c38e8351163613fc03f823a841f02141248717278e464442a82cf03ea15741ff820f06a21b54354935506f1083e00a807f041e2c6a167c08504920f1c7358425084e0fe211dc1f51c520ffa099c07b0021021604283870265021638b8133000602141368a58826708ec042826d02660b3c1e780ad16ae10dc5b6413384da021416783cf07aa2954a2880ad0df6211c44483b109fe2ddc5bd86af026647321a5c48105ce1a3a11dc23b070e000c1368717010a296211dc08504da08ec16780e728a10b3e136808518e908ee042826d18ea0f3c056823b0d7e4c7a11dc3cf04da02141ea8a5513d631d416786fb046a2d8c395878f276a00fc08282111d3a0e3c59341538d3201242b885b720aa4f4c11d890f0226054c64b42cf84da0214a2841798e0e170a053c0e7184d02160428387014d02160428717129e1eac05382cf02f20ec41e78b3716662cec2ae846882f3029c04287ab0e2e253c9da834b010a029c38b894f0f564ed408282cf015a0f3c5988b370ac605e2167c0850e2e253c3d580a7015a0ec427f81f9879e2cec59f86af059e04ce20581d6810b029c1c38133010a029c05683cf03f210741a783c10aba482c4f383b1042e2d6437d88472886207c2128f13245218021e0c71b079e02b438b86fb24060ec45b78b550a26186ca21842524fa101a1a7c34f07fa15745a1434f9d9a2d1a0fcc3d5079e04cc04280a7083a07e40738f3c83f3029c09993b503f20d2e1e0874083f31bec395878f108e215409980a7010a21b42bd81f9276a0414108841d079e02b451781d125de27941a581cd218202341ba834e883b02840534133814e0e1c04280a7015a1bec98f88470aaa207c20e83d7079e0cd445d81331cce255220ec717082a309a042c0a7070e) (ReplayFast.packedGroup 6 0x1440ae819e845b014492e8003033e257404cc86d0132104207bc0f7239908865ba919316a1067e37e885d0ff220bc3ff819f182e08820cfcb89249e31ba097c05100064974016807b07fa04bc0b49137031619641168391276a21b406b857b020a0acc0cf847309960924860422d8382196430d86fd0ff2211c5ed87ff0756094c1ce8aed02c7229c57b412f805a0ff4028800324ba01ec37e822d025e0e449da886d01ae041415984730996514c0b1412f825e057418e895c845b15542bd812f8dfa045442e87f9025e20bc3ff90290cb20886634924f1705070637e8145084e3d0c625840d06b1051660e8c25070a1034949412f8dfa21e4058882318ba45446254123829a26f2016c02d07220a72068c5b714dd00b600180510dfa00b409781050246044c2c3807b0e4e08840688375218212641b682490f4607ac0a68195042231e43fc8e8d1d0a2832068c02d0b0e1c9c028812f0246044c110848901a205141c786fd10ee38e41a381c084430e443a0845b0055070663c864c828b01ec3d18259110103462c3807b0d32051421780d108fd055e123803a828b048c621412f9c9a04ba062c2f5005500b6016858700f610e47d18433087a3e1a016d2d100a2393403d812f005a03141c88abb0ecd03160018621025e041421e81450dfa2174417812300f6161c63c80c504920a0411f80291f0e395c2128f9b02ad031603d9431000621dc71c843d0226048c2c390c123be1d9c298842f0e6207ac23f800b029a185c0ca868904223a343d2402d80a239340018621025e041421e81450dfa21dc71c885d105e048c03d858703820924140823f0052395c0628f87195a109401690af02ad0706001838121820a5c737419f8dfa217441788ad01422e0a0a2c6fd0ff23a1442e882f00f6000c3d18f130526109417082490c5a186c1cf8b82825f01ec2c380ec822b1bf408a9443160d045e5ba8b5f056e2cba08ac6fd2262510c5c1410b84a6028205fc29b017d028637e8fc080e30cfc2434051870e01c43108051022a045c050812f015a13cc0858717010a253c12484271cd504bea0490a1025e00941408144814301c40508311022a045c05085550b7a133c02886210a660e44140411780e2045408b8717184e1054279894e822f0454050855522aa10bc2208391022d04560388221045a01440cf80ad079e22ec0e083cf07ae24f438b87b70c423e8c042894f1e72023408a8239020a11044fa422180e202b41e781c10442067a0e0c1c1263d0886978842f0882310a0cfc071051a02b43b64071870e01c427982210e2e480c3108051033e0b7c11092550ac60282110c62100a2067c16f82d3064e01ae0a8857700d621b411082db052e03342f2845f05410c9e169862100a2067c16f8071015a21b41598473053613d41e7931f145e0f7465740d782a24ed42bd810f0236257c01540718c4201440cf82df02a202b406b827b094202142bb807081af0144310819f05be0b4c06b808485a7067c056931f02a2155416942df9f463a2c1c38257010a38f4062419f864e119c0cf84f305bd016686b875d00b10b7e381800305be02b46b54327864e119c05682d8864f0f3c2258467064e13fc23e80a087571abc42a83ab25aa2ac2192c3cf064a2abc05490d8864f02b423380c1064e112e1e7805105360ec4124807b08ce067c05684f30c42030486e886910ce20ac71c909f0c5e03642128697290e112c32890d70d522314712446790fa067a1c0c2dd05c21d2c03a8fc907710a7e3618da6833f0e1c0cf41f989fe01ec6cd8501144a0e020cfc0ad033e0a7c0fc8051087a13fc98f83cf08f910f603d829b1b36002c328429f8e2e482c1ad817924a907e61c38466833f067c9e0819f09fe067c310805106720214056843d053e041404282490dfa07e43fc8bdb1d0a186c1cf8ab913da3cdc5c043398b7a089408f8c5b08350a7e04282491a5614ea0cfc38700a2188414f858709a609ec03d819f1c9a03b40258281005208f47c382e30a521b9a076c19703260534076419f849202b420c819f06710a7e14f80510c42134c21ec27b07fb01ec6cd8a251cdd0a7e14f824909a50a7e269858700a2188413d807b053e064c0cb90550202053407685c525f614cc003822f885e308a076c0ed045d0a7e05680510c4209ec03d858700960a040148d2b1f0d01461c38050828b3e8c042412d84fe0a7c67a409988be136492640518e2e051461384971b7605146bc805109fe0f744e64051892e1c5c0a28c271b76051419a80ad0e2e35e4028810b07fa158c4a784f5139a02b421e4051828a35e424b8717184e15b47d1812d013201441ba846509330a4c773412d892e3e8c30d80ad0259125e0a284970622028224bc145094612642de8717184e23bc2bf84968947051405684a306224c7a251c1451af2128c24c8717028a309c8aa8051098f10bc62144a38932186c2634499828a0a3405041458932115c0a24499893213cc25142d985b24c7a251c4990b1a134490580ad0e2e18841ad817924aa16f425184090109128e09e853318851266268849910fa128a24cc4d1015a128424c84d39c9a0212268c14509130e4c47787e907610ce69ab889e828b0ce43108145091215dc25a8151099e01c611293d900e2198a267c4f301090ce60a284891d220ce2263c0ad09e6))) (q (ReplayFast.packedGroup 6 0x2124206809082b349740ac4177884e04ba0acc38718fe002c0bb819f02b21bf43938e990aaa485411c4171a52605c411940d38cce1c2c35782af10ae1b5c16080d282b331fc0cf800b149a05dc49185650dfa3a640ac419f8796002c0bb86fd04d61c9c74c85550382317c0cf426b879a24aa11cc3d312a507061e6892c81631bf4058419fa42a24b20bbc17707a60f2c4ab417792620f345294159a42a293a095c929084e24aa07fc29b0e4e0ee41c992850ca21514989815881ef06741f040798d3201e41cf824906620cac04382e7039a40241ef40798f7a1f043e5878d07be073417380871e6900b62e2812914564c6a005c00b1d32002c732807900161ebc00180f70e4e155407f802d0dfa268c11c8847111204ac4d7826b26f904ae4238889038242e4206937c81ff1bf41e680d9118a4a9c0cf8ab716a903de00587af005a000c14787270e46155439780f7025603fc0bb428f80161ebc03c802d0dfa1c9c39185850aaa1cbc11c828f1316265c4d7861d027f1c3409f428f8aaa00b437e81c1108e2154444828f02564854150899a82570a6c095428f81fe1ab475a84810b6104ae1c783b902561942135c3f5071e25f211cc99f242a26c20e0d215133901e60058e990016399403c800b0f5e00b400180bf0e4e15540e080f781ee0dac0cf86fd079a48545ae40f78dfa03dc1e6921516b1070637e81c10c360dac4d8899f0e16141c42f85a083831bf407b92151335067e1e68b7280f3002c732800b0f5e00b400180bf0e4e16140cf81c1079a01e20e0c6fd13162624615899080f32d1c5a780791685067e4c783cd169503de9658b6e817f1ebc14d87270ca60e4c1c788ef08ea366c17087e9178602fa005c00b033e13fc0288003005a269c37e8dbb01ed067e00584ff00a2000c016819f0381068637e823882df1c340b7419f80a2000c01682d30e1a0a6c00586fd0ca21aa40d0829b0ca21aa46ce83f1033d06860b78c9e833f0e4c1dc80ff228a09aa0aac4931fb102fe14d853907723aa405f400b871e002a07bc19f01ed01e637e8c2a80170144001802d0fce002c0de86fd0e1601e40b186b328e501e6028802d0016000c3f3828f09ea01e2083c5090e1642ea03cc051000600b40058155005e1f9c14781bd03421c2c30d87e50dfa253c213887702e609240838079193e14248878a1d1ed901e619f85bb1422287c17282dd00f20a5c1a141078492000c017894f084e041c4229035022a094c7b6428f837a1c2c37e89a70d5e51ca0d0c003034105561c782db00a2000c016800b037a1bf47d1894f10ee38e441a815502c6241c8b083270f310556016800305b63e8c2b6828f00a2002c0de870b0fca1bf43498381193e173c76e86a906da1f141ba837103d60c140aa880c86db15b41b69156870315b42db93d306db243c26343278e52327a16dc02d000601440d0c7e50dfa0682169cb5f079a2682147c051000600b400581c1833e269c37e80f790ee211c71c885501ee06f64df83cd1705068643b8e39022e1f9c1e682b71341067e4d3818b0cb20f344df4163a4a20362005c39111de058c14d807305c60b8432882670015058e1c9802a822b25241e68abe805f3fec4c9402d805e00b4001807b0b1a058c035812309fe12ec461858d00a2070408a818b195a067c21384f31869067e37e87f90ffe3a140cf81bd020a145c08681972176089451b411589e607040d081150dfa109c0b4811115c10706a1c8c6918de2d441698aec837b14841cf850715c5068689b814480d73a44035418b971219645c14163891207e20a2c6fd28862e0c097c6fd1cd61fe41ce882d0ffe3472017c02d005e05441c8886d0af6035c1598473099643040ba8fb1051d00be09787af005a01440a2837509124304124802f0342058c0c58cb6834306f421384f5034106f61ba90c104921bf4058815d0317186c0b9402f8dfa312c62e870d0ba23b7477886a9005e401c9944145825e1ebc016800300a21bf416d814516ea320c57f82530e1a062c09d8cb70c3604fa0c5c6fd10ba20bc0de816389ea062a0a2c051005a04bc00187af05b61bf40a281c102c6088490a8b5e83831ebc21384f500a2068637e8c25034248520b1c0030382186c37e885d0ff220bc3ff81630c590516028802d025e1ebc16d807b0dfa0ec409d824910ba20bc0de842709ea06840a241bd8dfa40bc0de80b085b7014437e8c4b18ba17443868ef1071e4ca20e8c6fd03a22d02103c20711290a4e37e8c32845b17ec68b4143871e0e4c7ec809f21ae124c7368368825f4974097802d045a0e44436857b01ae0acc23984cb05260e4406b8003276a04dc2bd886d2182099c7d881428527000c1c880d70af605443108f19099908b6016822d00a20a4c16d8327196e320c283871121750c9e149832706d71bf443b8e3910ba1d44150432780a21bf4646815d24290b6e02886fd18ba312c6158c6885a7094c8c78829105638e442a80f682c7094c1ce81628543196407b429380a232ec649895d051b1bf490a42398e161abc42e836b1b3908b6097807b0912366c5e18a25187103de35780f683831bf4559815d0161067e37e9035073a02c2097c02d24ba04bc2448051033e44dc0b4807b013201440c5822d084e06840e0422d80a21bf46158c4a833f4974016812f0912000c1168099063a) (q (ReplayFast.packedGroup 6 0x41fc9b040d18ba2028203ed25d00f902862fe884b242d01f60508e990016022463f807d0e4e155490a80a796ae0f344cc40a18e461cb475d408996da0f344d5407d8dfe1c045a440798abe4852005c3870015014634c849d01aa111a01fd41f032d002e01f823902b2002c028862100f2022427f88db17120284279840928961bf47358877014e217412487cb01b21d4403e82e705f247cc59740a194ba13fc8e0862111b609ec1478abe811300fc27f815900a201e44f9800b14ba08e437e862111b62e248e080d31706115c5af808901422dac20c8b5127e6141c3fc887910aa1ffc3fa86d70d521ab406c8699200e1a240f98b2f09020d6ca2583f51f0212bc0e1840e81432dfc1c78b2e811301440ac8079001629745c491c10c42236c4f986fd157e093c19e8b4110ba4bd467486a911a2036203cc03f0472056400580510dfa188405082250b82163427f925901a22a8c333845726561c340448e4d09e64a041ad850710ee1fe471c87cb0ffe103c03c810505262b1ca5181910426053434c86c3200e0c12044c70d09fe496433388b3115e08940dd85f902c21bf4310827b0df20b441be824b1b561034279835b0e563bc42168d9d0f6a17742ed8341063602243c840d182b2002c028803f014208e472680d0816f4dcc19c40a1807e13fc0508239007e0144005815924ea1bf43108aa308ae4cac0739281021a141c3fc87ff081e02da073c00b02b208e405086211546115c995870d00a2106460c85d7071e050a050c03f00a2002c0ac80a101a34a040bb80b68143034401f85bd0472163400581590dfa095c99587f9105a2b448b480e7014236fc73540e782b2014437e800b24ea1cac3ea8239049209441c78a79272e0fd45bf819902a63062068c03f09fe0144005815905a21be493a803f0dfa092c19e80b789e60d6a03cc251073a2a142078a7a807f01440ac823900f200fc0058a5d0cba2e0c22b838f01a101c61748e43081641ca01fc38f0016056401f80790472014437e8621028a0544745811707962a1453c83f5016e1a7c39587d507be0b9c2bd8457096a0a94552832b1d52041c1b78071183102de0ac800b00a229e41fa86fd0df20b449e390730e5622248b487c30faa1a4c0e08305073e2a943858292807f0e3c1e586210016056411c8079028a045c02880e724ea480c37e872b0f6a1f0c3ea80b70d3e29e410b83f523e63e04173835f18ce0cac01f801b025902de1e580b681cf18840058159047201e40a2811700fe00fe073803f1a463b641e841458016056402892030dfa05f499541438dfa18849d681e4816f02dc4e8411788ae2a8a05bca4514f202dc5534079871e01e2053c61d0dfa051203cc0a70016056403c819f0472014437e81171d16050c8b4861d028b4d5c43d887704921094157944a8287002c0ac805100f2029c11c81171d162d440cf81a102860744119411780a2056403c80d197a2045a053c38f00160564901805100f227cc10b8a5d0dfa2cbc1fa80a722d24d5c1608f80814f01440ac800b240601e40688b2f13e6067c0d080a716a204bc5b58207289601fc0a2412f869e067440c40a780a20564005920300f2029c068cb2f07ea1bf48f28b5e80f3067c11c807901a20e3c005815922d2187402886fd05424cac7459281025e05dc9ab8877084a0d6c12482af906a1a02150c05102b2002c90186fd02fb1c342e883cb275a29e2068c38f00f2002c0ac819f034208e402880d11d16050c1ad81772501050e04f85c7040e050c754835302f9050e34f92b707220e4c0a18ead06d21a9c08d8c9681a301e400581592406068411c80510dfa4cac38683cb14f20b6c1fa88890f9a0f848f9819905ce351c552861b10be141c2868a85152e047c2ec80d080f30e3c00581592406014493a81a1033e1a7c37e807922d24d5c395824904a20e743c787d514f2488457491f280f3014400581590342067c03c869f054101e690192750dfa09441ce8a79042e0fd403c835f1f01054e37e83bf27c6172c0a991e32655067e0058159034201441578a5d157e093c1b086fd033e0c9c0bf8bdb1c86186c1738d4717050c9e12783610dfa2cbc1fa88b901b21a4c9e38bdb1c8622246a442af871e002c0ac805105a20abc4ee916885b70adc53c42af83421a4c028800b02b21be4150c6fd278e1cac5ed88890faa0c9a0cfcabf16ea1bf44f9935710f22f6c06c88170dee186c5c186a71a8e1ae424082e7219e456c0cf426b98d2043451b41a18342002c028815923822e2437e9002834305640059203034209ac02882af24b20b6c1e593c7103e2a140508e6b0542146c809432787960c1653c82dd880647ca16dd2590492094454282a1025e0d24213835a85431bf454288470e5604bc42a87c3084e29ec2298a9d11b9068611c82af00160564901805124b21bf41508251250206849968aa508ae4caa157c00b02b2480c028925904d61bf431082af108e215436a86db1b121aa41af916912021a6417c8c66855f1bf44238889079608e40ac800b00a229e40d082b7154a1f7c99542a181424a041e5810d13a109ae0ac80510c42002c13d826b1712297455f8363051f093c1be8dc484d705640288621001609ec37c837d0496371211cc1590016309a119c07f170507066a38e49290d067e5a081f316d5056673281588123) (ReplayFast.packedGroup 6 0x32ca017c001283600bc732800b0eed00be000941b00161ddc00587170112029c01f877b0ba20d6405083f1005e26d201fc5550abe1c9c4dd402f817e03fa000c00b000201ac01f802f022a1f42017c02f007e3abc035403f800200fc035802f015a0b6400587d10b1a10fc3d9403f805e13fc035802f0b1a01ec0918001015a1bec03e947b007e08940ca88e7052e0ecc171835f012a400c1fc40959b721034708403f800201ac017807d2616045c136825d060e51ec05686fb1ad60fe401f8095113e1ab4848409580f6163434a8cd102d6256c30580aa807f51ec2c683070e2e35ac1fc803f04da097403d86fb10ba1d441928559012a1b145d2889f0d5a075c6f78d61061e2b5c7b1890715e5025634a93fb09de22d203ec11700d601ec017858d000202b40058e690e0e01f423082251892065c2ac8507017101f6000800b0f420214124800b0002398474a89050df63cda035c02f09fe000438b8c270016514403e80951af201ac05686fb0222273203ec0010e06002ca2880ad005e35aca3d831080d70f3c7b5400181be01ac000802f00fa15d46138577046a054416582251d164e640c891cf25021424082887910061484212863680fb037c0358001005e01f446184ff044a039c99e824b0f72045c19c91cf2502211c42a814308a2092472182e70db21aa435693e522d1050e2c688c309fe211c42a870d0f7208942e08143273205242e593930c321cb436c86a9068e4fec34591eb1211052642388891de2485c0a441438a0e175c0b78e4f0d520ac41a340f58b82047c222940c80fb000403e802e81bf00bc27f80f5000200bc035807d11863914073837d0496037c08b835b011a1634228803f0492335419e40df800200bc03e88c301ce092c1be8e450422045c1ad80df011a3354395833d0f1e07341ce8a5d058e353208bc4f3005d03d6000802f00d601f446184ff1c8a039c1be824b0f7213cc1ad8f4d011a3354423833d10aa092407a86d880fb3994613406b805e0004005877911861eb2000c07d000201ac04ac143012901ae000802f00fa3994a3d88f1239e01ac0b181bd09e6253c0f78907193d03066658cab187e241c6664001800213fc017400180fa4c2c000802f1cca2e245c180c1157e473c0ae4001822e0304017807d1cca473c2c6807b09e60534649870d0ff21ffc00085c1044a256c668872d0d2a18641a383c8800330fc6378c930a0e2c2c51d91d1007e0234000414d805e01f47328117018213cc03d858d239e05c401f8153146e09ac5838c8d18d2053461d4153a39e054c0ae8af682e3399403d858d0246473c112895b19a21a544738347052e0b8c1af8d3e82a71c3427991cf02a61abc9f981599b3a215420586d882a72bb450d8c1d04b60d9c357833d0e5636741ce878f081a07320a6c5070ff202343ff80018002148409b84251f0d05261fa838f182104b62069480822f00bc73282d3037a1c444d380c1239e1abc6ce83f502ed030603e947b005d01f6005802f1cca2df49318b05233213fc66381f902ba3302017c02f018201f4613800b0fa212dc08ac57b059609b2060c02f00fa002c3d6829100fa00bc0608c2700161eb409691cf0af60b2c12587b910ba1d4436c845701eb3cb41a340c1805e01f400587ad052201f401792030182473c94080f5265a4caa07ad32d16bd030603e802f01ce0df4125800b0f5a309c21f84c50b0e0304722835b007e023466a92e1067900fe3cd80df007d035612482e71c8503062c39418805f03d401780c1029a0cd2060c02f022a03d419a8a51261602b406080d51ad5045607a802f0016321207ac0f5052200bc38180f5015a1bec9858d6b226621742aa8751204a0c9207ac02f0016514407a839102a20b7c2bd80d71e32133404240f580161c0c05683cf01ea2d5a017c07d001600bc659829100fa00bc57f8b75001632cc08a8dbb11e232dc1a38cb9022e187c0a94115805e01f45ba8701001632cc08a8cbb190632e4356870d1b3a0fd408bc38f1811045634a8eba805f0454017869b01e3334400c8027188500be017807d00162df4931807b10da0e440a8857b01ae3c6415990c109960b82017c07d0016045c5be81150d3633440788b5f0da20ab41d2802f02c201ec528814907b22d4411087c70f920e143b9883f07e2102c7eb86732752362a017cb5f00162df46b189610abe10fc8e78171005d045e08a8291001601f43808c890ba21c34778840d1d19045608a807d022e002c5be8dbb17062e244788abf071e03649928b2f264e3acc9194115822e36ec08b8115029b21b41c880d71f621e2a08ac07d022e053447889a7022a06f40b1815902ef0e3c3f341598c3e1abc0a9c7010ea905360058cc7029a002c22b9262829b002c3808cc124ee1abc0a6857b05da3b720a6c00b24c5045e03e814d022e2afc5c48b5f02b20d9c446875123ce4c2c5c14117829a1c040bb81530e0201f408b8c9315ee32340aec6af2609045e0a6870102ee294403e811702ba30ac423895d0b4105ae581816b27220b8a0bbc14d00fa0b4c4d38c2b261606f20acc7611c8e1aa497c8b8282a70ec447783930899053603e800b2332322400585d10e1a3bc41c791f0828709bc0a141458b7212543b84143853633d2096d47d0ae20b2a08bc7012429039e1688abe81ab1c1c3828c7c81a7))))) (q (q (q (ReplayFast.packedGroup 6 0x311a0edcc8b0bd9075e5b8822083a30e848a041c3967a0a8a057c70f0e72123435480af126d06f621380f0831306ac0de415580024a8c00181b881db4ba401540c387ea03b201fc03f11ba354c07d8155119e11c40614155807e23746a980fb02aa027ca3480c3086a0d147ec83ed247e34da0aac15523ae030c22c802a82ab10d40aa403f90ea11c40e185c7013e00fc08781e1035210ec0c441c383861a8c30841c3838611c401f927f094a17dc9c941c388763f620e0c5bd281906f65d5901883430cdc18993fa833f120c33d418b8dea49ca0b5c00113ae05ac0018aa482fb14342cd41778e1e0fec93941758dfa0eb20b8c5cf24120c8476e40cb8e1e032a0b5c00103d1058e0038d4682bb000452c4159926600041e28a6a82af1c3435692dc80cb000c032415380024a8a0a8ca09021a2ef202dc05b183d05260008c7482231744088414180020ffc8fe8b5e826f11dc390413183162df2041c0831f69048e003918a822b2a7c08a824d0df22afa08acaa1049a2c12072c10504220392081c6fd06ce400a080c50d0bae3f0a06dc13d093d02ce13980b28197447c1fd8f14818709d4130802a813300045b440398002484a00fc4ff00021a6c8b58f2d27f6107c0278c47003e4fec796804f1846090419d401f8d3645ac9fd84771d2e3cb404c84d521f2140c06592eb08f211ac027841f003e33cc1cb8039188e030c32985ad0e5e220c06d93e50dca0cb436389ca81b723546e886ea803f4fec79680db0a9a097411e823f27ca1b940c98141074e341400f892481b7107c00b40cb809e3b2c4e28261088d00e6755823d0f0233cc9c38d470e5e00e436440c38482040c679409981324fec796869b08d611dc27f850303d64cec09882fb19e604042a74099a7f612e4100820b08f211dc37380990dc242ca04cc0c727f63cb4027841f0d361a2c375873f184634241398098814f0fd453c4099832a050a032c0010bd5010609b800100821ae43538d4700ca1944220824308ee17ba032c0030e2e4bec0a140419c9a4a1a006c0010231001e27a84ff00ca029c0258047000e357402080c30b8a0032020c7af0081003600680cb04f101060038d5d00ca029c02580470132001c03280db00820e2413d40418006001c0208d5d1d62468206dc38f000d032e0fd81ea80830194053804b008e001c08a8d5d0a7a010204cc1db034607aa020c8e90d26000404c83892546162c0fa85090b9e393c01a84810332076c7dd8cbe800f019405380470096010400c823f05ce0c046e88e4901b602f406380cb06aa1cbc39f8743001a09e4003823103324a7c09185550af646cc6398d0505c6296416a8399029a052453c414d8eea08ec46c81b88247036c03280a7009608fc18080c70e8602f4023800d0462032c020804f08fe048c93d854702e9048e03280a70082013c06d872f00960064003929f04f206646e8823f06020d5439f8e811c920b9c68282e304f60e1c328812314be0f1c53c4123829229643ba823b0372109c09141498a7a1cac3ea8d0707c5019634d9039022a4fec162940b047e04549fd8909009e1a6c25580db26ba1cbc2f8844700ca11742fb8c9c828b374c15d8d0a828700046fb413780020052091ce1b1bfe1cd470e41178002275a08ac17f2709036e11f83011ba24e1435e86930dd5029e11f8281000609f204bc6fd10f64d5c42e8425049221043404081810213d45f94081814e02042128f7d022a28245f384950d2e036c5f6883b111630e2040c6d1022a282427984951fb20ad486b80971116020208ac49503764f8c7dc82e707da4f8c0cc8b9b0dda05141f28019188e2c82088cec90ec103fe06982cf1c8503c637e93c702e61cac44487d5019f033c15e40ed8e021ab433d884710ee22243e5873d0b324e5a04cc099253503a63f9934e81cf039c77a8bbc81cf2b1c213800314e60b1c43d40df87122e6a06bc6ab01d102fe0cc87e28173094c1278b21000629ca056c2531f6d02ae240946c814f1aa435681f317e1028612982e9205e20a441987cb0f6a2e2c1ef4099800637da04ac46305dd0226063808880b7227402d408981760e0a03ec5c528f100061c3800080171b049f2400180021f74005406b884a18ca01fc67f23ae00aa017c6a304c218e2005c02f00161f4401f802f00161eb201fc02f001649743bc401b90fa1e8c00d824102ad00be000941b00d600fc3d7802f0016122c3bb406b800200fc4288001007e0dd43d7802f00161ddc1c893b52182022409b806a807f000401f86a301e100fe017803f0aea002c7578776807f0004a0d802f001601f401f80990eed02263a0845b0ecd01f6017800b007e1ddc1c880d7001600fc017877707223b4400093b5026e1334035c267188500fe74c802f805e13fc03e8001007e09a4136403f80fa002c01787af00d602b421b803e80fb00bc27f807d2836000203ec02f0f5e002c0008777091200bc3d7800b000232cc6448777233201f4996809480fb0dd424c807b00161ebc6608cb30d3e13d472685870f4630dc51980ed0a06328c10b8105120e31543c28cc505f23032017c001283600bc00080890912002c461877d00fa1abc035870d2332211c0ac409598923192044c089005e000400584890efa01ac01f807d233230aa044d25d005d01f65bb8cc080d739a4644403f990a) (ReplayFast.packedGroup 6 0x4a7c98d81b483f3274410b8a9a83df11bc23d854e83ab186c32e81d4837b000c148412b8cca05aa088cac31845040e1dd807881cb060c23240d182ea000c01840af9d4a0b5a04bc5cf26bd01661fd934080630a5c0888387124a03940de80af00d624cc37e8031126e187404b872b124205fc3ea911f124d00c6088805901ca02bc095802300d624cc01881031241016607281bd126202bc035893304924d5c9e38937111239ac2128059125e173c3f780d081cb04ac011806b1266196449a81bd12621bf44238889047a24b496080d1870e2492057c0e5015e399449840af81ca034403589330256008c0578937278e222450340af8256008c494811100d624cc37e81bd126221e440180af124207c4982892b0d521abc15c893526aa24b2057c12b004601ac49993c7111204440938387124a1fbc1fb80af0b9e1274497412b8f5e0392088c06b126607bc095811112564b9c4968387124a13fc1fb89311216224a095c1bd1216008c498806b1266044449593f30fb22224000892507ee42d492593b3082624dc35486d3125e07cc095820083df003449d41bd84f607e2088cc7f127601ac006893281cb07bc49d406b80ca399403540d19d3224b2035c06b126203942aa8235125a03440de8111126a24dc35493fb08da193a035c065004624c4072806b25ce24b2072c72700c901ae01180010b0a1c342e8869b0aaa16843fe80e500d6345a072c55514c60fdc11182190b2224aa011c02304c2296a011c00114e20a940008a7104b62aa412b8a990b223a64546802315063bd41c48dd90516273a011c3f700462124072940e854b0f1449c42a380021fb2150c0011c5d0a6e27a8d14852f0004523423b800208ea0dcc00103710a4e0008b1a8523000416a428f8002292a146c00127bd09f600092ec83a300048f040fd81fa074213dc001250d09d601282f484d70004988426983d62e22002c6c10009099e000858a81e703cc31b42618002483212bc26112720f1412b426191862aa412dc0011c59095e0008a7084a310944fa424da7ca0b9c71542438902398a11fc8f3280905660fa925d02b108de8ad834b20a507d600081f4819f07a41cd8003019e2aa2119c001172208dc592823f046508de0018001046d08fe0018b2507762e4211bcb91078629d2119c3bd14e908c62c680648383089403241bd8d5a0442078cb6b01e22d7a02ec05d171103c60788b40817302e4569418f8c3a05ca0c1c5850b0e01920bac18f030639940ba4183831e39940c1418f83de25820c1c1ef12c23a644a8895328064cb44ab417583de25844ab822102ea0fd41fb894d071e252a0bac9531e0638e45b3915312b1051e9c88d02825f1b5484888570dde0afa07fc67901b103c6a0280d881df4e2431a40e78b7a160c30c40df82a22c82069c0010f39033e1e1806c817f049403240b981722f9a040c18f00c901c614a8e3080db00041038977164201c45f3838900022e6ca0e8ad31a0e10040408237177a1bfc05f806d20e62fc205fc38d11d6060a040c00114e650745698361175a02045de81f124d628241248f39011a335c19e408180025074569838b0dfe41cc43b8bf11c721f2c34a91f305ce1a2c3548d9d20ba323c0a3816a80e300045908a73040e25dc0388ad301be000437e808123762fca040c001017e28241ed86fd0d3e02045d6884710ee22243e580cf177a04949358271071a311c9cb80ef033a2f52067c0010dfa21dc3e5885d105e0f6c683842704020b1c0b9913d019e2fc2040c3db0002341c05f8a091a4a2ef404081cf17bd020637e8001042e04bc5ea808117e221747c0882f059a0b2205fc6fd000204741c48b9b01a6039c2e3809f017e0782073c00107122e6c9598249175a039c5f88d07037a03c45de8425112d034e3528699175a039c5f84071800229cc185807117e633a43338bf101fe28245e980d3177903fe6748bf10cce0d8c05c86fd02ea03fc5d64071800202e418586fd14e625dc0e0865d059a05ac1188a0925660e240b18b9b00e22fc2118c00101721bf419e84f51759070600080b90dfa29cc4bb8231141208cc5de81250712341c1b08f811cd6085c21281c117bd08ce000823309fe2f7a119c0010172084c9ab8bdb17962fc430d807f02d508c600080b906164acc9ab8bdb17e2186c0b1816a81a70d8c05c86fd01a639ac72186a9084e0b9c6d38bac840f0584032415982860004966815900f2050c50b415980f2050c0018159078624c20acc3c500f3050c000820700f24b3458b83d3000629a203cc20700f208cc118800307a60562119c065040e000411982070abe0a3211ec00304730004779410981022f52048c6c3200d01e610380790e021bfc048806500020f4c0848b67162104260008108846b3a64032407980ca081c000807904670f341e98e991626000c532407980f2081a084c003180a298a048c065040e000411983cd046a2c444f0810901223a645894235840e0f4c000800314c6271c0848091085108ce5b38064846300041e68b18840f019463f8206844315bc39342138aae0ed2103c0650002259c37f814312da3a64996896884031bf473588790966092440190b683f3399449d41ef8e2e01920a1ce6500cb01940a141eb8e2e07a600083508263513409841e580022ecc1dd83c3168e000c5404027804e)) (q (ReplayFast.packedGroup 6 0xe6c0328001009a1bf413581330e5a1d0c68381e90b1a078c0a98009020a06a40af806b108e1fe444487ff239a4e9c224811683530004032858d023609aa0afc153009a3f3c24084f315ba034a004c2250b820a9c33881dd0bb206440cb81a902be00f482b800883c7370c13c411b844a170478e807b0236065428088ff09e6491a099c1e30002019413582250b8208c430c85e70265078e032826b0b1a019411285c10c321ccc03282250b8207f42ef81e30ce2038c260811b014907f6032800100f61d8a0aecc6b05e607f2026c15d0006013212bc1bd028108ee97d80648387060c75241938b7201aa0c0c8130c0a12043fd91891c723b8a0bac71701a6000c11d41038d2a070c12b40d1820605d2035c0d103260344035818081a301ac068925d04c1058e35680d881a301e41e280d080d7058c130806b16a60eec000816304c2230c5d88261179a084c1404163809e058a130c079000209841338003112109ee05b806484f3047c338426184f2099a035c26100d609ec027925d02e909ee1dd8261000209ea140ce99177d09ee027925d12d50986035826682db0434971406b80d60984000816d0dfa399400182870e1e01e454883f71de23a648774279800609e2130c003050209e20b6c00304f501aea0e828100060a240358afd14462a5c655814d06c6314c37f8f7d1e9230a419e82491cf618da035c00304c2000c74c8b67051601e4543816d24ba01aa145c00300f229fa144c281000604dc13c4193800601e40c9428780f2299a140c001000601e4448427b80f22a4a13cc079152d098603c89c88137170410d82250aee026c2758c2306f62b0c6c1833284b7109c0b94257a7161a2a126c1eb2051091e03c8022825719640954115982a1ab4609409981320452120c2f327223cd207fc3f50b9e1cac72780970faa120435483df0d1203fa11ac6ff0b9e142481d422da83a07ba113c26f04d9088e13c8280843332fc03242018ec60192084c10917e1078e0ef8f0103c50686a4187888247048c0d041378d3618cc39f813683ff07fc8ce401f8802007c9ae41efa83600e20f2cb21050e29720ecc3971049005e9d880170c69074e8548463243248c20e8c00302a506ee982885d1e5a1aa43d88249049906e6356868b01b106d662381a584e2417a033d26100cd01e61e183cb055a01e41ea806c80f3497403c41938002299a0c0c0011629058e0009374811b0234911416189b20aaa0a6c43f0297422403240ef94761ab451c400f8d3613fc0bf800f01de308a0a4c6ff0e55051669c8d9e824f2d044f9808d157d048637e872a80a31a640d481a50052048402840c18b9e00d205ac01b03c902be00182688083000405787170082054c00a81190182109c05a828c8183010438b8001015e054c0fa8563002a030432d8665022e07a403f822d028103060208717015e054c0fa8563237d010605780010e061c5c08c8065000e000c1c492b3037210041c680410aaa0a8438e8563293e03040a488890e76172c4f1854903a6116c14481270cde051451f41498e2e01940008119256609249e240418e2e000c0a48291015e06e438180c102960104826414b8002000c00a862100fe13d40a64149815e000400181b90e2e019408c92b3002a188428380c10a3a200c43890dd0eea01040ec827102c5030638b80010232000c00a8427047602d634b84f51eed02be00081190e2e014e72680648083199412d4007800e0c2c38b800100ca046474581f103ea014c00081190e2e196c3328117008207a2029c717086e0502003c0af06161c5c05a800300020194029828f002a4acc0b18006816b02d438b81590df6054c9968140816b00040608053816a199438b81190616188403287031ad605240018389256604741be81b90802527c67d836700a5052638b81f52266054a060c01500fe001e38b8065002a1a4c08c830b0c424f1c44480c100060e249598775000e092400a871723222f6ca4f82bc81831c5c0fa81530526158c23440b583d6000c12d40af83760032027c3c502c201e2026c14903a22df2017ce8b00c9006e11080651f46115400d915713ea3c4c8448731009a089c02780af117e0c6401780b5097e16a205ac4bf066102be03d8abb009a006c8ab807b0e62013c4fa811306321fa41ca8f22809f013c22f801b22ae1cbc844856b1f4641ac3928084809f15b400d89f5009e060423f404f8ada153a026c01b21120134973804f010b0dd401c404f803627d47d18f13009e0c6445f9157010a1a1c25f8f34810b006c02687c522ad013e014804e809b006c789856d1f4601340278af0809b006c2b5856d1f46116c02688be80373e8c2178085003616dc027852908aa15b4015814b032210bc22a8fa3010a006c2db804f0056052c2de86991d1615b415990f90d1222a42a5404f8d3202ba00dc42f016a021434c842f1d163e8c17b801b009d02be17b804e810b10bc22a8c47184615b40f78f5d1d1602bc7d181b50326021421f84550a9a091c2e5803b0e5a1a7c392919902d621dc71c9217018107be7458fa3036a064c22a8247048a00ec396873115f6060439282e1007106d621780b5032610bc22a8e8b1f461cc401d81b50e623c5c18480bd098506d622a8c22832710bc22a856d048200ac3b3814b03de064a027c68b10b61a3a00cc019009e) (q (ReplayFast.packedGroup 6 0x17e04d81d9009a466430e805f023e211c42e881f10820724173829b00d6424c13381cf02b2085c733429b80be0764026809b0d3e13d48ed82c9000e078c5638249046b47bc01c41c9a332013443c878d108e22243fc811f0c3a1a7c03383ef03320e3c0f5870f07ee1fbc42685cb039208d403586b509ea476c159815904924a547fc4235a4e614240ac81c503c5017e02f8e7500d61a7c81c800703c6056404d81d9009a18741c781eb0e1e0fdc11a405f81360764026861d09020a6c04584210b9647ec1c7816b03d6193c387805e856307f4115c059041b00040f540e387ea492c0fe838f03d5038619c8064819b038c0f686990312276c6b380e104560be45149391019a06bc93c82b107dd038e0c486990da20be41068c5501c63cd2106c20d0d320be40318241093a1d1439985a707de0e5c1c78abd1a3d0b3e1cd8152859b000413842c985920b2e162826685930e6c06942c784c21d8450386a9200e026a162c00305490b0608f8003051d0afe1dd82a2844f085c11342bd80f2057215dc3bb04e10ae609b81ee856b01bc099423ba1820192042c26704a609b2033c067010a13fc06dc389000d019e042801b000213fc04281c324c22af403380db00920624031823b093d01264e2804884772af400e841f0476028a06dc08524c20f9c0e188f503da0e241ba83e91f360efc11680da810b0f9c34f8389056a021419542b587120f9c1f882b5239e351c0b5870b1b3a1aa480342b589ea0e24124809b03b20ace02680d3158e054a158cfbf01010a9603c815484af01e40df417b87760462078c07901d9031607681c302a9001e0fa809b03de466402680530386006c42e882f0e561e3c30e818301e216dc04d905527a6243c0828425085e0c7c0bd902f018a06648d4800681e321e440b82a501e2095c035809b10f2205c3fc850d280a166c157c38f04e107761dd8178822f006c0a08117077605e40c88bd1056d045e0ac81fd0e1a17449d6409b8002026c0ee40d991121cea04dc0790776045c00180d8800f001c04d4011800e004210ac00704290026003800880df001c0374115800e0452084c0070211079600381e4836f001c0db4127800e049a06fc00701bd03be00380ee83f3001c0fc40b9800e02e2078c00701e10176003805c819f001c067406d800e01b20a8c00702a105ae003816a814f001c05342ab800e4de2153c007289505a60038168854b001c63c424b800e092a150c0070f050a7e0038d06852f001c9564293800e231a146c00718950a2e0038c928513001c5e54287800e300a140c007190509e60038b5e84ef001c60e4271800e2eb2136c00715c1099e0038b4084c7001c6124261800e30fa121c007185d08de00389d08463001c5094227800e277a0fec007165d07ae0038b2083c7001c5a841dd800e2fc20e5c007177906fe0038a9a8353001c58541a3800e2bfa0cac007197506460038bde830b001c5fb4181800e2b520bcc007173505d60038bfe82db001c5694163800e2fca0afc007141505760038a7882ab001c53d414f800e2bda0a3c007151d04ce0038abe8247001c522411f800e27ca08dc00714b904660038a72822f001c553410f800e2822076c0071509031e0038c6e81671c04869842502d901460038bf10d5a2fca020c16304d1009e34c91150b76284419f88fd02b9005605e80c705fa0a7a003c001002a001c38b804d004e4fec212869510ea05d437d826d0492010411b8051078e0a8a020c0270082048a013c0010e2e001c026801504da09dc0138263037d01460008015000e1c5c026826d0d2a13e438b80650002001c02684c502aa005434a86fb007221d49fd8cd1044e2b9c0ba84250862043c20b81f50ac6060403585bb048603b2020c001002a001c38b804d0166226401c40078e2e001c00080650082005408c858d022e0e2408e80510745045e00080150232010438b806509fe08942c6803903d601ec78e866508360654082815509e605d421381791a96050442a814f0a024bbc221811682171a641958147065d02be2d5806a801b0efc0354007823e001c006871700ca046c11280391e3a02bc082810a823f047c091c0011881047e006811b873602bc02040b79c720b72057c7170df601e40328225016e13fc0aa80ab0cca13cc0ba8d9f084e20bc31786290ff2092437b87ff2566103c794803880a3170411294a3151209c410d8c4700a219c200fcf2d003e003e0078122815702bc011409b93a627ca008cbf317e2437c5d6400987360194135800908c2054a004c0650b1a002404d826b00ca08940088d53034613ac0e58d2721950046026839b01a6109c0008065001209ac04d85c1225a07a4112831d022e02ac0d1807b1512077c4fe8011020a021c80c84b1030902ae04d826b0736013406984270002019437e807b044a065c3b18105215a486c035409b87360194055809b02a502ae2c181e281370004683800900ca01341dd8b9b044a17041cd86fd10ee1fe442e87cb0ffe1fcc1f081991512077c6a98105010e034c21393a7095e02ac03540758de605ca037c001248100260048065009a16341cd826b007b000408d85c1044a3f8c0ee8191032e068c47f807500de00f45778111061a33e404d411b8002047c03590ad0235047e08f8153020a1bf428487f90ffe103c27980d28013) (ReplayFast.packedGroup 6 0x2e205fd37f03d5021e08780f702f101de9ac826880ab1ab4130402180aa0082038c14d170d0086220843f0041015e00189ef04be0bdc0854021809a1bf4043842500ee199c0e180710042085409190d3019608da010c07108d6015c05f847902860a7414a802080e3013403b846b00ae02fc518802700e2031413f8e4101b903162de82590856050a038c057017e013403b846b1462009c062829d1c8201c406ec66702f501de0438077048d032e77a803880ef021c03b40c5828602fe05f808700ae070c23b8441085e11ac0b380c50ed2153c11a81010a5a03e4015824526a5031623b8087017e11e4220842f038610440b38c43040102fe1bf8056815f04040574087887e070c05f80570882021c23580032332013428184f1085e13fc21280850202150c06583030c260a5406240cb845602bc07d81db02c20a64798408580c21a9c04d861d02e621740748084817f11e4043837505ca021c02b8441087e013423b825908ca12f405f80c58856019205fc3750e5e03743e283eb05ce1aa46c3809a810f1094975842f00f2013401c8513018a1bf477a823721a601940da812280ef000c0f4405798fe05ac0658057087e013432e81bf000607d202bcc7f02d6032c212805700ee02fc23c8477088210fc02691990256186c0d0801b037243440b980870492056c232839102c609d408b415b85360dd4000815a85370a8414582938ba23a320dcc1c301a50686026861b02e6000405c40bf80ee31fc01c407780ae31fc1cd800300d9015e63f83f70372000c21f804d017e05ac2a180770202015c10b81a0837331fc0b5870b08ee10fc0dc8d7b00c906e68cc81b90b960eec04141b9a3324a0a073c1010a59032e27f843f0b022a8c0268003025607a2047c877101e05c4904870b09021a9c0b540418082032a041c0270266047c041808f024e0a6c13483670e5621dc8ae87db1c720b9c14993b70422000403281eb04d2099c92586a9008206e49f286910e5a013424080e7054e414a14dc4ff0105023e2798083823e056410b808303fa023c159884710ee46f440f880f020a01e414d80ab05a6416c84385551f2e078a169c193015e07bc045429b82b2047c01382170266211c3ec829a8567047c0ac8027026635bc13341cd832607bc117408f8332023c0e682b1832601aa0e6c1cd02b10a6e9db8293800209461fb81ea839b211c44485cf03371fbc106408f804e21743f9819904ce049c04781f3090212b2047c11f02b2085c0478d2104f1023e08f8159042e009c395878f024e0734082826710ee203c42e87f3011e078c904811f03360562047c11f011e066e2cc920e811f09442574083823e056410b802702660a4c1ed88470ff21cac3ec8889105a1e3c3ea807907ea0adc9db8f81000207a41b281eb0e1e38d4747924b1dfe447c17382ab061e1ea42e985d50d52020c0cc819b0d260a6c16e81cd27ca099c725804d21b6173c0f98481011e414a120d46700c108d62ca85f280d716b4035422f8b5e01aa115c5b100d507ce2d9806a83df125403541c9893601aa0d7c1af00d506c624e806a83571244035418b8b4e01aa0c4c5e100d5055e2ef806a829b06c4035413f835601aa09bc5bb00d504062db806a81ff16d403540e38e1a0402068c04f01a1035e34c8240809704dc116401980960062066cb670299017e0c1852a804f033413480d70d52009c803805e804f038c0f79199019a09a434f81fd027e056407f806b03e60fd4026884710ee3bc444487cb0536174416e827900360a9c0b98249004e08d207fc3f501fd04fe06684ff04d1038e0fe809b01c601ac0f7919910ee1f2c42e87f3108e2224026861d027e07cc0f791991c9504fe066826907ea035c34f81ef009a1bd439d83e123e6172c0cc82e70cf2418c1df8267054e4a7415940e3819a09a40f7919907ea1a7c932827901c6056407fc18b01fd038e06682690d3e07bc8cc801b03c6142481c81cf023e14fc13340cd8da2033402080d783de466442388890002492c0f540cd81c61a640f7919910ee1f2c06b813f019a07f40e4813f01ae038c066815681c707bc8cc8847111205ac35780e320b904fe0c481ef2332035c09f83790dda0f040fe9427188607aa0c4c0d7031207f434c81ef233221dc3e5822b03934dac17381c88457035c0c4815783fa07bc8cc8847111208aa06bc1ef233221dc3e580d701361a640ab936b05ce0be40fe81c99c6a08320abc0d70392026a06bc1ef2332211c444885d00d61b4402686ad1d6a055c241827904ce1a9406b8d3502d6236c73c8064839301ac0f791990392006c0b7c16f04f1072603581ef233201340f18509108e072415841f38e1e083209fc6d10d5207cc02040cd8da207bc8cc82d3019a16dc00d8279260e05642bf9155121e08ba066c6d105a6099c0f7804d03c60a9c066809b05aa1cc40f7804d0c3a1b448cc8d871d6a21ec563813f05ce120446d824904f23cac7ee8d27285e0ca216ac26703c6033404d81ef009a0a9c36882d32332361c5638b0121a103360f786d105a6466406688470cd2222413c80e3259d0b4e3549007008108fe24185d7047d0b46385816a8563222415842c983de013214dc5cb0b9e409c03540cb813607f4065820c83931a6417c936b278e454c444880f00c612042d1819907de0e3c1f8934103d5)))) (q (q (ReplayFast.packedGroup 6 0xa609485c5009a4f1c444801d013205642e787ef01722bec2208073030604ec7c3401380220e2401680a5000a05fc0b3804d018200a4009804302e6094c05e809880871bf4021401381820e24009804d02860a9a021c879102e02c2016c389005a00143988015009a1bf403b8297034e05042868f0903320a0c108838f04a2010c9764077805a00143988015009a1bf409f8283042207d4021c293028100b6008800502fe1a4c3988013009a059c03b813f005a0e2411580430d064d5203bc38902ce01340028013002205fc349802f278e222401c804326aa36ec35480d300561cdc03ac5cf03e9005600a8731002200140bf8c2300ea04fc0ad40758712004400280150e62004c0b3804d0dfa1fe443c93c70ffe205c444807500ee1bdc01786fd052e019478492fb03324cba03ac0d303ea054c843850903ee103a015c6f3009a1c3c0a980b904b500560088389000a05fc00a801302ce013437e80a510f2205c61180d3005600e43a28fcb018202f4014842704a601d40b8402b8d4e1ae4210864e802b05ac0028013002205fc02680150d26029401280e5020e0302014c00502b100960128029005501de1c7900d02b24aec0f540158712059c02686fd10ba1d4400a81e8808705ac37e87f910ba20b43a8804306ce0594095825300ed010e1348169015900561b3812b0db5004e0028043014a005414b81c3018214242478745002205fc02686fd00261a9c2408e4e802b023c009c16b071200140e180c1002a01340b381d50026046a047c005091e1d14008807f02fd00f603c8118802b010c0474005800a0e240268011007201942bb803c800b00041c4800502fa038c0c4804d0dfa069c0048250800b04c41c4804d00222bbc81c81670dfa0684060801310ee4f1c71c885501520054002821f041a0044577924b00ca1aa418641a1802209ea098c0e3026206841f6868e826304c40d041ab8dfa142443c87f51006034c213840f214612ba098c48101c6062402686fd033204c482c80c082630044070402b80560bfc345868f09c20182054c26902d604c405441a7a4ca05020d0c011038217042024189827e0e542e0815b014a086c0088389072e01ac115822303121a1401583ef05061d3410f875f075200e2071c5c1009a0044264855501c604fc0d0838900d608ac9a4801d2696210c841925681c7038c00482ca81c70024071809b090601340b381a709fe06ac0c7824f01561ab475a41ab884a109c2b580c0834f06f413c40e38136120c026861d0dfa038a0b3c01102ce000c15a41a1801a08ac3d9818925fd05f6008869715dd059e00880790245050e008806f0027000400985130c420bac396826b0012023a058c6f302e1004e129862107361bfc289801100f221741dd8119105e09c421380b1015a05ac0048065036e27f40e9935500264302007c00f279903060e880f0812f48241908096811f000c0fa8003239e054c008817f1ca61d1404780a4817b02940608f770179029609f80a4817b000c13380c104d205640f180110266473c0bf85cf0a1202f40dd804c8183000c0ac81e302860664060813e828700440bf800f009a000c0ac81e3014a173c28484f504ce02f6001815903c6473c43b91671c72075c7b687ef091607aa052c1370e6605f4052813702b60e54035860d02cd029609b822b02fa04dc399801100d618340ef82830342050c61180bd035602920d0d16f0356308a0bec137002205fc0d0817d039208aa0d0cd5d28aa0fba0bec137002205fc0ad83950432059e141802b034e01920adc1b1045500b62e2813f045600b40a6c1b1184504d630e86fd0ff2468c241827102fa098a085c055249609c2063c5e904e102d6647884d0a1a0a2c85a8288802300440ec83890012009a008c14d03b2013405a809b0c3a004409b813f0dfa031c033822b0902056a063c0b5002204dc09f87450e66031c1f7838905e20c8c1cb81df03c208ac035934909be007465f927b003604d2063c0b500220f9c1f8809b026e04fc1c7822b00d612049488143231a489c1ab865702d502d60088137027e0be440e83ef00ce1d12008c1d9009a1bf405a8011018e0be41f783f100ce401c0ca86a9012d031e0a680b503b2013404d80c700ce0e241c780270216120c15d410b8c3a1bf40ad40c7813605340088195018e0e3c0b140c78b9e0764026861d0dfa1c3c06340118da2068405a81d9009a042c04d86ad0022090c2418eb48023026c0ec804d0c3a1bf42e790df02ce098c00d82770a1200441738ce3055d00462e786d107de0fc41c7903b0e1e00420b3d0df0da214343869081058d042e0ec804d016a1bf434c82f907de4dac1c4838f07e2009c04b92ec816b058496b80b50332076402686fd0002042c04d861d02ce06863a2848e82cf026c2e780110e1e031c86f86ad26ca19dc44482631022006c9a68276818f09842418fc301c61424145801b018d042e1c480270332401c3548166816b066427a80b504860b341fb8ce7111e042a05ac0b501360e24803838f004e1aa497681678b3e1f3a05ac0b5101e1f3c0b0c389004d02d624190210b3a38fc05a828082b7407c1f7414da666123a0a1cfab07dd045ea0d826a8217098c00d827681ef04fc03540e9827e04dc11740dd8692233c6de8d528197462404d40238d5e008a062c24928d2) (q (ReplayFast.packedGroup 6 0x2af4008809905f21a6400c8d6718aa011c0884019812202240088071013200641c48ee903fe46741cb841d0412523c4ed8080812302240088071013200640f688f503fe46741a68209227203f40404089802201c404c801905f2018c80383ef09c20e5c04481ed11ea035c07e91391cba024405d80eb1b92062c040881d11fe4e0c3a28577032d02460f688f51d56035c052408985f20e541cb900700c613841f78049011206bc00e809d089d0076051801d00c1022617c8397200e018c27083ef0d3202446e48e5d03de3152024c2f9072e0fbc049806280330be434c83970d1e02241f780190092024e05d80931b92053200cc2f9284a28a41ca838903da23d406b8eab1cba0064052c3830846029200cc0bb06e6006413f40a585f21a643478091014a06ba044c2f9284a28a434c868f157a08141ae8f910122003402481ed11ea3aac0448423014b0a1432940498092124c20340998002026c06786ad0132005c038804d0c3a1bf464788770ff23ad476e8e390902172c05a80ae813300040678071009a026c30e86fd0022217443b87f90e5620bc4208e390ffe1e3c356867d05ce0e2401392a1213a4a24086817b00ca02541f883ef033210340e340958dfa41746ce816b0dea323c224852080e3045c0b040558776037a017c02f008605fc00a873100e2015403ec013002a1a6c37f804301361a844238877111220d403f807d010b0004085407d8a121bfc981819900f901fe00980150d36033a03ec483033e4654818405580aa005c03dc1e3000603c202ac0170736054c0178013002a1a6c0b38701008605fc398807101361a84396887910ba205c3a880650aee089430c85cb131a098402a91d880e3055c07b402f800200bc0378017005e4a84380839b02a604343fc8e85073e0924129804d016651a406940699e5a092456c405d870e0462017c389005d01062e5822e805f005c8e780830b96078c012d3f31112066a011c18f0135006e07d81b3019204e200bc01725d6005c2b680231eba1da4105801b214214b408084f10469006e01280230ed215b47ae820b002e01fc2318001062e088402686fd0386006c04a80f90e96115427f8abb08fe13c418184250a5202147b780710365009611e802380463a24110814a8047008c110816b005e000411080170386013437e870b000600cc2b688771c7200942e58edd22c21aa404d869300ba04043e284f1143e082c1db854e804b005c00082210006070c02686fd0e1600cc020829f10ee38e42b684ff25da017439881010b9e01948b0845500f6026c0128abb058636142a5405d8442006c02686fd0ff220b48ab8425015a01ba020c221009a1bf400d87f9105a1cac3ea8001002e1c2c2b68ef11b3a172c35486b309fe026c976869324e6040400680af22ae0664595842507c21a2c05682ff030100ce128857d010500be110802e802f006c11080170ad62edc212804d006605ac0208003015101061108017176e00cc0b5804d0ad610940204033802e02642b68221000202545fe80390ada000404c809502260c5c00b8bfd2812118c2de92190a61005e2b6801708c600cc21f80f2806702642b68001002e025409283171eba1d2c3b4801b038601740e984d9006501760008017013215b404a81250047088401c40178442006c2b6800102d6005c02e8aa30e16013430d86fd10ee01a45ed87d7084a02e4295810100fa008c35781d5035101f63258edd0b9e06fa02ec017044205ac04c81050ada006c0e18001019a10fc03e941f00ba1c043df839f0492226a02ec269023607ac09981e5024e19841b1812f200601740818cd2802f026405294790e62005a052c0030442006c8cc804d013204143fc8e85014a09341cf8268814b05ac026919910ba1d4409586af0da90266110801b0ada1adc297804d084a026400180a502d602a630d8173063a0932052c56d0a5a04048508f5d0ed2082c26c8234813315b4110852f084a1adc11c804d02d601065518068800b020c013813304d2052443b87d51c7200140268099013601040cf867b090203a204cc0430d2a07f400081eb011f38d46a28058800b09a443b8e390106009c0998621000a0104310800503fa05243ea85130b82129c00081eb1dfe38d402c819905ce1aa43488075090206aa03ad1cf10ee38e403a90b5013501de0cc813f1dfe07f203ac3a5239e21dc3e5804303fa3bfc0cc83f300d6172c05f404380261a5400a402d80861cc400a85c5026e01cc8e7807500020a7c016407580e6171c06940738b8e000c15281370b8a010c03a800307ea01ca03ac043026e1cc400a85c50b8e06140ba86ff005a0e1c14f4073805a1bfc078402d90ee38e477886f50059010e2e081370b9e010c00182568087170403a8136805b1cc47288e4f0e7a1aa48e5809a8053000c15e40158002005401e801507860eec1c4811a802b003c00082ad002a00a40b14015802a030437f885d0f62004c016816706ce3cb4124826f04ba0c5417383970d1e325c9fd402d802a0304007800101361bfc0b3935b02c60f0c014c3bb0155003e008800f002500567e5801300224bac3a280e11f96004c975874501ea0192009c011009a00140bf8015005a02941c480131f961d1401481f502521bf43fc882d18ee173c09485c510f2208c7848199050628ac108936f16b5) (ReplayFast.packedGroup 6 0x6637f809b0e561f54423888900321ab437f88471112018c086839b0dfe21e44018d9d0dea1484212800100ca034c01c8943003f025402640198136057c077823107ea4e5c061867b0e7a06640c984810081002e06086ff0136003c4238889001202140058003000a030437f800f0032211c444802f09e601c400f401580020a22005c38900710026060809b0dfe1ab4004800b108e222492580468017003c37f809b003200bc4238889001612340008c8e8017026c00786ad0032002c001824b0289002e00286ff108e222400f800f003200140a4878f00de04b415f40098dfe05246cf87d51082026c42388890d5a0fd4964819f0e7a12042e58055272d0016000800f000a0e6c0f48009000a0e6c0a9804301362d140b34009800a0e6c0a9800f000a0e6c0f48005002a0a7c0048701077605b41b3907301361fe443b885d040e191c742880f0f961ec49cb81e70016129c0848697018a025c01b839e80170054002839b053e00241dd870102da41cc43b87cb272e06648f982e7108e2224919816b10ba1fcc04d802d04e2008c014802b1f9a002c120402984e208ac24080490951008e38081491b3e36743ea87f30d520f7c17393e50d220134240917c80130a7c00780050776008c138803f00121d14a3a40238e0200b443b80790ff238e408c87ff00ca506c0268009084e1d1440e805100460e7404a401583ba00160028015005207f200ac02d001e0e2413481e303d601f403a40118e1e21dc6ce87cb0d521ab40088e34800b0014001803d000a00541ed8401053e003c1628035000601e403292b301da0924139804d084e00ec34c8022806b000c0168034802b0f6c0028401053e003c001802d002a00d6125837d19c212147c0819900ca08444184015801e000c016803f013e013429e8121090a1f540cc80dd07420782008c20f0135001601381eb001e473c43b87cb1c6a0b9c423888907e6078c1ed82ab002202fc02c85cb26d6001434b879c802300b4007815904d2473c0bb8074801f00548e784ff00220564423887711121f2c00f802d001e07f400081eb02ee1fbc03b804a803f473c04185cb033500460008011002a473c39587c300e60eec06f839e802300548e7803510ee1f2c8b2882f251a22241ed806b0022000414f82b500ce41cc026809b10ea007a039c06b04920eec8c580b8806b01ac27f8015006a00bc0a9807184fa084c0a0406b800e00d400a8011239e21dc3e5884711121a7c8f982e700720ae46b2804d049205cc16e802280cf094c050862d01361a4c16e406380020a7a008c01502a610940088063084e358c0264063802a13d41334011802a004427a80d3084e0b22008c015239e018c008801509fe07d2008c2b50bf2004421280670492094c31d804c80cf1cac3ea87f91d0a211c44487cf07760e7c28c8001053e05e48f9938d05ce026c34982dd1a8e0b4450e406380c6019c27f806b002a0ad2035c015239e01ac038872b0f1e13d4039808d01a501ce00a82be80e3047c0418847042e172c40f860080d700540fa4067802a054a031c01502a6001c00a8027006a00548e7872b0faa1fe474280270d3e018c1cf8039049247cc1ba93dc80c70054013810d057d012e2e5806a801f003c009872d21650056001839b0da201e4032806d01da1c3c1fb86ff0096048c00a815502921f546ce86a900c60a3c033838902b9019e37f911f1c6a026c17386930d1a4f94240917f0099018e001807300fe4acc08e815d043a06644294015800601e402580ed0dfe0e6c03680650d3a018c00a815d17ba4acc0018f9310a606642df4063800601e4025812301da1bfc1cd806d07ee1c3c1478ef1108e1cac2e5881f11121f54031815d005e073c14881ad20a206fa031c853271a21640cc81cd0135012e001807901da1bfc1cd806d07ee1c3c03280070d3e012c0ae804d0076018c1478ef1090a21642e581990561018e2e3809f023a07840cc84848077000c0d286ff0e1e05540a484270faa367471a86a905ce1a2c0118249256600ea00ec1010b0e039c295842f0037006c00e4061836608aa02fc43f00bd0126212842727f60132023c00102f101160fe803580020772008c043002205fa00ec22b269201aa003c38900e2007400c8007006a01140fa8011004e011c1dd838f021d011e02686fd10f2208c395878f004e011c02485ff042e172c0a9808b038e01560cc81f28093155437e872b0f1e009c1dd8217241e172c04581f30332071c0e5828d19b20192023c04d0dfa17448ff855702a5011600c8007006a007406d403581fe44b2003c001071201140cc8071009a007404d8019004e001c02381cf25da173c01a8152808f187437e87f9008e14240a94047a606031a003c01d003207140034045803a026c00c806700e201341c4838f07de009c1738045002e070c09a404580320044038804d07120e3c01386fd0e561f0c01c837500aa0e7c124823a803b0064033807100220e2417c8063200e0fbc35d8397008a007402380bb03f6080c0d78049158619bc04040498d3e315403083750279011e80386bb030e23f402488f4803b1aec17c8f85083a07b41bb82a9003a062a022c019031a05ac3858397200e1aa40088389004e018c023841d0089011e082824901fa13741cf8017038a06c43de829711ad006600080910112))) (q (ReplayFast.packedGroup 5 0x175c3868edd1c9e3944354848101950006004800b000e0004009804d0dfa2b6c022400b8046001e01580018016000400180188003002c1fb80070036013437e8001056a0a8c069840b01720cf2005c009009a1bf4002801724ca00940a04007807200cc000804d00720eec00386fd0e561f5401780098072009401c800b000e002434f80050202006c00b80650306115400e80e70a56044c2178011192e240417b86b904520032005c00500a6003c02686fd10ee38e400d8005002e000401282b5003e07d40a080d304a60afc781840b0679002600d804d0dfa002401c8847103e00840058001004a07a43ce801f06ce0ebc950400b800a005c0d1800b044e1802010c0090072003e02680050002019401282b5003e094c0144009804e00dc02686fd10ee38e439587d5000a005c1fa800f0502065438680792466367424681bf02d61aa404d92f90d320022007c00500a600148aa842f084a33b4003801b009a003c34c80210069009e01b8007000a040400d82330afe33b48aa890f085e00e40078c4302f2015c1dd80268073014c0024037800e0014080804d0dfa005c2fc8745006e0a1c983881d022900de02686fd10ee38e40028101002e0adc032842b0716050201ac6fd0e5621dc25987d5016d00b6016802480670094013402f853e021a006c00d008900b60f8800480573bd400240298dfa1fe47428a8b2771007e0028017191e013437e8032801b001400b8025028200041ed829f001a007c58e82be801b00041ed8401053e001400b80250282323c032804d0052160c01585cb001a3f6c02d402b800a000414f8017191e03649e3804c8053001400b81410dfa3c340fa4025800a005c0008c8f00ca01e40018389024a0a440ae80a7004a039c9e0855503f2377c0df4025800a005c0a38b1d046d008e00280170281007e28681fd023e07ac2eb82548037070c002401182020182007c1010035002e0d185d1029d00260478190800b003c0678009000a002c3808001077605447e040098022002c0048249003e00041dd839d00d202e200fc00b0736001415f800b0e02001c43c8803108e222439587d500121a64008839b021a0eec000806500720a7c0bc83df05ce4dac31a801e80230b3c005c07b000a0b0400583890021006603c83f700b9004637f800b0e561f540018009000201e4036829f02ba509c0088e350d520b1417393e5284a1a4402682650245002e37f80050106172c012400981820024002800f00160064160800f000a0024060800b0032026c37f86ad108e22249258047000a1cac3ea884711120fd433d873d0902172c9cb8083033206741628193045d) (q (ReplayFast.packedGroup 2 0x2c00d8001000a005c003870104f2099c134823f0a1e026a003c01b0012001400b800706ce00340b7801b0012001c1b3800d000a005c43b83bb1c72456400a400d80021aa4356809b1e5a03549f240078002001400b828b04c21434003400b80024bac00240098002001400b814f026609b42868701000f) (ReplayFast.packedGroup 1 0x5000603442c88000800700040018079009e497401840058e4e0006002822d000100160168005000e040402f8000800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37508 : (runProg 6 (evenMask 217) (s37508,get4 s37508 0) p37508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h63 h64 h69 h89 h94 h96 h100 h104 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37508 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z4960,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5556,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7775,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,Z5150,Z915,Z915⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z4699,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R Z1070 u69 69),Z5299,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6789,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z574,Z4822,Z574,Z574⟩,⟨(R Z1232 u96 96),Z5409,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2280,Z7199,Z2280,Z2280⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z791,Z5027,Z791,Z791⟩,⟨(R u65 Z1698 65),Z5719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z7828 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R Z294 u69 69),Z4058,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z961,Z5181,Z961,Z961⟩,⟨(R Z1920 u69 69),Z5825,(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u126 Z2815 126)⟩,⟨⟨Z480,Z4751,Z480,Z480⟩,⟨Z1108,Z5325,Z1108,Z1108⟩,⟨(R Z2161 u46 46),Z6888,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨Z625,Z4874,Z625,Z625⟩,⟨(R u89 Z1322 89),Z5456,(R u89 Z1322 89),(R u89 Z1322 89)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7366,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u89 (R u65 Z845 65) 89),Z5067,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,⟨(R u100 Z1753 100),Z5753,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2620⟩,⟨⟨(R u71 Z327 71),Z4290,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z981 28),Z5208,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u104 Z1966 104),Z5855,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2863⟩,⟨⟨Z515,Z4770,Z515,Z515⟩,⟨(R u7 Z1145 7),Z5371,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,(R Z6944 u116 116),Z2212,Z2212⟩,(R u126 Z3302 126)⟩,⟨⟨Z657,Z4899,Z657,Z657⟩,⟨(R u28 Z1398 28),Z5474,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2390 126),Z7513,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z5091,Z897,Z897⟩,⟨(R u100 Z1797 100),Z5775,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2673⟩,⟨⟨(R u71 Z363 71),Z4562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5266,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u71 Z2019 71),Z6497,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u104 Z2912 104)⟩,⟨⟨Z546,Z4797,Z546,Z546⟩,⟨(R u32 Z1193 32),Z5390,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2252,(R Z7036 u116 116),Z2252,Z2252⟩,Z3359⟩,⟨⟨(R Z703 u94 94),Z4937,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5494,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2429,Z7631,Z2429,Z2429⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4964,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u127 127),Z5570,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2487,(R Z7780 u116 116),Z2487,Z2487⟩⟩,⟨⟨Z263,Z3882,Z263,Z263⟩,⟨Z938,Z5158,Z938,Z938⟩,⟨Z1897,Z5805,Z1897,Z1897⟩,(R (R Z2766 u113 113) u125 125)⟩,⟨⟨Z453,Z4722,Z453,Z453⟩,⟨(R Z1075 u69 69),Z5308,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2089 57),(R Z6837 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3022 57)⟩,⟨⟨Z585,Z4859,Z585,Z585⟩,⟨(R u121 (R u89 Z1268 89) 121),Z5415,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨Z2284,(R Z7225 u116 116),Z2284,Z2284⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z802,Z5038,Z802,Z802⟩,⟨(R Z1736 u36 36),Z5730,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2581 u54 54),(R Z7852 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R Z298 u69 69),Z4114,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z968,Z5190,Z968,Z968⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5833,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z2825⟩,⟨⟨Z484,Z4757,Z484,Z484⟩,⟨(R Z1123 u94 94),Z5335,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2180,Z6893,Z2180,Z2180⟩,(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨Z632,Z4881,Z632,Z632⟩,⟨(R u28 Z1347 28),Z5460,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2336,Z7392,Z2336,Z2336⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z5074,Z864,Z864⟩,⟨Z1758,Z5758,Z1758,Z1758⟩,Z2634⟩,⟨⟨(R u71 Z331 71),Z4306,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z986,Z5215,Z986,Z986⟩,⟨(R u7 Z1990 7),Z5864,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2874⟩,⟨⟨Z522,Z4782,Z522,Z522⟩,⟨(R u71 Z1158 71),Z5376,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2236 u105 105) u123 123),Z6983,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3318⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4913,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u28 Z1404 28),Z5478,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2396,Z7532,Z2396,Z2396⟩,Z3587⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3859,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z903,Z5095,Z903,Z903⟩,⟨Z1817,Z5781,Z1817,Z1817⟩,Z2681⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4590,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1032,Z5273,Z1032,Z1032⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6705,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u104 Z2924 104)⟩,⟨⟨Z553,Z4804,Z553,Z553⟩,⟨(R u32 Z1200 32),Z5394,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2261,Z7050,Z2261,Z2261⟩,Z3384⟩,⟨⟨(R u7 Z710 7),Z4945,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u89 Z1485 89),Z5499,(R u89 Z1485 89),(R u89 Z1485 89)⟩,⟨Z2438,Z7657,Z2438,Z2438⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,Z5008,Z758,Z758⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5579,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u104 Z2495 104),(R Z7792 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩⟩,⟨⟨Z269,Z3886,Z269,Z269⟩,⟨Z943,Z5165,Z943,Z943⟩,⟨Z1902,Z5812,Z1902,Z1902⟩,(R (R Z2771 u113 113) u125 125)⟩,⟨⟨Z469,Z4736,Z469,Z469⟩,⟨Z1082,Z5317,Z1082,Z1082⟩,⟨Z2105,(R Z6854 u116 116),Z2105,Z2105⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z595 u92 92),Z4865,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z5424,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨(R u100 Z2288 100),Z7261,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z809 u96 96),Z5044,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1741 100),Z5738,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2605⟩,⟨⟨(R u7 Z314 7),Z4182,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z973,Z5199,Z973,Z973⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5840,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,(R u63 Z2834 63)⟩,⟨⟨Z488,Z4761,Z488,Z488⟩,⟨(R Z1128 u94 94),Z5363,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2187 u105 105) u122 122),Z6898,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨Z644,Z4886,Z644,Z644⟩,⟨(R Z1367 u25 25),Z5465,(R Z1367 u25 25),(R Z1367 u25 25)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7457,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3531⟩⟩,⟨⟨⟨Z87,Z3824,Z87,Z87⟩,⟨Z879,Z5080,Z879,Z879⟩,⟨(R Z1788 u36 36),Z5764,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2661 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z335 7),Z4342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z990 28),Z5219,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1996 7),Z6041,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2878⟩,⟨⟨Z529,Z4789,Z529,Z529⟩,⟨(R u71 Z1167 71),Z5380,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2240 u123 123),Z7002,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3335⟩,⟨⟨Z683,Z4919,Z683,Z683⟩,⟨(R u28 Z1410 28),Z5484,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u63 Z2407 63),(R Z7586 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3594⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3863,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z907,Z5099,Z907,Z907⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5790,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R Z2691 u36 36)⟩,⟨⟨Z387,Z4614,Z387,Z387⟩,⟨Z1051,Z5278,Z1051,Z1051⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6739,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u28 Z558 28),Z4808,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1215,Z5399,Z1215,Z1215⟩,⟨Z2272,Z7119,Z2272,Z2272⟩,Z3390⟩,⟨⟨(R u7 Z719 7),Z4949,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,⟨(R Z2450 u127 127),Z7697,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z777 32),Z5017,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1668 1),Z5713,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2503,(R Z7796 u116 116),Z2503,Z2503⟩⟩,⟨⟨Z290,Z4014,Z290,Z290⟩,⟨Z950,Z5175,Z950,Z950⟩,⟨Z1909,Z5819,Z1909,Z1909⟩,(R u126 Z2807 126)⟩,⟨⟨Z476,Z4746,Z476,Z476⟩,⟨(R (R Z1101 u30 30) u54 54),Z5321,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2145,Z6884,Z2145,Z2145⟩,(R u28 Z3080 28)⟩,⟨⟨Z599,Z4870,Z599,Z599⟩,⟨(R u89 Z1282 89),Z5428,(R u89 Z1282 89),(R u89 Z1282 89)⟩,⟨Z2310,Z7287,Z2310,Z2310⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),Z5052,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1749 100),Z5744,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R (R Z2611 u113 113) u122 122)⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z977,Z5203,Z977,Z977⟩,⟨Z1955,Z5848,Z1955,Z1955⟩,Z2852⟩,⟨⟨Z492,Z4765,Z492,Z492⟩,⟨(R u7 Z1137 7),Z5367,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z6923,Z2196,Z2196⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4891,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5469,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u126 Z2382 126),(R Z7484 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z891,Z5084,Z891,Z891⟩,⟨(R u100 Z1792 100),Z5770,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2667⟩,⟨⟨(R u7 Z340 7),Z4362,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1008,Z5261,Z1008,Z1008⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6269,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨Z541,Z4793,Z541,Z541⟩,⟨(R u71 Z1174 71),Z5385,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,(R Z7007 u116 116),Z2245,Z2245⟩,Z3352⟩,⟨⟨Z696,Z4927,Z696,Z696⟩,⟨(R u28 Z1418 28),Z5489,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u63 Z2415 63),Z7614,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3615⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3874,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z911,Z5113,Z911,Z911⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5794,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2735⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1058,Z5285,Z1058,Z1058⟩,⟨(R u104 Z2070 104),Z6760,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61)⟩,⟨⟨Z564,Z4816,Z564,Z564⟩,⟨Z1227,Z5404,Z1227,Z1227⟩,⟨(R u100 Z2276 100),Z7155,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3428⟩,⟨⟨(R u7 Z725 7),Z4956,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5544,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2454,Z7769,Z2454,Z2454⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4961,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5557,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R Z2479 u40 40) u64 64),Z7776,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z916,Z5154,Z916,Z916⟩,⟨Z1879,Z5800,Z1879,Z1879⟩,Z2748⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4702,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R Z1072 u69 69),Z5300,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6791 u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z576,Z4823,Z576,Z576⟩,⟨(R Z1233 u96 96),Z5410,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2281,(R Z7200 u116 116),Z2281,Z2281⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z795,Z5034,Z795,Z795⟩,⟨(R (R Z1706 u105 105) u113 113),Z5721,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2563,(R Z7830 u116 116),Z2563,Z2563⟩⟩,⟨⟨(R Z295 u69 69),Z4062,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z964,Z5184,Z964,Z964⟩,⟨(R Z1921 u69 69),Z5826,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u126 Z2816 126)⟩,⟨⟨Z481,Z4752,Z481,Z481⟩,⟨Z1112,Z5330,Z1112,Z1112⟩,⟨(R Z2162 u46 46),Z6889,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z628,Z4876,Z628,Z628⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5457,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7367,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z5068,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1754 100),Z5754,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2621⟩,⟨⟨(R u71 Z328 71),Z4295,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z982,Z5212,Z982,Z982⟩,⟨Z1968,Z5857,Z1968,Z1968⟩,Z2864⟩,⟨⟨Z517,Z4773,Z517,Z517⟩,⟨(R u7 Z1146 7),Z5373,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2213,Z6950,Z2213,Z2213⟩,(R u126 Z3304 126)⟩,⟨⟨Z663,Z4901,Z663,Z663⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5475,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R u126 Z2391 126),Z7518,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨Z899,Z5092,Z899,Z899⟩,⟨(R u100 Z1799 100),Z5776,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2675⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4570,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5270,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u71 Z2021 71),Z6521,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2913⟩,⟨⟨(R u28 Z549 28),Z4799,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1195,Z5391,Z1195,Z1195⟩,⟨Z2254,Z7038,Z2254,Z2254⟩,Z3373⟩,⟨⟨(R Z704 u94 94),Z4941,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5495,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2431,Z7639,Z2431,Z2431⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4977,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5574,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u104 Z2489 104),Z7781,(R u104 Z2489 104),(R u104 Z2489 104)⟩⟩,⟨⟨Z265,Z3883,Z265,Z265⟩,⟨Z940,Z5159,Z940,Z940⟩,⟨Z1898,Z5808,Z1898,Z1898⟩,(R (R Z2767 u113 113) u125 125)⟩,⟨⟨Z456,Z4733,Z456,Z456⟩,⟨Z1076,Z5310,Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z6848,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z587,Z4861,Z587,Z587⟩,⟨(R u121 (R u89 Z1270 89) 121),Z5420,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R u100 Z2285 100),(R Z7246 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3455⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z805 u96 96),Z5040,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1738 u36 36),Z5734,(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R Z2582 u54 54)⟩,⟨⟨(R u7 Z304 7),Z4130,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z969,Z5193,Z969,Z969⟩,⟨(R (R Z1946 u40 40) u46 46),Z5835,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,Z2826⟩,⟨⟨Z485,Z4758,Z485,Z485⟩,⟨(R Z1124 u94 94),Z5336,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2183 u105 105) u122 122),Z6894,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z635,Z4883,Z635,Z635⟩,⟨(R u28 Z1349 28),Z5461,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2342 u105 105) u125 125),Z7400,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,Z5077,Z871,Z871⟩,⟨Z1763,Z5759,Z1763,Z1763⟩,Z2635⟩,⟨⟨(R u71 Z332 71),Z4329,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z987 28),Z5216,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2875 u127 127)⟩,⟨⟨Z523,Z4784,Z523,Z523⟩,⟨(R u71 Z1161 71),Z5377,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u105 105),Z6988,(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3322⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4914,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5479,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2401,Z7535,Z2401,Z2401⟩,Z3589⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3860,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z904,Z5096,Z904,Z904⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5783,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z2684⟩,⟨⟨(R u71 Z368 71),Z4594,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1044,Z5274,Z1044,Z1044⟩,⟨(R u104 Z2058 104),Z6713,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u28 Z554 28),Z4805,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1205,Z5395,Z1205,Z1205⟩,⟨Z2269,Z7059,Z2269,Z2269⟩,Z3385⟩,⟨⟨(R u7 Z713 7),Z4946,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1487,Z5500,Z1487,Z1487⟩,⟨Z2440,Z7659,Z2440,Z2440⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u32 Z770 32),Z5010,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5582,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u104 Z2497 104),Z7793,(R u104 Z2497 104),(R u104 Z2497 104)⟩⟩,⟨⟨Z285,Z3955,Z285,Z285⟩,⟨Z945,Z5166,Z945,Z945⟩,⟨Z1903,Z5814,Z1903,Z1903⟩,(R u126 Z2800 126)⟩,⟨⟨Z470,Z4743,Z470,Z470⟩,⟨Z1088,Z5318,Z1088,Z1088⟩,⟨Z2136,Z6855,Z2136,Z2136⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z596 u92 92),Z4866,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u121 (R u89 Z1277 89) 121),Z5425,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨Z2291,Z7262,Z2291,Z2291⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z810 u96 96),Z5045,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1743,Z5739,Z1743,Z1743⟩,(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z315 7),Z4183,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z974,Z5200,Z974,Z974⟩,⟨(R u104 Z1951 104),Z5841,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u63 Z2836 63)⟩,⟨⟨Z489,Z4762,Z489,Z489⟩,⟨Z1129,Z5364,Z1129,Z1129⟩,⟨(R Z2188 u122 122),(R Z6899 u116 116),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z646 u69 69),Z4887,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u89 Z1379 89),Z5466,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7458,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3533⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,Z5081,Z882,Z882⟩,⟨(R Z1789 u36 36),Z5766,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z2663 u113 113) u116 116) u123 123)⟩,⟨⟨(R u7 Z336 7),Z4346,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z997,Z5220,Z997,Z997⟩,⟨(R u7 Z1997 7),Z6049,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2885⟩,⟨⟨Z535,Z4790,Z535,Z535⟩,⟨(R u71 Z1169 71),Z5382,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2241 u105 105) u123 123),Z7003,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3337⟩,⟨⟨Z685,Z4921,Z685,Z685⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5485,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u63 Z2409 63),Z7597,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3866,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z908,Z5100,Z908,Z908⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5791,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R Z2692 u36 36)⟩,⟨⟨(R u1 Z389 1),Z4631,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1053,Z5280,Z1053,Z1053⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6744,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u28 Z560 28),Z4809,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1220,Z5400,Z1220,Z1220⟩,⟨(R u100 Z2273 100),Z7141,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3422⟩,⟨⟨(R u7 Z720 7),Z4950,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1554 32),Z5506,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2451 u127 127),Z7701,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z5019,Z780,Z780⟩,⟨(R u1 Z1672 1),Z5714,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z7815 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z291,Z4022,Z291,Z291⟩,⟨Z952,Z5176,Z952,Z952⟩,⟨Z1911,Z5820,Z1911,Z1911⟩,(R u126 Z2809 126)⟩,⟨⟨Z477,Z4747,Z477,Z477⟩,⟨(R (R Z1102 u30 30) u54 54),Z5322,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2151,Z6885,Z2151,Z2151⟩,(R u28 Z3081 28)⟩,⟨⟨Z605,Z4871,Z605,Z605⟩,⟨Z1288,Z5429,Z1288,Z1288⟩,⟨Z2313,Z7296,Z2313,Z2313⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z5054,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1750 100),Z5745,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R (R Z2612 u116 116) u122 122)⟩,⟨⟨(R u71 Z320 71),Z4254,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z978 28),Z5204,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1959,Z5850,Z1959,Z1959⟩,Z2854⟩,⟨⟨Z493,Z4766,Z493,Z493⟩,⟨(R u7 Z1139 7),Z5368,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6932,Z2198,Z2198⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z652,Z4892,Z652,Z652⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5470,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u126 Z2384 126),Z7492,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z892,Z5085,Z892,Z892⟩,⟨(R u100 Z1793 100),Z5771,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2668⟩,⟨⟨(R u7 Z342 7),Z4403,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1017 u92 92),Z5262,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6289,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨⟨Z543,Z4794,Z543,Z543⟩,⟨(R u71 Z1175 71),Z5386,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2246,Z7008,Z2246,Z2246⟩,Z3353⟩,⟨⟨(R Z699 u94 94),Z4931,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,Z5490,Z1447,Z1447⟩,⟨(R u63 Z2418 63),Z7615,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3619⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3875,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z912,Z5146,Z912,Z912⟩,⟨(R u100 Z1859 100),Z5796,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u65 Z418 65),Z4675,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1062,Z5288,Z1062,Z1062⟩,⟨(R u104 Z2071 104),Z6761,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u28 Z565 28),Z4817,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1229 u96 96),Z5405,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u100 Z2277 100),Z7167,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3430⟩,⟨⟨(R u71 Z733 71),Z4957,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1566 63),Z5545,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2461,Z7772,Z2461,Z2461⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z4962,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5566,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7778,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z5155,Z917,Z917⟩,⟨Z1885,Z5803,Z1885,Z1885⟩,Z2755⟩,⟨⟨Z440,Z4703,Z440,Z440⟩,⟨(R Z1073 u69 69),Z5301,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u104 Z2080 104),Z6807,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u57 Z3020 57)⟩,⟨⟨Z577,Z4824,Z577,Z577⟩,⟨(R Z1234 u96 96),Z5412,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u100 Z2282 100),Z7220,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z797,Z5036,Z797,Z797⟩,⟨Z1712,Z5723,Z1712,Z1712⟩,⟨Z2564,Z7831,Z2564,Z2564⟩⟩,⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z966,Z5185,Z966,Z966⟩,⟨(R Z1923 u69 69),Z5829,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u126 Z2818 126)⟩,⟨⟨Z482,Z4753,Z482,Z482⟩,⟨Z1114,Z5333,Z1114,Z1114⟩,⟨Z2175,Z6890,Z2175,Z2175⟩,(R (R (R Z3120 u92 92) u122 122) u123 123)⟩,⟨⟨Z629,Z4879,Z629,Z629⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨Z2323,(R Z7368 u116 116),Z2323,Z2323⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u89 (R u65 Z851 65) 89),Z5071,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,Z2623⟩,⟨⟨(R u71 Z329 71),Z4298,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z983,Z5213,Z983,Z983⟩,⟨Z1975,Z5858,Z1975,Z1975⟩,(R Z2872 u127 127)⟩,⟨⟨Z518,Z4776,Z518,Z518⟩,⟨(R u7 Z1148 7),Z5374,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z6955,Z2224,Z2224⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R Z674 u46 46),Z4905,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5476,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u126 Z2393 126),(R Z7520 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3575⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨Z901,Z5093,Z901,Z901⟩,⟨Z1803,Z5777,Z1803,Z1803⟩,Z2677⟩,⟨⟨(R u71 Z365 71),Z4571,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5271,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u71 Z2022 71),Z6589,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u104 Z2914 104)⟩,⟨⟨Z551,Z4802,Z551,Z551⟩,⟨(R u32 Z1196 32),Z5392,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2255,Z7044,Z2255,Z2255⟩,Z3375⟩,⟨⟨Z705,Z4942,Z705,Z705⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z5496,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2432,Z7652,Z2432,Z2432⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3722,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z5006,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5575,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2490,Z7786,Z2490,Z2490⟩⟩,⟨⟨Z267,Z3884,Z267,Z267⟩,⟨Z941,Z5162,Z941,Z941⟩,⟨Z1899,Z5809,Z1899,Z1899⟩,(R Z2769 u125 125)⟩,⟨⟨Z459,Z4734,Z459,Z459⟩,⟨Z1077,Z5313,Z1077,Z1077⟩,⟨(R u57 Z2095 57),Z6852,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z590,Z4862,Z590,Z590⟩,⟨(R u121 (R u89 Z1271 89) 121),Z5421,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u100 Z2286 100),Z7258,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3778,Z35,Z35⟩,⟨(R Z807 u96 96),Z5042,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1739 100),Z5735,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u7 Z305 7),Z4171,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z970,Z5197,Z970,Z970⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5838,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u63 Z2827 63)⟩,⟨⟨Z486,Z4759,Z486,Z486⟩,⟨(R Z1126 u94 94),Z5337,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2185 u105 105) u122 122),Z6895,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨Z638,Z4884,Z638,Z638⟩,⟨(R u28 Z1351 28),Z5462,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7425,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z875,Z5078,Z875,Z875⟩,⟨Z1765,Z5761,Z1765,Z1765⟩,Z2658⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4330,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u28 Z988 28),Z5217,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1993 7),Z5869,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2876 u127 127)⟩,⟨⟨Z525,Z4785,Z525,Z525⟩,⟨(R u71 Z1163 71),Z5378,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z6990 u116 116),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3326⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4916,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5481,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2402,Z7536,Z2402,Z2402⟩,Z3591⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3861,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z905,Z5097,Z905,Z905⟩,⟨(R u100 Z1846 100),Z5784,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2689 u36 36)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4602,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1046,Z5275,Z1046,Z1046⟩,⟨(R u104 Z2059 104),Z6731,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u57 Z2933 57)⟩,⟨⟨Z555,Z4806,Z555,Z555⟩,⟨Z1209,Z5397,Z1209,Z1209⟩,⟨(R u100 Z2270 100),Z7071,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3386⟩,⟨⟨(R u7 Z714 7),Z4947,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u89 Z1490 89),Z5501,(R u89 Z1490 89),(R u89 Z1490 89)⟩,⟨(R Z2448 u127 127),(R Z7683 u116 116),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z771,Z5015,Z771,Z771⟩,⟨Z1659,Z5584,Z1659,Z1659⟩,⟨(R u104 Z2498 104),(R Z7794 u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z287,Z3986,Z287,Z287⟩,⟨Z947,Z5169,Z947,Z947⟩,⟨Z1905,Z5817,Z1905,Z1905⟩,(R u126 Z2803 126)⟩,⟨⟨Z472,Z4744,Z472,Z472⟩,⟨(R (R Z1098 u30 30) u54 54),Z5319,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2138,Z6866,Z2138,Z2138⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z597 u92 92),Z4868,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u121 (R u89 Z1279 89) 121),Z5426,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,⟨Z2295,(R Z7263 u116 116),Z2295,Z2295⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z5048,Z811,Z811⟩,⟨Z1744,Z5740,Z1744,Z1744⟩,(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z316 7),Z4235,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z975 28),Z5201,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u104 Z1952 104),Z5844,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u63 Z2839 63)⟩,⟨⟨Z490,Z4763,Z490,Z490⟩,⟨(R u7 Z1132 7),Z5365,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z6900,Z2189,Z2189⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z647 u69 69),Z4889,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u89 Z1381 89),Z5467,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R u126 Z2377 126),(R Z7459 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z885,Z5082,Z885,Z885⟩,⟨(R Z1790 u36 36),Z5768,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨(R u7 Z337 7),Z4350,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z999,Z5233,Z999,Z999⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6057,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨⟨Z538,Z4791,Z538,Z538⟩,⟨(R u71 Z1171 71),Z5383,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,Z7005,Z2242,Z2242⟩,Z3341⟩,⟨⟨Z689,Z4922,Z689,Z689⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5486,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u63 Z2411 63),Z7601,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3596⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,⟨Z909,Z5108,Z909,Z909⟩,⟨(R u100 Z1853 100),Z5792,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2719⟩,⟨⟨(R u1 Z396 1),Z4654,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1054,Z5281,Z1054,Z1054⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6749,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z562 28),Z4810,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1221,Z5401,Z1221,Z1221⟩,⟨Z2274,Z7142,Z2274,Z2274⟩,Z3425⟩,⟨⟨(R u7 Z722 7),Z4952,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5535,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R Z2452 u127 127),(R Z7728 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,Z5023,Z785,Z785⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R Z7817 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z292,Z4031,Z292,Z292⟩,⟨Z954,Z5178,Z954,Z954⟩,⟨Z1914,Z5821,Z1914,Z1914⟩,(R u126 Z2812 126)⟩,⟨⟨Z478,Z4748,Z478,Z478⟩,⟨Z1103,Z5323,Z1103,Z1103⟩,⟨(R Z2157 u46 46),Z6886,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u28 Z3091 28)⟩,⟨⟨Z609,Z4872,Z609,Z609⟩,⟨(R u28 Z1302 28),Z5454,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7298,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),Z5058,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1751 100),Z5748,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2613⟩,⟨⟨(R u71 Z321 71),Z4278,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z979 28),Z5205,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u104 Z1963 104),Z5853,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2855⟩,⟨⟨Z503,Z4768,Z503,Z503⟩,⟨(R u7 Z1141 7),Z5369,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z6935,Z2207,Z2207⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z653,Z4895,Z653,Z653⟩,⟨(R u28 Z1396 28),Z5471,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2386 126),Z7508,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z894,Z5086,Z894,Z894⟩,⟨(R u100 Z1794 100),Z5772,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2670⟩,⟨⟨(R u71 Z361 71),Z4535,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5263,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u71 Z2016 71),Z6313,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u104 Z2907 104)⟩,⟨⟨Z544,Z4795,Z544,Z544⟩,⟨Z1177,Z5387,Z1177,Z1177⟩,⟨Z2248,Z7031,Z2248,Z2248⟩,Z3355⟩,⟨⟨(R Z701 u94 94),Z4933,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1461,Z5491,Z1461,Z1461⟩,⟨(R u63 Z2420 63),Z7627,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3620⟩⟩,⟨⟨⟨Z188,Z3876,Z188,Z188⟩,⟨Z913,Z5148,Z913,Z913⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5797,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4686,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1064,Z5290,Z1064,Z1064⟩,⟨(R u104 Z2072 104),(R Z6762 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u28 Z566 28),Z4819,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1230 u96 96),Z5406,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2278,Z7193,Z2278,Z2278⟩,Z3441⟩,⟨⟨(R u71 Z736 71),Z4958,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1591,Z5548,Z1591,Z1591⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7773,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z4963,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5568,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u104 Z2485 104),Z7779,(R u104 Z2485 104),(R u104 Z2485 104)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z926,Z5157,Z926,Z926⟩,⟨Z1893,Z5804,Z1893,Z1893⟩,Z2761⟩,⟨⟨Z452,Z4714,Z452,Z452⟩,⟨(R Z1074 u69 69),Z5305,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2086 57),(R Z6816 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57)⟩,⟨⟨Z579,Z4857,Z579,Z579⟩,⟨(R u121 (R u89 Z1265 89) 121),Z5413,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨(R u100 Z2283 100),Z7223,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z799,Z5037,Z799,Z799⟩,⟨Z1729,Z5729,Z1729,Z1729⟩,⟨Z2576,(R Z7849 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R Z297 u69 69),Z4103,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z967,Z5188,Z967,Z967⟩,⟨Z1924,Z5830,Z1924,Z1924⟩,Z2821⟩,⟨⟨Z483,Z4754,Z483,Z483⟩,⟨Z1115,Z5334,Z1115,Z1115⟩,⟨Z2177,Z6892,Z2177,Z2177⟩,(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z631,Z4880,Z631,Z631⟩,⟨(R u28 Z1346 28),Z5459,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2330,Z7387,Z2330,Z2330⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u89 (R u65 Z854 65) 89),Z5073,(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,⟨Z1757,Z5757,Z1757,Z1757⟩,Z2632⟩,⟨⟨(R u71 Z330 71),Z4305,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z985 28),Z5214,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1977,Z5860,Z1977,Z1977⟩,(R Z2873 u127 127)⟩,⟨⟨Z519,Z4777,Z519,Z519⟩,⟨(R u7 Z1149 7),Z5375,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2233,Z6978,Z2233,Z2233⟩,Z3317⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4906,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5477,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2394 126),Z7531,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3581⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3858,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z902,Z5094,Z902,Z902⟩,⟨Z1805,Z5780,Z1805,Z1805⟩,Z2679⟩,⟨⟨(R u71 Z366 71),Z4582,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1023,Z5272,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z6661,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u104 Z2920 104)⟩,⟨⟨(R u28 Z552 28),Z4803,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 Z1197 32),Z5393,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2258,Z7049,Z2258,Z2258⟩,Z3382⟩,⟨⟨(R u7 Z707 7),Z4943,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u89 Z1484 89),Z5497,(R u89 Z1484 89),(R u89 Z1484 89)⟩,⟨Z2434,Z7653,Z2434,Z2434⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,Z5007,Z754,Z754⟩,⟨(R u32 Z1614 32),Z5578,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u104 Z2491 104),Z7791,(R u104 Z2491 104),(R u104 Z2491 104)⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨Z942,Z5163,Z942,Z942⟩,⟨Z1900,Z5811,Z1900,Z1900⟩,(R (R Z2770 u113 113) u125 125)⟩,⟨⟨Z467,Z4735,Z467,Z467⟩,⟨Z1079,Z5316,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z6853,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z593 u92 92),Z4863,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z5422,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2287,Z7259,Z2287,Z2287⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u96 96),Z5043,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1740 100),Z5736,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2586 u54 54)⟩,⟨⟨(R u7 Z306 7),Z4181,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z972 28),Z5198,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5839,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u63 Z2830 63)⟩,⟨⟨Z487,Z4760,Z487,Z487⟩,⟨(R Z1127 u94 94),Z5338,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2186 u105 105) u122 122),Z6897,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨Z641,Z4885,Z641,Z641⟩,⟨Z1358,Z5464,Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z7440,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z877,Z5079,Z877,Z877⟩,⟨(R Z1787 u36 36),Z5763,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2660 u113 113) u116 116) u123 123)⟩,⟨⟨Z334,Z4334,Z334,Z334⟩,⟨Z989,Z5218,Z989,Z989⟩,⟨(R u7 Z1995 7),Z6037,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2877 u127 127)⟩,⟨⟨Z526,Z4788,Z526,Z526⟩,⟨(R u71 Z1165 71),Z5379,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2239 u105 105) u123 123),Z7001,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3327⟩,⟨⟨Z679,Z4918,Z679,Z679⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5482,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u63 Z2404 63),Z7538,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3593⟩⟩,⟨⟨⟨Z181,Z3862,Z181,Z181⟩,⟨Z906,Z5098,Z906,Z906⟩,⟨(R u100 Z1848 100),Z5786,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2690 u36 36)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4603,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1049,Z5277,Z1049,Z1049⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6733,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 Z556 28),Z4807,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1212,Z5398,Z1212,Z1212⟩,⟨Z2271,Z7073,Z2271,Z2271⟩,Z3388⟩,⟨⟨(R u7 Z716 7),Z4948,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5503,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2449,(R Z7687 u116 116),Z2449,Z2449⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z774 32),Z5016,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1663 1),Z5712,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2500 104),Z7795,(R u104 Z2500 104),(R u104 Z2500 104)⟩⟩,⟨⟨Z288,Z3990,Z288,Z288⟩,⟨Z948,Z5170,Z948,Z948⟩,⟨Z1908,Z5818,Z1908,Z1908⟩,(R u126 Z2806 126)⟩,⟨⟨Z473,Z4745,Z473,Z473⟩,⟨(R (R Z1100 u30 30) u54 54),Z5320,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2140,Z6878,Z2140,Z2140⟩,Z3071⟩,⟨⟨(R Z598 u92 92),Z4869,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u121 (R u89 Z1280 89) 121),Z5427,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,⟨Z2306,Z7264,Z2306,Z2306⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z5049,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5741,Z1746,Z1746⟩,(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z317 7),Z4245,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z976,Z5202,Z976,Z976⟩,⟨(R u104 Z1954 104),Z5845,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2848⟩,⟨⟨Z491,Z4764,Z491,Z491⟩,⟨(R u7 Z1135 7),Z5366,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6920,Z2194,Z2194⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z650 u69 69),Z4890,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1384,Z5468,Z1384,Z1384⟩,⟨(R u126 Z2380 126),Z7483,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z887,Z5083,Z887,Z887⟩,⟨Z1791,Z5769,Z1791,Z1791⟩,(R (R Z2665 u113 113) u123 123)⟩,⟨⟨(R u7 Z339 7),Z4351,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1002,Z5259,Z1002,Z1002⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6065,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z540,Z4792,Z540,Z540⟩,⟨(R u71 Z1172 71),Z5384,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2243,Z7006,Z2243,Z2243⟩,Z3351⟩,⟨⟨Z691,Z4926,Z691,Z691⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5488,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u63 Z2413 63),Z7604,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3873,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z910,Z5112,Z910,Z910⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5793,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z2731⟩,⟨⟨(R u1 Z398 1),Z4655,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1056,Z5283,Z1056,Z1056⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6755,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z563 28),Z4811,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1224,Z5403,Z1224,Z1224⟩,⟨Z2275,Z7144,Z2275,Z2275⟩,Z3427⟩,⟨⟨(R u7 Z723 7),Z4955,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5540,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2453 u127 127),Z7731,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,Z5025,Z788,Z788⟩,⟨(R u65 Z1692 65),Z5718,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z7827,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,Z4042,Z293,Z293⟩,⟨Z958,Z5180,Z958,Z958⟩,⟨(R Z1919 u69 69),Z5824,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 Z2813 126)⟩,⟨⟨Z479,Z4749,Z479,Z479⟩,⟨Z1105,Z5324,Z1105,Z1105⟩,⟨(R Z2159 u46 46),Z6887,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3092 u64 64)⟩,⟨⟨Z620,Z4873,Z620,Z620⟩,⟨(R (R Z1313 u25 25) u30 30),Z5455,(R (R Z1313 u25 25) u30 30),(R (R Z1313 u25 25) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7337,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z5066,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1752 100),Z5750,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2619⟩,⟨⟨(R u71 Z322 71),Z4286,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z980,Z5206,Z980,Z980⟩,⟨(R u104 Z1965 104),Z5854,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2858⟩,⟨⟨Z514,Z4769,Z514,Z514⟩,⟨(R u7 Z1143 7),Z5370,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,Z6937,Z2210,Z2210⟩,(R u126 Z3301 126)⟩,⟨⟨Z654,Z4896,Z654,Z654⟩,⟨(R u28 Z1397 28),Z5473,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2388 126),Z7509,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z5088,Z895,Z895⟩,⟨(R u100 Z1796 100),Z5774,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2671⟩,⟨⟨(R u71 Z362 71),Z4554,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1019 u116 116),Z5264,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u71 Z2018 71),Z6457,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2908⟩,⟨⟨Z545,Z4796,Z545,Z545⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨Z2249,(R Z7032 u116 116),Z2249,Z2249⟩,Z3357⟩,⟨⟨(R Z702 u94 94),Z4935,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z5492,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2428,(R Z7630 u116 116),Z2428,Z2428⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z914,Z5149,Z914,Z914⟩,⟨(R (R u100 Z1868 100) u116 116),Z5798,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u65 Z424 65),Z4695,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1067,Z5296,Z1067,Z1067⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6784,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z573,Z4821,Z573,Z573⟩,⟨Z1231,Z5408,Z1231,Z1231⟩,⟨(R u100 Z2279 100),Z7198,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3443⟩,⟨⟨(R u71 Z739 71),Z4959,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u96 96),Z5549,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7774 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37508 ok37508)
