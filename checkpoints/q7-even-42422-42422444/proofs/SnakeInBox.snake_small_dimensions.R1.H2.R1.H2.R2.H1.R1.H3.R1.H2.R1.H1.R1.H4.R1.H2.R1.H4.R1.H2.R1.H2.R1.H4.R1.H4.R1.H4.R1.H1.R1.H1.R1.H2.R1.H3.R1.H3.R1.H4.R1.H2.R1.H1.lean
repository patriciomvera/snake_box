import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s35736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 15369281669) (lf 15435874390) (lf 15369281669) (lf 15369281669)) (node (lf 6375989319) (lf 9150566957436944203852) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 7305658327697637818380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1155085) (lf 9060286522) (lf 1155085) (lf 1155085)) (node (lf 131953275027600) (lf 8412634131997808754742) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232641372183) (lf 9150666053121420951658) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007723) (lf 8781442893991406600212) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1144040757645852730) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348640) (lf 747678904554258440) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440925) (lf 999900282681540634) (lf 3440925) (lf 3440925))) (node (node (lf 1279072873855795220) (lf 123157516910646) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 98530627489893313900199942) (lf 981896874993221704) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355549855972) (lf 999895880608120840) (lf 136355549855972) (lf 136355549855972)) (node (lf 3473749) (lf 7305793449980110340134) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1204359) (lf 100064618266635) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 131956697071716) (lf 3288653861) (lf 3288653861)) (node (lf 62127843418185) (lf 8265123246295321624660) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 6124994653782087483412) (lf 958547) (lf 958547))) (node (node (lf 1302673) (lf 116553870278667) (lf 1302673) (lf 1302673)) (node (lf 12013838485) (lf 9150620988537844842550) (lf 12013838485) (lf 12013838485)) (node (lf 52232909840411) (lf 792714906129793044) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310257855) (lf 8191291198819703324692) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 47832447049751) (lf 1143997876692008984) (lf 47832447049751) (lf 47832447049751)) (node (lf 1144019320927797406) (lf 139646433034304) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369789635) (lf 882787994900283400) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 8191147090228696973344) (lf 3260715) (lf 3260715))) (node (node (lf 12819112095) (lf 15704342586) (lf 12819112095) (lf 12819112095)) (node (lf 1663051) (lf 119852807929928) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 936856480001851400) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375457) (lf 891813893100847152) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 1116976279532273688) (lf 2483134469) (lf 2483134469)) (node (lf 128654337392778) (lf 100061329965110) (lf 128654337392778) (lf 128654337392778)) (node (lf 1008921229322190992) (lf 1026943867054456918) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1859763) (lf 6125039689778361270292) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 116557292945492) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 116553870278714) (lf 101717107957927) (lf 101717107957927)) (node (lf 761947) (lf 104465953628222) (lf 761947) (lf 761947)) (node (lf 3547567) (lf 7305703369191469744150) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768329) (lf 1026904284635660312) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 1144030862041055296) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 882793492458504200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 13690830920) (lf 6510092321) (lf 6510092321)) (node (lf 8634004080183119200394) (lf 1053965465221333064) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856929871) (lf 828743704692031500) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391851) (lf 891817192172601406) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 14227767307) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1144014369366474806) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 9150639022727563657306) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1080987064931844192) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 116554004594746) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 738667307118723080) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 828750302701420570) (lf 3326223) (lf 3326223))) (node (node (lf 6107389979) (lf 8412724187497681911832) (lf 6107389979) (lf 6107389979)) (node (lf 125907840311491) (lf 1035953265466703936) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 882796790993436680) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 7674737337554715590692) (lf 3162443) (lf 3162443))) (node (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082829) (lf 1117024657037197384) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735783) (lf 7305604284502109274124) (lf 140203907735783) (lf 140203907735783)) (node (lf 3506545) (lf 7674728344649111994430) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 6912532515) (lf 17046683734) (lf 6912532515) (lf 6912532515)) (node (lf 14027448519) (lf 9371954907919625748556) (lf 14027448519) (lf 14027448519)) (node (lf 62129722499121) (lf 828759097855049740) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 918813498284261508) (lf 125351036928011) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 9150539923744552026166) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 81372115009544) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1007709) (lf 936849887495585812) (lf 1007709) (lf 1007709))) (node (node (lf 10182981044251920580612) (lf 139648178307096) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705591) (lf 1144046255204073530) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 882786895388639240) (lf 15101321377) (lf 15101321377)) (node (lf 3277089) (lf 7305649331493499338784) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 131953610063926) (lf 2214846491) (lf 2214846491)) (node (lf 113263053914246) (lf 1053954470104891464) (lf 113263053914246) (lf 113263053914246)) (node (lf 16644964580) (lf 108863999754248) (lf 16644964580) (lf 16644964580)) (node (lf 3424599) (lf 7674737338654227218470) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1335435) (lf 123154362793995) (lf 1335435) (lf 1335435)) (node (lf 162730942447652) (lf 136354877866086) (lf 162730942447652) (lf 162730942447652)) (node (lf 53331750363153) (lf 9150593983432754987092) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 7305586274501646270484) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 126452897726536) (lf 1433739) (lf 1433739)) (node (lf 1351829) (lf 9372062982216054931510) (lf 1351829) (lf 1351829)) (node (lf 104576584816600607743361050) (lf 792718204664676378) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204243140798) (lf 828750302432985110) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 84023517546408279781031942) (lf 981868287690801176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047604256) (lf 1008918473160097856) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 720660604922314760) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 936849888300892192) (lf 3408183) (lf 3408183))) (node (node (lf 14966579355) (lf 589888) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 131948912230472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857655943338) (lf 999907975236206600) (lf 130857655943338) (lf 130857655943338)) (node (lf 3514795) (lf 1071957878195994672) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 12214951990) (lf 10000375941) (lf 10000375941)) (node (lf 3288719399) (lf 1080963973643714614) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 1144039658134208598) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958565) (lf 7305631310497920057364) (lf 958565) (lf 958565))) (node (node (lf 5435957257) (lf 119855827861590) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 125351037042746) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 936853183950094398) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 891813891356016662) (lf 3227913) (lf 3227913))) (node (node (lf 1261025489527668744) (lf 1143997876692123672) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 15235375299) (lf 139646433148992) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 999887084514967560) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473729) (lf 7305703376888051138596) (lf 3473729) (lf 3473729))) (node (node (lf 123705863905425) (lf 15033172040) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535388921925) (lf 1035953265466703944) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826572574767) (lf 7453151215494289850380) (lf 69826572574767) (lf 69826572574767)) (node (lf 3539307) (lf 999906881764573252) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40133852274697) (lf 15301959780) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819226791) (lf 981884780365283382) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262509879364) (lf 9371972933313251541088) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114783975) (lf 7453232284685629177876) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422740499) (lf 1117018060974129252) (lf 3422740499) (lf 3422740499)) (node (lf 12416639129) (lf 1053958868151468090) (lf 12416639129) (lf 12416639129)) (node (lf 140202833862815) (lf 101164465094664) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 7674566195271317061658) (lf 3211543) (lf 3211543))) (node (node (lf 86871821664394) (lf 9371954879332323426328) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311429) (lf 1144039658134208576) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 999890383049900040) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293515) (lf 828755801064947750) (lf 3293515) (lf 3293515))) (node (node (lf 11476967587) (lf 139651667968076) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 8265096220299510841420) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485287) (lf 828750301761896460) (lf 140203773485287) (lf 140203773485287)) (node (lf 3473779) (lf 8191246185913173721150) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 131956025983066) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 9371972922318135263308) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792527724592) (lf 882806691430170636) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 253969) (lf 9060401216) (lf 253969) (lf 253969)) (node (lf 1466515) (lf 8265123229802647207990) (lf 1466515) (lf 1466515)) (node (lf 16711950489) (lf 96765278027784) (lf 16711950489) (lf 16711950489)) (node (lf 1711434936395595868) (lf 7305793440084505690132) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14295441557) (lf 7527091320773662916632) (lf 14295441557) (lf 14295441557)) (node (lf 96114251522628260181950494) (lf 5771952192) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 999880487445102600) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 7231871362397781671968) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 589882) (lf 2080595991) (lf 2080595991)) (node (lf 1035941177349128326) (lf 981901273039798344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 59930565173291) (lf 130854232637448) (lf 59930565173291) (lf 59930565173291)) (node (lf 3440987) (lf 8191291208715307974694) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597603) (lf 83567715745803) (lf 1597603) (lf 1597603)) (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901350691461298454544) (lf 9150639019429028773972) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 6125012668180596998164) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 139647305891912) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 5771886650) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 101165808181280) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195139) (lf 828752501456273430) (lf 3195139) (lf 3195139))) (node (node (lf 6715326495144419672198) (lf 1053925882802470936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 5033730115) (lf 1144026463994478656) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 882790193923571720) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7305766425083811184672) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 14630469696) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 1026940568519524424) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742821) (lf 999913472794427400) (lf 7315742821) (lf 7315742821)) (node (lf 3424613) (lf 7674728336952530599984) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 1138752) (lf 13221666949) (lf 13221666949)) (node (lf 4228243499) (lf 918834384642506806) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 1144050653250650198) (lf 5704933443) (lf 5704933443)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 136348502523990) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 136347495497786) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 936859781019861066) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 7305766419586253045782) (lf 3195149) (lf 3195149))) (node (node (lf 10805780631) (lf 981868287690981400) (lf 10805780631) (lf 10805780631)) (node (lf 46734412161093) (lf 1080983764853276736) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219142) (lf 101166075904008) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195205) (lf 891813892295540772) (lf 3195205) (lf 3195205))) (node (node (lf 123156108132496) (lf 16107044936) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535388872717) (lf 1144039658134208584) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 6124994649384040972300) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3285391) (lf 999907981276201030) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 16643981323) (lf 106507) (lf 106507)) (node (lf 4362477615) (lf 1053942375476953142) (lf 4362477615) (lf 4362477615)) (node (lf 12544308438262509764628) (lf 9372063005305799114848) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2039929) (lf 6494019607249497178132) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 139646433148986) (lf 136351858475160) (lf 136351858475160)) (node (lf 1008928926708908190) (lf 909804095508938760) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326231) (lf 828753601236353050) (lf 3326231) (lf 3326231))) (node (node (lf 981871590588432522) (lf 9372062965723380514840) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026932878448541828) (lf 1144040757645852736) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726941351) (lf 882798990016725000) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 855785095410728998) (lf 3178833) (lf 3178833))) (node (node (lf 12013854883) (lf 126458065109076) (lf 12013854883) (lf 12013854883)) (node (lf 1695823) (lf 8855392030659290234956) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 7674566187574735667212) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375481) (lf 8781541999571487998020) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 128657893703776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040845519) (lf 9150639015030982262860) (lf 16040845519) (lf 16040845519)) (node (lf 16174948529) (lf 7231979437793722482700) (lf 16174948529) (lf 16174948529))) (node (node (lf 647215) (lf 131950724382784) (lf 647215) (lf 647215)) (node (lf 12416606373) (lf 9371927874227233570870) (lf 12416606373) (lf 12416606373)) (node (lf 16644833432) (lf 666609718919331852) (lf 16644833432) (lf 16644833432)) (node (lf 14093884496544902529086) (lf 7674737328758622568468) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30238650343447) (lf 83567179153432) (lf 30238650343447) (lf 30238650343447)) (node (lf 139650796011694) (lf 126450682888256) (lf 139650796011694) (lf 139650796011694)) (node (lf 6913024067) (lf 747680004065902600) (lf 6913024067) (lf 6913024067)) (node (lf 3522857) (lf 7305676353091263610912) (lf 3522857) (lf 3522857))) (node (node (lf 6375596055) (lf 14630469690) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 1053958868151468104) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609002) (lf 936853181466918920) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3244383) (lf 7453376411968333201450) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409359877) (lf 1026904286984699928) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 100059853570102) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085556881) (lf 1008926169741606998) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651))) (node (node (lf 7600842271574581133446) (lf 981896878281670732) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503578646) (lf 128649974513722) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410617757850) (lf 101166881873968) (lf 120410617757850) (lf 120410617757850)) (node (lf 3350935) (lf 7231871356900223533078) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 918817891968155672) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 1026937269984591936) (lf 13356277955) (lf 13356277955)) (node (lf 13134604253569890156580) (lf 747685501624123400) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522875) (lf 7453376406470775062560) (lf 3522875) (lf 3522875))) (node (node (lf 4362346521) (lf 15704342592) (lf 4362346521) (lf 4362346521)) (node (lf 129206509461699) (lf 1117012562409111624) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315693645) (lf 6051198665889813790732) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 8191246178216592326704) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 1138760) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 1026920777310011446) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 8523800663) (lf 7674584206371291693076) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027071633) (lf 1008926172627337306) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 1026932871938015290) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451415) (lf 666609712007053320) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 7674737329858134196246) (lf 3211535) (lf 3211535))) (node (node (lf 12416458905) (lf 8265123213309972791320) (lf 12416458905) (lf 12416458905)) (node (lf 55530505150469) (lf 1035951066443415616) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007367) (lf 765703198936973320) (lf 15504007367) (lf 15504007367)) (node (lf 3260743) (lf 7231979450987862016036) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 13690912844) (lf 2617548835) (lf 2617548835)) (node (lf 59928551661581) (lf 1144040757645852744) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192090855) (lf 6125012663782550487052) (lf 132507192090855) (lf 132507192090855)) (node (lf 3408241) (lf 999913478834339920) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155211) (lf 100064618528822) (lf 1155211) (lf 1155211)) (node (lf 62126769446929) (lf 7822338321638029361206) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295802005) (lf 9372063007504822370404) (lf 14295802005) (lf 14295802005)) (node (lf 25233924212) (lf 7231916391796985692180) (lf 25233924212) (lf 25233924212))) (node (node (lf 14161207443) (lf 112160387203096) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 1144034160575987770) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144036915530023070) (lf 675621309442588680) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195163) (lf 855785094605422618) (lf 3195163) (lf 3195163))) (node (node (lf 1812111373) (lf 112162400469046) (lf 1812111373) (lf 1812111373)) (node (lf 47833655337027) (lf 1144046255204073536) (lf 47833655337027) (lf 47833655337027)) (node (lf 16711999717) (lf 882802288551657480) (lf 16711999717) (lf 16711999717)) (node (lf 3342673) (lf 936849888703545382) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449747535) (lf 1144026463994560588) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 8191093036038052151308) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3473785) (lf 8781560015069509140550) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 15704342614) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731143) (lf 9371927886321861476428) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7453232280287582666764) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 9328721978) (lf 5167521805) (lf 5167521805)) (node (lf 131953275027600) (lf 9150503894947532996662) (lf 131953275027600) (lf 131953275027600)) (node (lf 65426780905495) (lf 9372063010803357253738) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007707) (lf 882806691967041556) (lf 1007707) (lf 1007707))) (node (node (lf 5704425491) (lf 128653061865496) (lf 5704425491) (lf 5704425491)) (node (lf 69823350956091) (lf 1117021358502264890) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600452128) (lf 792714901499052040) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522845) (lf 6125057710773940551712) (lf 3522845) (lf 3522845))) (node (node (lf 1279072873855795212) (lf 125356540198966) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 98531217785703672605851654) (lf 1008918473160097864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16108011748) (lf 1071953475719790600) (lf 16108011748) (lf 16108011748)) (node (lf 3490133) (lf 7674728331454972461094) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335431) (lf 9060286475) (lf 1335431) (lf 1335431)) (node (lf 2617548809) (lf 136354743648356) (lf 2617548809) (lf 2617548809)) (node (lf 62128917192781) (lf 8412697198885266473044) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 6493929535256949604372) (lf 958515) (lf 958515))) (node (node (lf 1433745) (lf 9060401224) (lf 1433745) (lf 1433745)) (node (lf 1515685) (lf 9371981917422762115126) (lf 1515685) (lf 1515685)) (node (lf 104576584825608357357961290) (lf 936830094205911060) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140203773386943) (lf 8781587009179482718228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84022336846697872777953286) (lf 83567716073496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356162593) (lf 954875276826345536) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 891795194289242120) (lf 15369789603) (lf 15369789603)) (node (lf 3309867) (lf 855785095008075808) (lf 3309867) (lf 3309867))) (node (node (lf 14966595743) (lf 16107044922) (lf 14966595743) (lf 14966595743)) (node (lf 58829979623499) (lf 123151745466440) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 999906875724562440) (lf 129207851638955) (lf 129207851638955)) (node (lf 3408225) (lf 909828291610361904) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 1143997877296545816) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 981884780365168694) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080978823360118928) (lf 1080987063388209238) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1728691) (lf 828750302298767380) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1008922874092453972) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 5771952186) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 107764488511556) (lf 6510321749) (lf 6510321749)) (node (lf 3383707) (lf 7674638250666331865110) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 1053925882802536472) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 119852807929920) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 891800691847462920) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 7674593222366639472676) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293657) (lf 14227767368) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058124478226456714) (lf 1080987063388209224) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574823) (lf 7010429357724455305228) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441003) (lf 936853188446388286) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 1106006) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 918834384642572342) (lf 11745452199) (lf 11745452199)) (node (lf 981901281160872082) (lf 9371999951612480929882) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114800375) (lf 7010510426915794632724) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422724115) (lf 1117015861950873696) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 981901273039798330) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202833862875) (lf 747674506507681800) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178773) (lf 7010483408616565243930) (lf 3178773) (lf 3178773))) (node (node (lf 50031738740763) (lf 8486511163792654336024) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 1053967664244621376) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 891803990382395400) (lf 16577781959) (lf 16577781959)) (node (lf 3195211) (lf 8191246171619522560036) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 128656551526476) (lf 3422871587) (lf 3422871587)) (node (lf 112713566560397) (lf 1144046255204073544) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058063) (lf 7674539165976971395084) (lf 132507192058063) (lf 132507192058063)) (node (lf 3359091) (lf 8191237178713918963774) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 3691372583) (lf 123159932829786) (lf 3691372583) (lf 3691372583)) (node (lf 14966989007) (lf 8634103159368411021388) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792662171728) (lf 7010555458514021908492) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 112159850864778) (lf 9060286528) (lf 112159850864778) (lf 112159850864778)) (node (lf 3691405347) (lf 9371900852629469298742) (lf 3691405347) (lf 3691405347)) (node (lf 16711950549) (lf 87968782221320) (lf 16711950549) (lf 16711950549)) (node (lf 958573) (lf 1071957876316946452) (lf 958573) (lf 958573))) (node (node (lf 10268876947) (lf 819738698957897752) (lf 10268876947) (lf 10268876947)) (node (lf 69823216705567) (lf 1144050653250650170) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025113761) (lf 891794094777597960) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211559) (lf 7674584212968361459744) (lf 3211559) (lf 3211559))) (node (node (lf 2214846487) (lf 136351656640566) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 1080976068271767624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 111063023042568) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 8191246172719034187814) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597579) (lf 10201653272) (lf 1597579) (lf 1597579)) (node (lf 162730271342600) (lf 139653412798566) (lf 162730271342600) (lf 162730271342600)) (node (lf 101553310987325458780586000) (lf 9150611997831264501844) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 7674521155976508391444) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 128652189450312) (lf 1695883) (lf 1695883)) (node (lf 101167016476820) (lf 4832362554) (lf 101167016476820) (lf 101167016476820)) (node (lf 122610245066955) (lf 891797396467007514) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203706269886) (lf 7305631311597431685142) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 100615582834835) (lf 1008889885857677336) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926222913568) (lf 1026932871938015296) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 738675003700232200) (lf 15772442819) (lf 15772442819)) (node (lf 3424567) (lf 999900283084193824) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 13690830912) (lf 12819095703) (lf 12819095703)) (node (lf 113813212455107) (lf 136347495612488) (lf 113813212455107) (lf 113813212455107)) (node (lf 129207784521898) (lf 1071965570347876360) (lf 129207784521898) (lf 129207784521898)) (node (lf 3539297) (lf 7231979457584931782704) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 475143) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 1116992771199549494) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1117019159478976598) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 7674566191972782178324) (lf 958549) (lf 958549))) (node (node (lf 3288604689) (lf 123154362794070) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 126450682888250) (lf 135802102669479) (lf 135802102669479)) (node (lf 761941) (lf 999906877268279364) (lf 761941) (lf 761941)) (node (lf 3260681) (lf 936849887629803542) (lf 3260681) (lf 3260681))) (node (node (lf 88520954929301) (lf 8412634115505134338072) (lf 88520954929301) (lf 88520954929301)) (node (lf 8338874188302428700867) (lf 1008926169741606976) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 1071944679626637320) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522881) (lf 7674638258362913259556) (lf 3522881) (lf 3522881))) (node (node (lf 88521290481808) (lf 15301640264) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535388921869) (lf 1053967664244621384) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438324327) (lf 7674512144379207122956) (lf 69826438324327) (lf 69826438324327)) (node (lf 3162479) (lf 1071964475802632260) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4899086345) (lf 15435874315) (lf 4899086345) (lf 4899086345)) (node (lf 16040452263) (lf 1008906378532159542) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879316) (lf 8855473106447699329120) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17114783927) (lf 7674593213570546450452) (lf 17114783927) (lf 17114783927))) (node (node (lf 5570224147) (lf 1080990363466727526) (lf 5570224147) (lf 5570224147)) (node (lf 16711622839) (lf 1117009263874179130) (lf 16711622839) (lf 16711622839)) (node (lf 140202699612367) (lf 855760899175186440) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227927) (lf 6125057707475405668378) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 9150611964845915668504) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182341) (lf 1053968763756265536) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 1071947978161569800) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342667) (lf 828759099599880230) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 119860995244116) (lf 12013838499) (lf 12013838499)) (node (lf 114362968260748) (lf 8412670172889455689804) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411994831) (lf 7010483400919983849484) (lf 131407411994831) (lf 131407411994831)) (node (lf 3506547) (lf 8781541996272953114686) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040714443) (lf 9150621000632472748108) (lf 16040714443) (lf 16040714443)) (node (lf 16175194321) (lf 891813890684928012) (lf 16175194321) (lf 16175194321))) (node (node (lf 385041) (lf 123154362794048) (lf 385041) (lf 385041)) (node (lf 12282388643) (lf 8412697182392592056374) (lf 12282388643) (lf 12282388643)) (node (lf 16644833492) (lf 108859503460360) (lf 16644833492) (lf 16644833492)) (node (lf 2089087) (lf 7674728321559367811092) (lf 2089087) (lf 2089087))) (node (node (lf 14295408773) (lf 8264961083723387158552) (lf 14295408773) (lf 14295408773)) (node (lf 140200551833775) (lf 119852807815232) (lf 140200551833775) (lf 140200551833775)) (node (lf 6913040483) (lf 1071938082556772360) (lf 6913040483) (lf 6913040483)) (node (lf 3375401) (lf 7305658338692754096160) (lf 3375401) (lf 3375401))) (node (node (lf 4228112411) (lf 13690830906) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453701) (lf 1008922871206674504) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801099) (lf 882809985133166600) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473755) (lf 828759099868315690) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 918817895927611416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 136355548954736) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085573325) (lf 9371999948313946046548) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 828747003763834900) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 954875280248963148) (lf 1433759) (lf 1433759)) (node (lf 65424633159703) (lf 119852807749690) (lf 65424633159703) (lf 65424633159703)) (node (lf 122060489244874) (lf 936836691275677728) (lf 122060489244874) (lf 122060489244874)) (node (lf 3227907) (lf 7674584207470803320854) (lf 3227907) (lf 3227907))) (node (node (lf 711652314142883974) (lf 1080947480969347096) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 5033746499) (lf 116554004594752) (lf 5033746499) (lf 5033746499)) (node (lf 59930162520133) (lf 891797393312530440) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391803) (lf 7305793446681575456800) (lf 3391803) (lf 3391803))) (node (node (lf 4362346527) (lf 15033172032) (lf 4362346527) (lf 4362346527)) (node (lf 129206375243971) (lf 1035947767908483144) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315742797) (lf 5534689831825006821388) (lf 7315742797) (lf 7315742797)) (node (lf 3457381) (lf 8191237171017337569328) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221798021) (lf 589831) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 954863182198341686) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 8412724223781565628506) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 828752501322055700) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 136348770959446) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 139646433034298) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825498701915) (lf 999913474338046032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301))) (node (node (lf 12416393367) (lf 1008889885857857560) (lf 12416393367) (lf 12416393367)) (node (lf 55530505183301) (lf 1117012562409111616) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 882795691481792520) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227973) (lf 909828290805055524) (lf 3227973) (lf 3227973))) (node (node (lf 1008894837821472912) (lf 16643981384) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 51132727140365) (lf 1053968763756265544) (lf 51132727140365) (lf 51132727140365)) (node (lf 110621361578709332567638062) (lf 6493929530858903093260) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3309935) (lf 1071965575314260038) (lf 3309935) (lf 3309935)))) (node (node (node (lf 221195) (lf 16644137080) (lf 221195) (lf 221195)) (node (lf 7583703087) (lf 1080963973643829302) (lf 7583703087) (lf 7583703087)) (node (lf 14295916741) (lf 9150621013826612281444) (lf 14295916741) (lf 14295916741)) (node (lf 206716307161204) (lf 828755799856988180) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161191059) (lf 10201022488) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 1008926169741606970) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479582) (lf 936825693675814920) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424537) (lf 828759098794573850) (lf 3424537) (lf 3424537))) (node (node (lf 2214813717) (lf 12214288438) (lf 2214813717) (lf 2214813717)) (node (lf 1026937276495052932) (lf 1080992560946430016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143297191) (lf 891806189405683720) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 882806693175001126) (lf 3211601) (lf 3211601))) (node (node (lf 15235080355) (lf 128657088397396) (lf 15235080355) (lf 15235080355)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 6125057699778824273932) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408249) (lf 8191291225207982391364) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 131956428636256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 9372062994310682837068) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 7674728317161321299980) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 81605370723245044590002182) (lf 112159246352456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606357) (lf 9150593966940080570422) (lf 12416606357) (lf 12416606357)) (node (lf 136354475966616) (lf 747674511809495052) (lf 136354475966616) (lf 136354475966616)) (node (lf 14093884496544902398014) (lf 8191246162823429537812) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47830836387863) (lf 83567716024344) (lf 47830836387863) (lf 47830836387863)) (node (lf 139650796011678) (lf 128649974579264) (lf 139650796011678) (lf 139650796011678)) (node (lf 6913024035) (lf 792716001010696200) (lf 6913024035) (lf 6913024035)) (node (lf 3162411) (lf 828759099197227040) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 15033172026) (lf 6375858207) (lf 6375858207)) (node (lf 1477224663142154308) (lf 1080980466318344264) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 109412288167125515646877738) (lf 999903577189629960) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3277151) (lf 8781541985277836836906) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 1035911486239457304) (lf 2483101701) (lf 2483101701)) (node (lf 95668988559498) (lf 100060390441014) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 1026940568519524438) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 7674539170375017906196) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1008918475777507404) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 131948912050234) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321755) (lf 101166881923120) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 7674593214670058078230) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 83568655663128) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 1035944469373550656) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 792721498568917000) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3162431) (lf 8191246169420499304480) (lf 3162431) (lf 3162431))) (node (node (lf 6509830169) (lf 16107044928) (lf 6509830169) (lf 6509830169)) (node (lf 129207314800843) (lf 1144034160575987784) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 6124985642184786214924) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 8781541988576371720240) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 13690830855) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 1035927976698970166) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 8486529214475047567450) (lf 14295916739) (lf 14295916739)) (node (lf 8523800631) (lf 8191093040436098662420) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 1026943869403299936) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 1035940071326974010) (lf 135801968320663) (lf 135801968320663)) (node (lf 105784551419033653416149022) (lf 675616911396012040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 8191246163922941165590) (lf 3244303) (lf 3244303))) (node (node (lf 828750302635278484) (lf 8412697165899917639704) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926090784102505085681668) (lf 1053965465221333056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 792724797103849480) (lf 15504007335) (lf 15504007335)) (node (lf 3342663) (lf 7305793448880598712356) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 119860458373196) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947084) (lf 1080992560946430024) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735787) (lf 828747003226963980) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441009) (lf 1071971072872398928) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1269899) (lf 1008906381149601846) (lf 1269899) (lf 1269899)) (node (lf 11879694480) (lf 918834385313693750) (lf 11879694480) (lf 11879694480)) (node (lf 117112082825364) (lf 9150639029324633423974) (lf 117112082825364) (lf 117112082825364)) (node (lf 2040055) (lf 7305703368091958116372) (lf 2040055) (lf 2040055))) (node (node (lf 12013756563) (lf 119856968712216) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 1117015860944044090) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843297) (lf 693635708220506120) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 882806692369694746) (lf 3277083) (lf 3277083))) (node (node (lf 2214764557) (lf 116560447045686) (lf 2214764557) (lf 2214764557)) (node (lf 47834058006599) (lf 1144050653250650176) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712081639) (lf 891809487940616200) (lf 16712081639) (lf 16712081639)) (node (lf 3375445) (lf 999900283486847014) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 14630469718) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 8265123241897275113548) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 6494001588452941152268) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506553) (lf 8191291226307494019142) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 16107044950) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 8855446073854818779212) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946257) (lf 8191102043237306908684) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797105876965343236) (lf 112155286781963) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16107577488) (lf 9371864823832450269238) (lf 16107577488) (lf 16107577488)) (node (lf 12618104422856248672326) (lf 9372063014101892137072) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007675) (lf 891813891221798932) (lf 1007675) (lf 1007675))) (node (node (lf 5704458261) (lf 131951596797976) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 1144042956669141050) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401323032608) (lf 101165002031112) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178785) (lf 6493992592248802672672) (lf 3178785) (lf 3178785))) (node (node (lf 1279072873855746060) (lf 126456051843126) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 98531217821735768226848774) (lf 1026932871938015304) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16644882660) (lf 104465953177608) (lf 16644882660) (lf 16644882660)) (node (lf 3539285) (lf 8191237165519779430438) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597575) (lf 112159246352395) (lf 1597575) (lf 1597575)) (node (lf 3288653833) (lf 139653278580836) (lf 3288653833) (lf 3288653833)) (node (lf 62127843418129) (lf 9150566961834990714964) (lf 62127843418129) (lf 62127843418129)) (node (lf 1007735) (lf 828744804740546580) (lf 1007735) (lf 1007735))) (node (node (lf 1695889) (lf 123154362794056) (lf 1695889) (lf 1695889)) (node (lf 1515669) (lf 9150639002936354357302) (lf 1515669) (lf 1515669)) (node (lf 104576584825608357357961242) (lf 936830094608564244) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204243271902) (lf 6125039690877872898070) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 84023517438318590189256710) (lf 918817891968090136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926223028272) (lf 112155958018112) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772475619) (lf 936831191234035720) (lf 15772475619) (lf 15772475619)) (node (lf 3326251) (lf 882806692772347936) (lf 3326251) (lf 3326251))) (node (node (lf 10671579287) (lf 16643981370) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 125351037157448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139978) (lf 909835981346619400) (lf 130857656139978) (lf 130857656139978)) (node (lf 3440993) (lf 936849889374634032) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 12214255623) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 1026920777309962294) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 1117015860944044118) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 135255098540210) (lf 7010483405318030360596) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 2214731785) (lf 1026937272333533268) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 119852807815226) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321741) (lf 107764488560708) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 855785094336987158) (lf 3178761) (lf 3178761))) (node (node (lf 1261021641035644936) (lf 1080947480969412632) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15235342531) (lf 131948912230464) (lf 15235342531) (lf 15235342531)) (node (lf 125909249589412) (lf 909815090625380360) (lf 125909249589412) (lf 125909249589412)) (node (lf 3408193) (lf 828755800930730020) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919787536) (lf 704584) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8634058124478159274122) (lf 1117015860944044104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 7231790286609372577804) (lf 62129856897071) (lf 62129856897071)) (node (lf 3457387) (lf 891820490707484740) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1677795333) (lf 704523) (lf 1677795333) (lf 1677795333)) (node (lf 12819226795) (lf 954863182198407222) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 9372026973210245202010) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 7231871355800711905300) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 1144037459715145824) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 1008922871206674490) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195679) (lf 765688905285599240) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 7231844337501482516506) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 8855446045267516456984) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377247941) (lf 1080989262411497536) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 909818389160312840) (lf 16577781927) (lf 16577781927)) (node (lf 3244363) (lf 8781541981979301953572) (lf 3244363) (lf 3244363))) (node (node (lf 6644097059) (lf 131955086458956) (lf 6644097059) (lf 6644097059)) (node (lf 114912724033677) (lf 1144050653250650184) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735759) (lf 6051252709085342334988) (lf 140203907735759) (lf 140203907735759)) (node (lf 3391859) (lf 7453376422963449479230) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 6912663591) (lf 126458467762266) (lf 6912663591) (lf 6912663591)) (node (lf 16040730831) (lf 8855464088253328293964) (lf 16040730831) (lf 16040730831)) (node (lf 1657386792662171696) (lf 7231916387398939181068) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 112159649513604) (lf 4832362507) (lf 112159649513604) (lf 112159649513604)) (node (lf 1499315) (lf 1116992771199778870) (lf 1499315) (lf 1499315)) (node (lf 15101239449) (lf 87969184874504) (lf 15101239449) (lf 15101239449)) (node (lf 958557) (lf 7231979442191768993812) (lf 958557) (lf 958557))) (node (node (lf 14295408787) (lf 819738699360550936) (lf 14295408787) (lf 14295408787)) (node (lf 96111964126363120197550110) (lf 112155286896704) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101206689) (lf 909808493555515400) (lf 15101206689) (lf 15101206689)) (node (lf 3227943) (lf 6494001599448057430048) (lf 3227943) (lf 3227943))) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (node (lf 126457193447558) (lf 1117004865827602504) (lf 126457193447558) (lf 126457193447558)) (node (lf 61030211084363) (lf 114361557975048) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359067) (lf 8781541983078813581350) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 10200743947) (lf 1335443) (lf 1335443)) (node (lf 162730942431240) (lf 131957099724906) (lf 162730942431240) (lf 162730942431240)) (node (lf 101553901283135817486237712) (lf 9150621005030519259220) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1007715) (lf 8191029990041315360788) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 131950455947336) (lf 1302663) (lf 1302663)) (node (lf 1499191) (lf 112155286831162) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 936833392740794394) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148553160883421374) (lf 6125057705276382412822) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 100615985504407) (lf 1026904284635594776) (lf 100615985504407) (lf 100615985504407)) (node (lf 1597507) (lf 1035940071326974016) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 747682203089190920) (lf 15772442787) (lf 15772442787)) (node (lf 3473719) (lf 1071957877122252832) (lf 3473719) (lf 3473719))) (node (node (lf 14966579351) (lf 14227767360) (lf 14966579351) (lf 14966579351)) (node (lf 120410416455883) (lf 139646433149000) (lf 120410416455883) (lf 120410416455883)) (node (lf 1071985919098699946) (lf 936859778536783880) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375461) (lf 8781505959779352690736) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 475147) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 1144014369366425654) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1144040757645852758) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 8191075026037589147668) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 126452897726550) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 128649974579258) (lf 135802102669463) (lf 135802102669463)) (node (lf 761933) (lf 999906877670932548) (lf 761933) (lf 761933)) (node (lf 3326217) (lf 999900282413105174) (lf 3326217) (lf 3326217))) (node (node (lf 10268893333) (lf 9150503878454858579992) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 1026940568519524416) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 747687700647411720) (lf 61029808136231) (lf 61029808136231)) (node (lf 3547567) (lf 855785095276511268) (lf 3547567) (lf 3547567))) (node (node (lf 1008894837821472912) (lf 15435874376) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 59928551710789) (lf 1080989262411497544) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030076833839) (lf 8191020978444014092300) (lf 61030076833839) (lf 61030076833839)) (node (lf 3244399) (lf 909835988728627270) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4899151881) (lf 15704580202) (lf 4899151881) (lf 4899151881)) (node (lf 16040583343) (lf 1026920777310076982) (lf 16040583343) (lf 16040583343)) (node (lf 12544308434414017740820) (lf 9150621011627589025888) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577781943) (lf 8191102047635353419796) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1117019160485757030) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 1144030862041055290) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202699612319) (lf 882782497342062600) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277079) (lf 6493992588950267789338) (lf 3277079) (lf 3277079))) (node (node (lf 119857371897994) (lf 9150620972045170425880) (lf 119857371897994) (lf 119857371897994)) (node (lf 1026937276964839618) (lf 1080990361923141696) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 127008828350631) (lf 101166478606344) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 7305703377987562766374) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (node (lf 112713499443340) (lf 8486457149184428113996) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411994799) (lf 7231844329804901122060) (lf 131407411994799) (lf 131407411994799)) (node (lf 3539315) (lf 7453376426261984362564) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 139652607492186) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972615) (lf 9371981929517390020684) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 936849886958714892) (lf 16175194289) (lf 16175194289))) (node (node (lf 647185) (lf 126452897726528) (lf 647185) (lf 647185)) (node (lf 12282388627) (lf 8855419040162426601526) (lf 12282388627) (lf 12282388627)) (node (lf 15034122392) (lf 108859906113544) (lf 15034122392) (lf 15034122392)) (node (lf 69826438225983) (lf 8191237155624174780436) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954846693886673028) (lf 9150404799263056248856) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551833759) (lf 123151745351744) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181475939) (lf 720658405899026440) (lf 7181475939) (lf 7181475939)) (node (lf 3424553) (lf 7674593220167616217120) (lf 3424553) (lf 3424553))) (node (node (lf 6375596059) (lf 14227767354) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 1026937269984591944) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 891817184522125320) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 7305703380186586021930) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 83571944112152) (lf 1089541) (lf 1089541)) (node (lf 10994520702000933650442) (lf 139654083887216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 132505178595533) (lf 9150666041026793046100) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 7010456383720266088468) (lf 679987) (lf 679987))) (node (node (lf 1695903) (lf 954875280517398604) (lf 1695903) (lf 1695903)) (node (lf 11437260579116744491030) (lf 125351036977210) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489244826) (lf 101166210785318) (lf 122060489244826) (lf 122060489244826)) (node (lf 3260675) (lf 6494001593950499291158) (lf 3260675) (lf 3260675))) (node (node (lf 819738705199775878) (lf 1116976278525181976) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5570617411) (lf 981901273039798336) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382426180) (lf 999883785980035080) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440955) (lf 7674728328156437577760) (lf 3440955) (lf 3440955))) (node (node (lf 6509830175) (lf 15301640256) (lf 6509830175) (lf 6509830175)) (node (lf 129207314784459) (lf 1053962166686400584) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584194661) (lf 5682263784414951669772) (lf 7584194661) (lf 7584194661)) (node (lf 3506533) (lf 7453376415266868084784) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 1105992) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 100061330014262) (lf 4228243495) (lf 4228243495)) (node (lf 5839151171) (lf 8486511200076538052698) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 7010501419716539875348) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 139647037456470) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 981896874993221690) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701911) (lf 1071971068376105040) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326221) (lf 7674728322658879438870) (lf 3326221) (lf 3326221))) (node (node (lf 10805780629) (lf 1116976278525362200) (lf 10805780629) (lf 10805780629)) (node (lf 55531042054213) (lf 1144034160575987776) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 891802890870751240) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162439) (lf 936849888569327652) (lf 3162439) (lf 3162439))) (node (node (lf 123156108083344) (lf 17046683720) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928820162573) (lf 1080990361923141704) (lf 59928820162573) (lf 59928820162573)) (node (lf 110621361578709332299202606) (lf 7231799293808627335180) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3342703) (lf 936859785516154954) (lf 3342703) (lf 3342703)))) (node (node (node (lf 352267) (lf 17046683659) (lf 352267) (lf 352267)) (node (lf 4362477585) (lf 1116992771199664182) (lf 4362477585) (lf 4362477585)) (node (lf 14295916693) (lf 8855491123045232099428) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161204) (lf 828759098391920660) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403111059) (lf 10201071640) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 1026940568519524410) (lf 32439015923739) (lf 32439015923739)) (node (lf 9371954918371161129118) (lf 999876089398525960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3490073) (lf 7010555466210603302938) (lf 3490073) (lf 3490073))) (node (node (lf 2214813709) (lf 12214337590) (lf 2214813709) (lf 2214813709)) (node (lf 8412670172895966150788) (lf 1117021358502264896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 101166881308680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 891813892429758502) (lf 3244369) (lf 3244369))) (node (node (lf 12013887651) (lf 131955623329876) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 9371900864724097204300) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 6493992581253686394892) (lf 140203773452463) (lf 140203773452463)) (node (lf 3424633) (lf 7674755370644922777670) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 136354475212896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412361) (lf 1117009263874195540) (lf 53331750412361) (lf 53331750412361)) (node (lf 974965) (lf 7453376395475658784780) (lf 974965) (lf 974965))) (node (node (lf 1187979) (lf 116553870278663) (lf 1187979) (lf 1187979)) (node (lf 1466533) (lf 9150611981338590085174) (lf 1466533) (lf 1466533)) (node (lf 1794139) (lf 747674512212148236) (lf 1794139) (lf 1794139)) (node (lf 140204310388959) (lf 8781541973183208931348) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832447000599) (lf 1035911484024504344) (lf 47832447000599) (lf 47832447000599)) (node (lf 139650795946142) (lf 131948912115776) (lf 139650795946142) (lf 139650795946142)) (node (lf 15504023779) (lf 101165136265224) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 7231916398394055458848) (lf 3195179) (lf 3195179))) (node (node (lf 10805829787) (lf 15301640250) (lf 10805829787) (lf 10805829787)) (node (lf 1477220814650114056) (lf 1117009263874179144) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407411962059) (lf 1071961172301299720) (lf 131407411962059) (lf 131407411962059)) (node (lf 3318163) (lf 855785096081817648) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 1053925884748972056) (lf 4630585349) (lf 4630585349)) (node (lf 1053937981793255562) (lf 918834384642457654) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 1117012562409111638) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023603) (lf 8191048004439824875540) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 1026932874287022156) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 136347495432250) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869909) (lf 855780694075883568) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 828759098526138390) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768341) (lf 981868287690866712) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161584323) (lf 1053958868151468096) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 101165807435784) (lf 15369789637) (lf 15369789637)) (node (lf 3277119) (lf 8781541979780278698016) (lf 3277119) (lf 3277119))) (node (node (lf 4362346513) (lf 16643981376) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768067) (lf 1026943867054456904) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 6272559594774731063308) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457383) (lf 7674755358550294872112) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 13690830859) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 1080963973643763766) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 8634103167064992415834) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 6272640663966070390804) (lf 7986798679) (lf 7986798679))) (node (node (lf 936845490254913676) (lf 1035951068658057312) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 7010591510958326464662) (lf 1117004865827602490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424664121374) (lf 693631310173929480) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260687) (lf 6051252716781923729434) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 9150566928849641881624) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1080987063388209216) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 101166210138120) (lf 16577847527) (lf 16577847527)) (node (lf 3408201) (lf 7674728330355460833316) (lf 3408201) (lf 3408201))) (node (node (lf 3422855203) (lf 123158993305676) (lf 3422855203) (lf 3422855203)) (node (lf 100344827939107644646129676) (lf 1117021358502264904) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192090831) (lf 7010456379322219577356) (lf 132507192090831) (lf 132507192090831)) (node (lf 3457393) (lf 1071978769453793374) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1400971) (lf 1080963975187660854) (lf 1400971) (lf 1400971)) (node (lf 16107577518) (lf 8043699250522946633782) (lf 16107577518) (lf 16107577518)) (node (lf 52232641470535) (lf 9150666050922397696102) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039993) (lf 7453277320681902964756) (lf 2039993) (lf 2039993))) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1117018059967332410) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332689952801) (lf 720657306387382280) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 891813891624452122) (lf 3375389) (lf 3375389))) (node (node (lf 6241394709) (lf 12214517814) (lf 6241394709) (lf 6241394709)) (node (lf 56630687899719) (lf 954875276826345544) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081637) (lf 909823886718533640) (lf 16712081637) (lf 16712081637)) (node (lf 3391829) (lf 1071957877524906022) (lf 3391829) (lf 3391829))) (node (node (lf 6778298403) (lf 15033172054) (lf 6778298403) (lf 6778298403)) (node (lf 6375989323) (lf 8412697194487219961932) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762365821102) (lf 828753600296828940) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3539321) (lf 8781650087062056714310) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 3691307043) (lf 16643981398) (lf 3691307043) (lf 3691307043)) (node (lf 14027448523) (lf 9150593979034708475980) (lf 14027448523) (lf 14027448523)) (node (lf 62129856716849) (lf 8781397853597086302220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 79174300680324) (lf 123154362794042) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466419) (lf 8043735279319965663286) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 81371712356360) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007725) (lf 909828289731313684) (lf 1007725) (lf 1007725))) (node (node (lf 5704425477) (lf 136349643374616) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956079) (lf 1117024657037197370) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321425) (lf 855765297221763080) (lf 15101321425) (lf 15101321425)) (node (lf 3244321) (lf 828752502127362080) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 128655075131446) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1035940071326974024) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16644964582) (lf 107764488110088) (lf 16644964582) (lf 16644964582)) (node (lf 3359063) (lf 7453376409769309945894) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1204363) (lf 9060401163) (lf 1204363) (lf 1204363)) (node (lf 3288637449) (lf 131956831289446) (lf 3288637449) (lf 3288637449)) (node (lf 62128917192777) (lf 9371927890719907987540) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 7231799298206673846292) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 125353386082376) (lf 1302667) (lf 1302667)) (node (lf 12416491669) (lf 9372026953419035902006) (lf 12416491669) (lf 12416491669)) (node (lf 104576584825608357357895706) (lf 936831193717538838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204243271870) (lf 6493974572352735019030) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279848181766) (lf 83568655597592) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 175926223028256) (lf 981896874993221696) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 999881586956746760) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 891813892027105312) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 17046683706) (lf 12819095707) (lf 12819095707)) (node (lf 99740291179273090748661770) (lf 126450683002952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857656139946) (lf 936857579513495560) (lf 130857656139946) (lf 130857656139946)) (node (lf 3490145) (lf 999900284157935664) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 12214255627) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 1035927976698921014) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 1117018059967332438) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 991349) (lf 7231844334202947633172) (lf 991349) (lf 991349))) (node (node (lf 3288473609) (lf 1035944471588290644) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 123151745351738) (lf 135802505339063) (lf 135802505339063)) (node (lf 794717) (lf 114361558278224) (lf 794717) (lf 794717)) (node (lf 3211529) (lf 882806692101259286) (lf 3211529) (lf 3211529))) (node (node (lf 1261025489527685128) (lf 1116976278525247512) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 14161633475) (lf 136347495612480) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 936836688792256520) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 828759099465662500) (lf 3440961) (lf 3440961))) (node (node (lf 123705863954585) (lf 14630469704) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679437) (lf 1144037459110920264) (lf 1679437) (lf 1679437)) (node (lf 69826572574799) (lf 7305577262904345001996) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506539) (lf 936856486981271620) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1677860873) (lf 15033171979) (lf 1677860873) (lf 1677860873)) (node (lf 16040452267) (lf 100061330079798) (lf 16040452267) (lf 16040452267)) (node (lf 51132995510293) (lf 9150612004428334268512) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 7305658332095684329492) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1035953267681312868) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1035944469373550650) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202833862863) (lf 792710503452475400) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 7305631313796454940698) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 9150593950447406153752) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289221) (lf 1117018059967332416) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 936839987327189000) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 8191291207615796346916) (lf 3260747) (lf 3260747))) (node (node (lf 11208532131) (lf 136353133035596) (lf 11208532131) (lf 11208532131)) (node (lf 114362968260804) (lf 8043735291414593568844) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735727) (lf 6125039685380314759180) (lf 140203907735727) (lf 140203907735727)) (node (lf 3424627) (lf 7674737351848366751806) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 128657491050586) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893198023) (lf 9150611993433217990732) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792661942320) (lf 855785093665898508) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 139275) (lf 9328721984) (lf 139275) (lf 139275)) (node (lf 1466531) (lf 1144014369366655030) (lf 1466531) (lf 1466531)) (node (lf 16711852185) (lf 90168208162824) (lf 16711852185) (lf 16711852185)) (node (lf 893021) (lf 7674701299961603538964) (lf 893021) (lf 893021))) (node (node (lf 10268876933) (lf 819738699897421848) (lf 10268876933) (lf 10268876933)) (node (lf 96114251527134608588390430) (lf 116553870278720) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709957996704) (lf 936830091722391560) (lf 123709957996704) (lf 123709957996704)) (node (lf 3260711) (lf 828753601639006240) (lf 3260711) (lf 3260711))) (node (node (lf 6375612447) (lf 524346) (lf 6375612447) (lf 6375612447)) (node (lf 126457663250566) (lf 116554004594760) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030211084331) (lf 122058139484168) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391835) (lf 8781559997477323096102) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 83571943997464) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 136355146301546) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 9371981933915436531796) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1007699) (lf 6051225691885624573972) (lf 1007699) (lf 1007699))) (node (node (lf 1433735) (lf 136348770959432) (lf 1433735) (lf 1433735)) (node (lf 30239992635415) (lf 116553870213178) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 101165808132128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371))) (node (node (lf 100615985488019) (lf 1035911484024553496) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294659) (lf 1117004865827602496) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 101165404733448) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522871) (lf 7231979448788838760480) (lf 3522871) (lf 3522871))) (node (node (lf 14966841503) (lf 704576) (lf 14966841503) (lf 14966841503)) (node (lf 129206509478091) (lf 1008926169741606984) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584194667) (lf 1071967769371164680) (lf 7584194667) (lf 7584194667)) (node (lf 3391845) (lf 7305793455477668479024) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 524299) (lf 11074183301) (lf 11074183301)) (node (lf 3154468903) (lf 100060390490166) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1117021358502264918) (lf 6107603027) (lf 6107603027)) (node (lf 8523817079) (lf 6125057704176870785044) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 131950455947350) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 131948912115770) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 936857581996605510) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7231979443291280621590) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349911) (lf 9150539907251877609496) (lf 101715631349911) (lf 101715631349911)) (node (lf 55530505150531) (lf 1035947767908483136) (lf 55530505150531) (lf 55530505150531)) (node (lf 65427854647335) (lf 792723697592205320) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178821) (lf 882806693040783396) (lf 3178821) (lf 3178821))) (node (node (lf 123156108132504) (lf 15704342600) (lf 123156108132504) (lf 123156108132504)) (node (lf 42336231399437) (lf 1117018059967332424) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 8781316788803793485836) (lf 69826438291535) (lf 69826438291535)) (node (lf 3260783) (lf 936857586492899398) (lf 3260783) (lf 3260783)))) (node (node (node (lf 79791760533807327459983364) (lf 15704612970) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 1035927976699035702) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 9150666047623862812768) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144050661371723958) (lf 8781397857995132813332) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10403094675) (lf 1117019160754192486) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 136347495612474) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479630) (lf 891789696731021320) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293463) (lf 828752501724708890) (lf 3293463) (lf 3293463))) (node (node (lf 119857170497674) (lf 9150638986443679940632) (lf 119857170497674) (lf 119857170497674)) (node (lf 954875284410613892) (lf 1117019159478976576) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805726941383) (lf 855777391849848840) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 7674638259462424887334) (lf 3490125) (lf 3490125))) (node (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (node (lf 114362968211596) (lf 8634031101774372962380) (lf 114362968211596) (lf 114362968211596)) (node (lf 140203773485263) (lf 7305631306099873546252) (lf 140203773485263) (lf 140203773485263)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 125359358771296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714439) (lf 8855491109851092566092) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 999900281742016524) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647199) (lf 128649974513675) (lf 647199) (lf 647199)) (node (lf 1515699) (lf 9150566945342316298294) (lf 1515699) (lf 1515699)) (node (lf 16644735128) (lf 666609718516678668) (lf 16644735128) (lf 16644735128)) (node (lf 14093884496544902529118) (lf 7453376399873705295892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1237015) (lf 9371765728147973521432) (lf 1237015) (lf 1237015)) (node (lf 105015575691422) (lf 125351037042752) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 738672804676943880) (lf 7181492323) (lf 7181492323)) (node (lf 3457321) (lf 8191102054232423186464) (lf 3457321) (lf 3457321))) (node (node (lf 4228112407) (lf 704570) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1035944469373550664) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609034) (lf 909831583300042760) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3162463) (lf 936849888971980842) (lf 3162463) (lf 3162463)))) (node (node (node (lf 872488965) (lf 1008889888475185176) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 139654620758136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353741) (lf 9372062998708729348180) (lf 132506252353741) (lf 132506252353741)) (node (lf 111830139851395718072385586) (lf 7231817312605183361044) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695919) (lf 112159246434380) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 126450682822714) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 101166210834470) (lf 122060489179290) (lf 122060489179290)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 819742003801809030) (lf 1143997876692058136) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 6644359235) (lf 1008922871206674496) (lf 6644359235) (lf 6644359235)) (node (lf 13134604257418382426148) (lf 738678302235164680) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3506491) (lf 8191237162221244547104) (lf 3506491) (lf 3506491))) (node (node (lf 53330676293663) (lf 15435874368) (lf 53330676293663) (lf 53330676293663)) (node (lf 120410416439491) (lf 1080983764853276744) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584194637) (lf 5903624713299868942348) (lf 7584194637) (lf 7584194637)) (node (lf 3359079) (lf 7674737344151785357360) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 589835) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 981884780365217846) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 8855446081551400173658) (lf 5839151123) (lf 5839151123)) (node (lf 8523800679) (lf 7305649324896429572116) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879587985) (lf 139646433148939) (lf 11879587985) (lf 11879587985)) (node (lf 135802505322663) (lf 1008918473160097850) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001951) (lf 1071978764957499486) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 8191237156723686408214) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 1143997876692238360) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 1026943867054456896) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 936838887815544840) (lf 16040911075) (lf 16040911075)) (node (lf 3227975) (lf 1071957877390688292) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 116561923440716) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 1117019159478976584) (lf 51132458639373) (lf 51132458639373)) (node (lf 110621361574202983892762670) (lf 6051225687487578062860) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3375473) (lf 999910180299456586) (lf 3375473) (lf 3375473)))) (node (node (node (lf 614411) (lf 100064618414134) (lf 614411) (lf 614411)) (node (lf 7583834161) (lf 1144014369366540342) (lf 7583834161) (lf 7583834161)) (node (lf 117112149942421) (lf 9150639028225121796196) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161204) (lf 7010555462912068419604) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013723795) (lf 10201137176) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1117012562409111610) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1144037465621381278) (lf 1071933684510195720) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522841) (lf 8191147086930162090010) (lf 3522841) (lf 3522841))) (node (node (lf 6241394715) (lf 12214403126) (lf 6241394715) (lf 6241394715)) (node (lf 1026937276964839556) (lf 1117024657037197376) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175128805) (lf 855780690384781320) (lf 16175128805) (lf 16175128805)) (node (lf 3260753) (lf 909828290939273254) (lf 3260753) (lf 3260753))) (node (node (lf 15235113123) (lf 136353669906516) (lf 15235113123) (lf 15235113123)) (node (lf 6376005711) (lf 1117004865827684428) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 7010501415318493364236) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3449251) (lf 8191264204709729747014) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 83571943604235) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 128658162139236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 53331750395977) (lf 1144030862041071700) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 8191246158425383026700) (lf 958563) (lf 958563))) (node (node (lf 1187975) (lf 116557292929096) (lf 1187975) (lf 1187975)) (node (lf 1466517) (lf 9371972910223507357750) (lf 1466517) (lf 1466517)) (node (lf 52232909905995) (lf 792710508083281932) (lf 52232909905995) (lf 52232909905995)) (node (lf 140204310388927) (lf 7674755343157132083220) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832446984211) (lf 1116976278525132824) (lf 47832446984211) (lf 47832446984211)) (node (lf 1144019320927797406) (lf 136347495497792) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772459235) (lf 855766396733407240) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 7305703374689027883040) (lf 3244331) (lf 3244331))) (node (node (lf 10805829783) (lf 15435874362) (lf 10805829783) (lf 10805829783)) (node (lf 1477224663142137864) (lf 1144030862041055304) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 131407411962027) (lf 891820483057057800) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342687) (lf 882806693846089776) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 1080947482513244184) (lf 1409392645) (lf 1409392645)) (node (lf 128654538793098) (lf 954863182198292534) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670284) (lf 1144034160575987798) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859795) (lf 6051252713483388846100) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 1144026464867303500) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 112155286896698) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869901) (lf 936845487368699952) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 7231916392896497319958) (lf 3514795) (lf 3514795))) (node (node (lf 13745439023113) (lf 1008889885857742872) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 1117009263874179136) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 855771894291628040) (lf 15369789605) (lf 15369789605)) (node (lf 3309887) (lf 828753601907441700) (lf 3309887) (lf 3309887))) (node (node (lf 6509830161) (lf 17046683712) (lf 6509830161) (lf 6509830161)) (node (lf 8043708269824413548682) (lf 1035951066443415624) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 6493920523659648335884) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359083) (lf 882809992917844030) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 13691347020) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 1116992771199598646) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 9150612001129799385178) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 6494001592850987663380) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 1053965467167572064) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1144026463994478650) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424395685918) (lf 720652908340805640) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293455) (lf 6125039693076896153626) (lf 3293455) (lf 3293455))) (node (node (lf 3959676955) (lf 9371927857734559154200) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289283) (lf 1117015860944044096) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 855775192826560520) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 7453376408669798318116) (lf 3457353) (lf 3457353))) (node (node (lf 6644080675) (lf 125358016593996) (lf 6644080675) (lf 6644080675)) (node (lf 114912724082885) (lf 1144042956669141064) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090799) (lf 7231817308207136849932) (lf 132507192090799) (lf 132507192090799)) (node (lf 3482023) (lf 7305793463174249873470) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1663115) (lf 1144014369366392839) (lf 1663115) (lf 1663115)) (node (lf 131953275027600) (lf 8265060179407863906358) (lf 131953275027600) (lf 131953275027600)) (node (lf 47834326425623) (lf 9372063008604333998182) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040507) (lf 7674638249566820237332) (lf 1040507) (lf 1040507))) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 1144039658134208570) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 738671705165299720) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 936849887898239002) (lf 3391773) (lf 3391773))) (node (node (lf 6241394701) (lf 119858981978166) (lf 6241394701) (lf 6241394701)) (node (lf 56630687883331) (lf 112155958018120) (lf 56630687883331) (lf 56630687883331)) (node (lf 136355549855972) (lf 936845484885409800) (lf 136355549855972) (lf 136355549855972)) (node (lf 3424597) (lf 7231979452087373643814) (lf 3424597) (lf 3424597))) (node (node (lf 15369281699) (lf 15301640278) (lf 15369281699) (lf 15369281699)) (node (lf 7449731147) (lf 8634058123372137234508) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762097385646) (lf 7231871351402665394188) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3187075) (lf 8191291228506517274698) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p35736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c602f8130826f017c09b413980be04e2044c0790111022e03c808a826b017c09a413380be04ca0b5c07b02d505a603d816882df01ec0b7438d80c60e321c7c063071d0e260318388a0970d0482550d384da434a8aec67d05e1456e2958032a2b3067c0e5408780f2021a820c50b2081455e025915580f2034404351538a1a111a8a8c50d039d0e460318390a29f068c27c514d8a12073a8a5c5db0d551cfe3ce873e8ed71d043b55149a13e08428a3c0e1027a048a8a2c02f06e9450e03d81a9226d45060cf80b8a27f04ac07f513d83ce080a38ec71d0471406e03e901aa277099c30046dd882a15d204dc6dd013544e606d8409017144de06d9135881602e285ed0bd010944ce303842ca26301d4866512f8eaa1b12896c05700ee42ec88c512b8e9a1d2c195512980c2159c1c7510f8666443a3b1c8010ec5449e03e825b01710f0e03f83c2a15b026c856812486430b5419043c580fe0f12892c06104ba02e2891c399085544860c9807301ce0ac4866511f814a0a0a88ad1150789447601b8084a2330fcc02b83332231446e02b9119872e0e0a88bc7710859445601280b88dc31b8404d511388f2053424d511180ae0504092510f8b2a0ea2817c4fd205d443636487748daf1b5c04d47e5900e1f9431b510b86122aca884c2e905c1441e27e8430a20b180c14151038606290a39ec7d10e79440630c827ea147005404d90a30d611c8e3ce8722848701f412150ff80be06b409947538fde1d4a87ec61520651d6e3a0875aa1f7185414150bda17a026a36cc6d9013540be04d8431205e1b5a87cd0e90655429e0f390a6a1ef1b24369423585e608d287ac4bb08a61344252509980c24262879d0e304521c5c3fc50e38c8e438a878c303064943be40a8733900e1cca876c7790e821b52875c0d304f5430603c80d3218143a63fa87468d731ae43bc50e784ba085a33ac67521cb1a443f9880710091c5e3ef87168d7f1afc3c1509984ba4262871c64f0ce9438640a878f900e1e3a86fc27706494236375871e8e631cc4409908c8feb1fdc3fa46df8dbe026a86ec78b0f52206a3bec8070ef91b0e19286c30e61436e21b861a8d37196426a869aa1b30a2418482f8a1af034485448119026204484350d59426136450350d3881a02e284dc0a1014e426a868c2370e3b026c851871c8e371ffc38d50cf83c21534108470d8fde1c32364c7ef0d91433602c809b215a04a2865c8130e61432606c850d03a5431e05a83208da32004368501d8c6e1a4480e87e2a18b1a6c861c691203a2042860c04b010d42fe400871ca17b1b5c3ff86cea1771d6c35cc09b0d721b8236dc6db013542e6197809b07061b6c3abc7ef0ead42de1998481070d42d607390aaa16701fc858c407017142be856809aa15742ac04d46eb8fde1baa856c6eb0fde1b6a855c6dd20a2048a854c07921351b9e3ff86e6a14f09a403082c3042d1bee3e886faa14b064409146f990021be2121c1e904851d563ff8754a147200436c416d80f605b2387c0a104f51bb637687d10e1d427637387ff0d891b9640086e4a09301f484e471180fe412235bc6b70e21428640a87c1900e1f0284fc71101361adc36f509d84ca08fa0b8c07b01ea05c284dc049010d42660f38216a12f018413481e704311f7630686bd8d7a1f7284ac64f0d3240368068672a01f01ec0b8431b8c9e403a18cc31b01660c62849c0b506391cbe2f086a68d831b04397509183e207cc32246bf8d7e1fea847c4c703761402846c743064d422e3288672a11305840c050878c9e41da835d06b0e61421632e837d0909420e0d7831d016e13da840c2771e3541fe0f580328d871b0c3a1507d84ee288283dc65b0d3541e63a1872790261c9a83bc67f0d3541d608e82b88fcf1f9c31b47018e021dfe3fb877ea0e7198c35350719b0a35b41798d2e8deb1afc37a506f8f2a1ea439b506d8ef61e36409878ca0d7204c3f8506981ae09ea35dc6bb0e560ae2833c4a50c6e1e443fb87e68f0f204c3c3452f8c8a00b4017852ea0cb099411d506384c608f2830c36507cd417e1da83e68faf19fc34b860b1022204c3eb444989fe1fd43fb87a4887f10fc0528448a0bb196c18282b6a0b7192c2268468a0b3006c017836ea0af07a411d502d868240b282ac07f081e0d041e2473b8ffe1cea0e6c0a5016a0732829c75920a31f44376438b8716413e2ac85630c89413605580b1006507b634887b10fee20220f5c1eb03da1912825c063081e0e22824c4110789411e33e81590935411620c80b8a08703cc2315041881640fe0d184f0a07b0a8432247978ffe1e5a0eac09f015a07420e7c1d50142073a81dc50b2073102c2235037850640d605981d0a067035c141503188561d54817c7ff0ee140b603f840f077d40a603f833b205113ce0318339071513be27980b509dd40ae2048446a0530f7c20383bea04f10241c450258d220c9440288070e89408e10081ff0065408625f8683074616cc80fc4a30d221e3480ec8131005406e133823ea03307bc11d50178c8e19d429b90158fe61ebe40387aea0271a0c25f83a30951404625d84a4a01f19d434c900d8fe2402e40988108cef191c329867682d703f40b546798c8e19e2804c6470caa19da803c45b08ba00ca802c68505120c0417b46738c8e19ca801c421084e301a800c37d0735) (ReplayFast.packedGroup 6 0x22213ec285014609f292dd00b0d2d49662898536a4af113423552558f4e206a929c5bf0d31494637f87a2a49f099c82b47c386820e421bbc7b10f850db61b6801f06ed49363f686bd0c21492e06a8088a49301341f1833b06dd491e3c18808a48b12ec28052438efa1ebc29a863108d1490622c847aa47f0c0c17d523d88b248ee1b2847a8b371fb43e2859aa4730a34155523786ca151291ac0ef02d148ce3bf8734a463147c2d2522f876a12ca916c7a309fd48ae3c892298efe11aa913c265063948963f98672a447148c2908032a413131c904522188b212ca90fc63b096548760d38168a40312f4900521b8bce02e290cd0e9064d485e20d81b10a1d484e90984b6a42b0d341f352138c761aa4908c1a7231d483e86586fca41b1a44312867287b701dc03883daa4171fd43e143db88460f6a904c07300e207040c15207a1ea48163c887f50ce5480e20985faa403113c25451ff80ee0ffc36b51fd80f2034405c47e38aa61ef43f151fb809a0222188c2f3062147e61e183c506760fba8b7c0d922dd44d60d180d92269414e02c8481100e414c09451f78a4a1692186c24b06461b7c39f830ca3eb03041e78043010947ce06083cf008642528f8c03d072a0e0c897d12f00dd47be12f91c0a3db01ec27384e3017247ae010900ea3d306948f3c0f502d112b6256816aa3cb03ec0b451e3832e0ac409151e18a860dc28efc0ef23bb06740b451db8186010c1e88084a31f05a40b680fd0965456e06b918e9fff036c1414ff58a5a456a2b7c56f07ee10047fa456f9ffe0fd47fb45698ad215bc32251d98d2613e28ebc547071d475609d80d70395474e05981caa3a3185c14151cf8cd61a928e6c0d7039602cc13d4345868a0d0c322471d80ea0944179871ca397446c1b751c988120e428e3c7cb0f22128a8e2c5e50d49470e22784a28e1f02cc38751c181b644028dfc415072146f61fb86d6a3770ce481351b981a642a28dbc05f035602e28c7c19f231d46d62f786a4a367005c043517b8356097c8bd51b18bb616a28d7c26121f5450602f9140a35b097c83451ab816e11028d4c1af062d469e12f81af226d41160d79044a34b17fc2fe85250b55468e1978380a343177405c519f84be09ea869c1ab00be434a8ced11b06e545f620c917ca3370b641688644a08b09b482251998a3e16aa8cbc415071145f6351917ca32b14fc32251938c06160a00ac12520a200528c8c4090881463e0a781caa31b432c401518b809643128c4c3390711461e0188370a30b07ac10151838cfa125a8c0c4810251445e36b9116a2ff1ce431b517d84da17fa8bdc2c5062d45ce8b98316a2f31a8c18c5177899a448217ac2f5203945d6351831ca2e709b43525171865e0e0a8b7c50b03a145b60768130a2d71d2c34851698b6a1ea28b3c77108554596351826d063d458e2a18372a2c31e2c3f451478f1a128a89cc0d507ca0222896c54322470ce41b951218d2244763a58326a2370cfc19e8644a223065436b510f8342072a883c8090f4e13fa86cc0d90881433e0a090a4a18b035404350bd8cfa161a16ec2dd0c7a0b9285bc0d10395425603890bca0f719fc862438b80c60e2a81bc3fb225908d603a8234a0230324891481387ee441a407c077221d203612a912090170174867480787fa42da18dc67f0635201606b90369003062c8a347ff80c644e23fbc18b22211fbe1fa911a8fcf01c488e47df8d0a43623eac67f21291f4e33f907a80df015c037459b8d02166a2ccc6810b31165e3408596894f1a0c25344a38d06128a29cc6490a7102160388084846f01d411b416780e6059a1c1c05d07050e9e03b83a6870301741c0438780ba0e1a1c2c05d0709084602d821082530164094412580b20492093c059024d048e02c8122874b01dc1d2446d8c9611b2238c64b08e111be325846e88d7192c235423980ea08e21d4c07707511a5e33f869685ef1a1417b44a98d0612a2252c68309491f46341901085fb1a1417e42fb8d0a0bea17cc68505f111a632584688d3319fc34c453b8c9214ea29ac6490a6914de32485368f971fdc3f347bb8fee1eea3c4c7f70f111cae3fb872a8e2b1fdc38a46f38fee1bca3d8c7f70f611ea640388048edb201c3b646ff900e1bfa359c7ef0d651b5e3ff86d68d5f1ffc35747618ffe1f2a3a6c7ff0ec11d2e3a6874a8e731d3439c47198e9a1c62381c74d0e051bde3a686f68f4f1ea43d347958f521e523c5c7a90f151e0e3d487828edf1ea43b747c58fbe1f123dec7df0f791d7e3ef875e8f671f7c3d946b590261ad23dfc8130f7d1ede40987b68e831d043ea479f8e821e7a3bcc7410ef11e763ce87d28f371f443cd47098fa21c22358c8010d611d4640087508d23203c3484809901a1a42402c8050d21200e40186908fdb202c34847eb90121a4231bc7ed0c6d1fa63f586368fc71fa431b46b58fc618da00ac6b500291ace35980148d631ac400a46af8d5e00528afc2f30326094418650a581ce01648525129881244a2873c06121cd43d634190f48d3719fc34d506380fa418a832c07d20c9415e03e9056a04f018c813503b81b240ea1dfc07f077d023603c808c842f018410b43c180fe0f0210fc061043d086e030821a8433018410c421d80c2087211dc07d047508f603e823c847f01f411f501980fa4062120c07d0481)) (q (ReplayFast.packedGroup 6 0x15d208cc87b015a027c09d81d30cfa0b94031806100be0154411889510ee3c9c7878d3d1d523cac1fa82b10192046408e8f2322ca3cb412b90bb25454d9e2618500a6cb130c02f87830f4e495c28081010362056a9b1c03d00de0d743a886c6a6c3018c9b0839707323a429b0c0631a13342c1c98d08a6b7017c9ad535f86aa361a9a4c39707323f129a2c5b525d123ae1cb8fd090fb20dc213883e90f7199c1759344907715e42be887b1076109c43e820d11d547c619791f09edf018c0308d631e833d041138f6c9e8701846b38f43044e3dba43dc579269120ee43d820d11b90b9605880ad05ca13dc41d535ba6a64d6c682805f26bb04f468e535b80be4d4c69e53598042005c08a5353a6a605040a18e24a6a7390c09f8ea89d9b08443768128907719f441d813b00be239c6c78ecd02823caa7eec13f02823932693c05f1a4e352409e8d1091cf02b404f81d2907719f417280b1015a018427b8f7b05ca20ec05680b109ee19f40318fd925da3f442a68fdc907719f417280b1015a027c473883b0af6111c27b8fd891cf19f417280b1015a123c27b80b1013e009400b8fd9088e15ec2be88a9118e239c1b983551f91496e92d87a0a67b0c948e8c74b10392256452882f0386222a448c141028638aa172c67d05c92206057809f23a10b9617288810af615f499e92ed0c324d049a980ad013e074c9aa935b112a232c9ac8890a6b722a49a1854d2696364244ad35506fa225446e935983864d5e0368d3ca6ab018c02f8ec91b1205047935353907620bc41a934306fa21e299ec0ad013e018c7e781d3267a4d4641d882f06fa20d29a7cd51269b08846ba534380c235749a18f6aa69708941118f46a69321dc10688a8910302c404f84471b1a01844408f78a68b018402f828d05c54cf602f8ecb1b1a050479442e58cc6123c177933d0162027c9a282e5088e3634440c0af013e08941418fa485cb4d143318017004615ec2be8203004a005c1b9887905ca22a446388e706aa361c1118f4e85cb009400b8373041a0b94440487980c636241118f5085cb1534031806100be3f4c1be86a305ca21e29a3c063245b36241128fa09103018402f88a3113e229445488a70cba192c22684c3041a144c43b82e311020a1c34287e524594d16058809f00c23de46ae84470c3215f47b593412687089c79f5341802e008c101533f8cba4584842533d8d4a3f64976c0b1013e4bb299dc6cb0eb20e5c1c0800700dd4ce683c8326a66f1d4c3b25335a09a0e42999c41707214cc62b392ac864309a4190532f814a028c3518600a65b0f8c995c33b077d4ca633586a6a64f093406086daa64b424410b5323874e17443ce8768a64312840b3531f8322039c094531d80b2066436f531b869219120a5c14b02654c661278210a62f486433c5315882616741a483c0a6271494315862923ee169c1d0822f094641bc17b53118fda1f142cb530f8ca628123c9c7c50f254c360ae82f8a617018410c802901714c263f987af0a69419e26086830512058483353078bc24c1633486a4a5ff16e497f530386aa4c0628a8534a5ff0d4c29a524f8a3e466492785a4a5fb0ed41f644bb8976134c25152fb8b7a145c2cb51458036451297cc305064d4bde026808c9fa73f2c6c883951fa54bd66ae8f73072a3dd2979cf691eee16547be52f185fe1cbe334872ea5df02ac04e92ed8c26111a975c423220d4ba693b8500a5cf1fa4972c78308d138ce7218e3302ea3702437c07f00fa16e42d98869233221ba45cc4cd098222e2971c3ff25c317543ce86dea5bf38fc0ba8db8a5bb191c184831aa5b701fc03c843707d54b663238674a5af01fc03d84e3096d4b561d184a2a5a7113c23552d180fe01ec96850758cc241d2968c45909714b3e2ab8644a59b1fb4965c6bd0c151f763ee87eca5771fb43d98534a187430c34c4e4580fe01f48d84ddd9bba37ae95d8e4502f237aa771c7330e511aee35d88169bbb377477152c985724b1e36087fca31b05848c682f8a58b111c1f550f7806e01bc87b87e69bc705ec0b98de2a45348a43f552c3a48e11a2960c5db0c354afe32386730fe61ebc3d4862d0a6d4af63fe86729c6b054c0984ddd9c6a05ec6ee52bb82e605d46e152b984c607bc10c52b784ba4ab295ac6270c621212959c80321960bda958c1f503ee1912957c075048e1b7a956c1e704314aae27b80a108894aa628484f6a54f016c0ec86aea54b0ffc199854d070d4a8e2a68384a543039c856529f80ee0ff436b529d8182032c66f529b8b1608f294cc6570d314a5e06b9295834202e2949c61904f94a4606b928f834602e2946c417071d4a2e12d9056a5133c9c7d08fc1250f06849375285805e49948038114902320443f85015a02a19ca45ec0532339226e942889b06aa22f2942c35706a2229a941c3cb07923712940c64721ca402293fc6bd0ff144be8978380a1c3438425242bd81b203446e542b5856a18ac15e527d84920934737527b89420e92392c7410e4949e61348316a4ef1e9c40452758b2a174a939c07d04ca02e2938c0e101ce36d2937c25f062d49b60d08316a4d71ac4363526981460c5a856c0592159499e0298032a4cb149c931c66d0c89076e12381db046d49860d280f50271497e20a838e8f87103c3e150af831642bc093525d834e099418b428581a6) (q (ReplayFast.packedGroup 6 0x1dc0398cd91a1a33ec257932c866b018468080af013e095c1248d1321f6340a18dc18b0dbe1adc18d41e59a0a19f464480611a02321c0ec81e503c633fc3d687f10a8614e433988e88637084415682f083c707940f186b481d332240308d0100be33e46438055104e2344159831b04aa0ac436d90cd0eae004407480eb070e153c2a5846c8637344c643831a8567153412b86db0eae0e1c0088337066a433415982af08db19cc35a87f0883b341420e815919f910760308d011a22017c67c806300aa009400b818b24fa141c248848d1a1e4d841fa8393019a0dcc8b1853d19fe076420e8d130a9a095c23685750cd219b443d8d07056220848a4441d80be141c6879361091a009400b83730a7a03341c983f5092204ec67c8d05016202bc0108023083a0df4236857726ea118c25584e30476469220ec5bb00c2340402f8cf9190e015441388d1083a0c6e683831b0d462352236c8ed118e233423f848308da1afc33953758aba0a5c322527d80be33e40c58c8900c234046888c871ce602c4056806300aa046441488cb09ee13c4471849306fa11fc241837b08b2237423d866924fa343c06686730fe61ebc9a686450aea0a1c35187e51a0e079412a82b122914d361a685110a7a149446d88df0b6214d293ec69300be33e40c580611a0202c404f8055088e110430185e107be0f946898d0d19b2095c05f92e29ce702c4056809f00c6018402f805509f6083c7398119269a343c6858d0519f234442238441078e12640ac8cfd0316124c278849d08b211ec1ef83e51a1a336403b83fb06660e9405f861925da1dac681927d0dc14dce02f8cf9031602c404f844700c234040318d0b00aa18649768d031a2649f406584030a9a4dc41c3800d002242b29b8c7590eae414436d800902494d3627d82a51ce64d341548d50a6df14542d88536a6db19e4420536b815e027c13d534d8162027c739936b088e186403082a5269a35729b5c20f26d30a946c653438b12161c991c51d0a8947ae257900e9d0f1d8c3854e7d8a2614d2739ce73054a39f2740c6a3108539f610780b1013e018c73e8e99088e018c74c86191cf601841128e669cfb083c1ca886d1cb33a4c73e8e8126823962740c061044639aa73ec0611cd6150c7384e79a2c639c61118e5890db02c404f8441088e4bb443680611cca39be30c8e69844a39e2436c3c70c32180c1ef8e7110d939760ac88e690db01847378e69015e008c11d85a91cba16544364e719ce208947404e719ce2089473e4e718a9a095c20180af00460ccc991858b0b2a08f41128e709ce7083c05880af013e018c030802323d63a247428e61088e11041ca8603078e3a0c1ef92ed1d0e3a2c1fd833304ae1534991858b0b2a08f473951eb8232124c23c80b1013e018c1079365088e018430c91eb072a4d0a9b2cfcf26ab0e547e3534fa2c64d1e1118f54a6873dcc99fc2251f3d458e012801722c54a8e9a59342a54302c404f80631f9e49ae22391eb80c601847ba8619268d46ce0569234841f083c03188771b124d240318d8900c23dd41118f511bdf150c9a0420f90ee083c1528def26c201840318e67002e008c1118e5722cb150c1014e1f813e46ca6f7c877041e3c8c0ac80631bde3cec0bd8e1f00c2018c7c580af044a43ac7dc4def90ee3c8c0ac841b016202b42788def015a027c0318021002e022485dc1691bc137be04f8017010e018c1f584af1bc3378477381791bdd37860bd81731bc134ce0a08f32992b088c29c4c93876a169222ac4c70a0110761588255215d083e213841f10ee018c6d48d33192601846b18c9500be348c20e8429023202c40568055004a3c8c09d815702b2342c6a180e1031642ec24984f109ee127422c869308f6459485586db0db21b8415782b10ec61d046ca86a31b56174c2ea858b0a2e083c99f84550d660e9401f8da519de0f8c1e0516580c2018c6b1825704aa36ac3518d94a177018c02f8d23031603840308d63015e02b4856825704aa36ac8ba8d949a67018c03b80731b4a34cc796c4af10f93c8e08c84989d5311ec22c84f0915b055c454c4790935074e0ac81d2914f0c0c84348a588e6124a43bc393072e046405880ad10ee361c6d1849309e21164451c2a508f5227e19983a490ef046443b8492912b0644950487d815a47aa43dc0af015a0c7a43bc397015a027c0e88479015a027c0108017010e05a4417483b856242aa417c82519fa33640ba8cfa904b209466f81791a5120960bd817319b9208e0388077104a33a41f18d8a8fd3209c856428b84ae09246c886151ae90466056809f05ca19f408c828b091e074c3f483970726361c23c935b10fa15ec9a847e9891e19f403180611eea4d5443e857d268221e2145c0af013e018c0308025002e0a2c6c48f7526920dcc2be8283268d0a2e057809f00c2009400b8397072635746c383730afa150c141934e823f4d246c44119823221ec43b882f11461984247889f089a192c452867d26ca208c172806300c2017c02a8025002e20ec2bd857d1152229c1b9820d0a263dd46ae8eb7196e3dcc1bf80c9023e1fa401e828b111749ac037483b823221ec43b882f11461984247889f089a192c452867d11164d9433d82e5015e02b404f806300c2017c14188ad04ee3dac75e8fa7197620ec15782b10fd2160c7ce851122ca) (ReplayFast.packedGroup 6 0x33421787710f2e4a7c36b84db1a1a01c424e932d19b1153e0d88159106a23440a486f70ffa19e20e9c54b083a0e5c07480ad013e13ec27e81d319f910762a580e9015a027c031841d0a9e3a6444884fb09fa074c724489180c6342c460867d00be38a40cc83f7019201847338055004a005c46388910dc21de446a8371078e10bc474c6030b11231e0318d0b00c2399c012801711d2018c68580611cce133c1e38cfb1b8e0f8c2598459118d33ee031805f1c52342c460819907ee032402a803721293256056809f02b2072a460c06100c6399c12482571cf63a7430a8e2c912302c4031807100ee371c9968e968a9f321c2a5441d8a9603a420e8c8700c614340568021002e39242a7924b02d222422a7c063099e02b41ef83e51b8e05d48c78e38883b152c643841c8a9702c404f8063004a005c2a7854b06de0f944608e851c2649ac031850d1e4e46cc0ba8efc9183153c01280170a960dbc1ef80e9099e017c4608d051a3a362c24091b31a5e12dc25088c8918333ec2a7854b01d2133c030805f22c6325446084811d6e088c7584c958162027c223861925452306012801706de0f7c1a693592366124425b88c111a2232464a867899f7152c0308e6122c6088c729454b8a9e03a4058809f00c6018402f84791a0a3a147128e61090233ec721850d088e18642a54cfb80be389468281b10282056c41a454f80c6153c23c8d051d0a0e5c744454f80c2153c70b8d8c8a9f03a42a784cf072e341467d8d3d09fa143c02f8d591a39153e031854f1f9d33ee0aa8cfa8a9f018c2a78d889c9b0a9473348cd80c234040318d0b004a005c21b861306e2344c2bb854d119938f627e8d598902232a462c0af015a0c5a456c26f044a3dba449c22f2009204640890e2866f018412482471ab103a619b80e9112622b428382a51b1d22b644980e9115a23146d88d8f0726055c67d8da29c5b02bc04f8282918b03a419b8893115a39cc057809f00c2142446283931c5a055c2468d5d1a7a38f4124827b1ae938f61c98d87004a005c1b783c7104601846ae91631aa2033402f8d1d03160fd4057809f00aa1b5c3b8842f0c0608841418d749c5b0a9467d8d86918b03a44499368916736b41e78cf29137226c4598353118934ce25e92d2999b168411e48ad9126018c4568d8891270cdc074806300c2224c1a68399072a33349b28f8904460a9c7b04ccd80c6141c1528fd091270cdc074806300c2224c2838d3302ae1234666854f1c2f4d3c7bc454f80c601841cb854e9a670cdc07488930a0e018c4568cfb199b4d247e34ccb9e520e5c7934c899e660e5c79a4893912632241cb8ccb199a33ee23c9358999b055c0aa8f2a99973fcc2868f369913018c7f78fd1190f11e4699489380c6008400b88931fde321c7e84893818a224c030805f00aa0e5c6448cfb091a122c23c8835103e210476b8ccb199a3f247c2837d06f6194c23f86730fe2078c18d825504923f8c8f78fb299f733ec7e48d3382ae4d6267dc025002e0dbc1f2935902ae46cc78081751c2d322601080171fe63f64643c47902ae0452449c021002e04ec44984790229224e031805f11260e5c7f78ed30a1234ca449c8931fe63b5428481411e69224e283850d1dae050479b43379ce6224c19b88dd06fa232a476c4cb08e10cde08c80e9066e11e424943379ce603a444983370162027c03088ad1aba361c1c98d8d088e18642bb8d7504424d046a848ad854a03a219bc397023202c404f8061004a005c19b88ad08f20dcc8b18577088e4d1c7bc4337872a0e5c058809f00c623b4223936502ae0cda476c06300c201b441b815726ca3dcc46fc619267d236e1a6806300c21fcc3fc87af0ebe4d341cf85750c8a17842f4828711c2237c3f284210a2a22ec1b288da912703a447688930232018c24d81571b124d249504893912603a47398111066d224e0748e7300c636240ab883700c639746a181b9112523b607484790232018c03088ad0a9f3dd48b1887881d3018c0308025002e03a47338d0b0a9e3a649b088e91ce603a40318d0b0a9e3a64742867d11da238c1cc936100c2399c64483651196321c46d4c8980c6342c9b08061118e399a476c0e900c6342c2a78e9907324d840308e6711da322424688c7a2c6231a644c0631a16017c7148e9b0a1239240a08e850cfa018473388411912125a64ac4bd0fe61df42384c8986ca20d441c8c878ca619cc3f987f10f5e1e1c95a8c9491db018c685936100c2399c012801711d30dc446ac543118f088c72b454f80c603a474d85070a9d224603186b59c7239240ba8dc68a9f03a420ec0631a16018473380b1013e111c30c81e5844a39ea074c0e9072a0794436841c8a97089473a441d872a0e5c72c433780da20da0f2c0e9072a0e5c030805f03ca141c7448e6b1d2619f42848e4b018a224419b848d1cf10cde6518ca500c239ac744805f1c56015441a881f10820df423f848306f619cc3f881e30636095c12a8ea31d1e1f5474041e580c2017c7508e6d1c5a3a542868e4d1fba10741ef83371c7a21f4259847303c91076058809f004a005c221836f06e215dc2469350866f0f940ba8dcc83cb458c1118e5a81d3344420e8f2300c2340402f8cf91a0a02c402a850919fa062c2838d0f26c20fd41c980cd0cfa03a41be847f0906079419a831b00e2)))) (q (q (ReplayFast.packedGroup 6 0x34f440f818b019a237c41b88270dd6478c40081251b0a0ab42408d8f02e60c7c8f68d2e904f017c68e818b00c2357402a80210db609540b988cf1b090b9602f88ad1a3a01846ae81e500d204041728d87065e218c37786f120a21e743ad8cc302b634f440f818b1a2613ec28388271b1d344e02f8d1d031607940308d5d0162027c0318055088e4bb414586191fa635d420180cb0135330e0f28d87065e017c68e80611aba02c4056809f00c6143422392ed0c060a2c7e984030a9a17541c3869309024aa46c748639a2622b40f2806900be3474070810102b634f40c581250902330c79142e580d2017c4568d1d01c207946818ce9007e34941e383df1b160fec1998d590dd20b940c888631a5d35660308d5d015e01540118763119a0e9c94d8d6c85cb22b4034805f1a3a340c6748d2503ca0f7c0bd8d3d1ab2106c07081250902363c17290410926116443184b89ab301a44568d0319d214340bd8d3c9a4b02c404f84410a1a330e02f88ad1a3a0794034810102b620d424085071b1d22b60f2839700c6018400b8023115a4d947bc822322ca3d52456c1e5072a02bc04f8061115a3dcc11291011f3d22b64748def254520860cc848102490796056809f00c6079466188ad10424d247e7850d03a1344e28681d4904301a402f8063115a3b2407081e5027e01847ba803910421b8c11181091ea1208645681e500d2017c0318ec9027e03846618d131f9e032469285091fa206641fb882105fe06c43738123055a4a240318061044a3dd2692c1d51985208602f80631d9201847ba805505ba3f0412a82b1104242aa689c0b1013e14349354d0d813e005c0444109a2c611940844d03802e44e2680c199024533fe1128f8099fb143472e48df89f6237a67dc17b00d133e61818810915b0794151936b11591ace37580e11002081c35948ad915a018c7b78cc584463d22661c069015a018c0108e1f2175237e27e820e919b01d40f086b090c702b4010816883cb218c0f288c7815a027c0e5486380c636240ac81e580d2018c6a1806302f6231a0e9c2490d7103a631f847a80d3018c07481d303ca218c03488cd00be19f472e82a519f233f4240937302761262034c0b103ca027c431844703a601a4074806300c2017c02a8d891aba34746c384010332120419792ed0c323f4c6ba854d070e1d6c46a88de90c7074c034806310c636246c383931b19218e03481d310c532960318ca39a82351c1c98d42990f0e4c6b3454f99e60e4c676441d9af20e4c6bf41e583a601a4074806303ca153c20e88cc91d31864716441d80be218c286841d1a29218e152886291ab01c412480c10dc1153e0f281d300d2018c6c48d871a7a0e4c2868d8c83cb079427d81d300d203a4031818f0a9e36246c3840107260cbc6c6882711aa237e70f8ce891ab01540108071017e1b8412a8d8502ea233e90e8d2e904f018c6c4805f1a3a120420080b1015e1d6c3cf838709be151c2a68693104e36422a7c1d300c6153c466c2a51a15231e70f8cee8a9f074c2a780e890f3017c690886d87263492431d3611a1d209e30985fe8a9f017c20e82a519f110762408862856710dc9a141e583a601846ae82a51a01074e031806103a607947268f7483cb074c03182b303ca3a14154887883cb02bc03182a523820792159c2b30732074c0318fcf054a3a62159c06300d2074c7e282a51d21074e03681d3072e0e5407480690162027c0318061083a153c9b28f730566237c22342b380c23dcc6628cc3090206642008055086e143441a8f25092203144678827044a2344159867924fe183a2a7c069072a01842a781571cca4dac734454f81d201a41ca841d0a97120441a441d80be3b1c1528e2683a701a41ca839703a60a941cb839500d202c404f806300c24d947b988df0885074e058809f00c23a4c7328e6f088501a6012801703a60dbc23c8371083a152c07480b1013e017c2a18069091a0564220854f19f233f471e8d0e8a9f01841cb8e711cd501a62a5867d004a005c0e9836f08f20dc4074841d080202c404f806100be01542a7839710da110c7158e6b194a328c0cc8481116e209c4688835119e19e403485b70ff20acc965486d8aee01b49a8454f8a9619f424c8017004a074c1b78479083a03a4267805f19f2120443688cd0a9e143a436c8b70162027c22188cf0842343a0e9c54b190e074a19ac0611ace033469c41d381d210742a581d310da12041a6867d066a0e7c3af87f90f2f19e446843358a96074c3cb8334918336ec448c2251b7d1e5e33e936b0f2e10dc2c485431122018411282271c9d22460308e5f044639423cbc7971cfd21b6057805f1c5621b48e08e2290db017c67c8061044a388219ac1d3083a0d34074805f066a120467c886d1c550cd60e980e9083a0d34030833510da39ac9b582251cfd1e5e03082251cd50cd6200805f1a1e33e444883df07ca06646868cd90162027c22380611a02015497686191a26340c9528757264d074e074841d0802152c1cb81d306ca0cd427d84fd208e33f219ac8910a8633fc19a805f19f206641e380af013e01543cb86b9019e09ec68146b98d7210ba448c07100ee33641f18d0c8f2f180c0308d01044238b468141d3883a0e5c2a5867d01d2017c67c8481078e10040e988e9066a19f402f8cf9033202c402a854f19fa) (ReplayFast.packedGroup 6 0xccc0c588e919ce032c12488d106f612043b18cf5074a0b96283849d09e10afe0ac8d47057e4dac6bf42bf831636b41fd807700c2359c09d80e100aa032c12490ab055a0ac44628d988503025c08481d502b201a404f8025002e0a0415f836f06e2123417282c7011233ca172c1e505ca22ec45b8481041d0b9620f8421119623841be857711b90b1e0bd8d46857f4dac04b83e3050204240ea815900c20afc0388cf319be338c67388df105212348b1822119c10afe04b83e3078e0a0408481d502b2079403482bf1a8e34ec66f83f5019e0b1c0cc81911a923cb469442c7807e018469c824900aa425215fc09707c60a0408481d502b204ec03480e103ca02b4030802119f633cc6718ce707ea0924468848119ea47ac412428187be22b204bc10903aa056409d806903ca4dac20e854f1076025c14082bf0162027c22083e1058e100c0bd92ed19ed0b1e058809f08820f840c580e100c201540bd8ce319ce092406582e521550afe09d81590a9e0a0404b80e10a0e123416382bf07c21acc200817b19e91ace359817b19cd1ace070806102f6338c3838cf4857f005c92582be858f062c0308d611af2368c12480cb0902100485642bf816200941e083bf1136209428f88c509620b1c15f86448503025c0708061002e34e469d82490502141c6a4819908021204856929d07c2492a140c0b1015e02b404f844125da0f84412887d118a12bc18e82c70d49025e070805505020cbc3598099012e025420184010dca322464d88771a96321c6a44c9b9b06321c6c04c899b3a366c643c50725d921de05880ad013e008419181c509f605ec0b9816908820f8466e428181c202c404f806100aa35846a08d791b2609240c580cb06461b940e284fb02f60a04220483b83ca042420e854f26d607540ac813b00d20384030805510ee321c1fd83330d6635846a08d791b2609240c580cb10751ace070806100aa1acc69c8d3b1a7e09240cb82b12156387c94e46b381c2018402a818b0d6635dc6ad82b104aa42ac05f8e1f19cd1ace0c5804701c2040405880ad00c2015406586b31abe19f4191824b11a21b9424081c51ad213ec75484928d67032c0c5805504921acc36d4c8780c201546a28d651afa365c0c580cb04920c8c15886e5038a42ac27d840325da36ba43bc87703a923460c580cb215921de17488c48e0f066424080cb049242b22a7c07100ea02bc0118e1f0476339220ec10903ca1074038854e883b0794084820b26d6107412481d502b23294065818b027601a4070805506f61c1c02a8da1065e011c35881d90546355a1bdc6e906f61b62383c1e50212082c9b5841d03aa0564652813b00d20384010839311be1c1c1918d9302e6487469847078492032c0c580550046071438386e50dd601d48f18d7120ca364a2a7ce1f0a9d1b9638387050dd61b5c1bdc37b0249082e0308c871ac10426084820b03ca0e540ea815900c21b947888def1e0623a41138f0c8dcb4dac08481d50dca05641128876915b02c404f8025002e1104246836e90ef088c6f78f048dcb04240f2839503aa05640eec2251e39042610581e5072a01a409d81dd044a21dc70f80b1013e111c1128395021218640bd8e0c8213089401c80e1115a1ba4372817b04464dac0848df4915b02c404f844700aa0894070880123c60ab40bd8619118a382a43bc0af004a005c2468e1f093e0dbc21b817b015e027c111828322c637d224fc17b238238320eec20b03ca0e540348039027622b424684911c3e01a403088770a0e01a407081e500c20154012801706de0f1c1ef8d0d22c605ec64e8c9b1c0638146f983fb0666120441088d10dd21bc433c87630d621d6c3f983a503be0774403849f0ca21f92456ce1f115a02c404f844107be111c0c580e100c24bb430c8d13191205ec6fd4c8980c234346768c889a27100c1fd8f8e9a1b01c403b8e0299db0184126817b1c0d3226062803900c2015436c86e502f604241138df2915b018443bc17b1bfd082e0f28397072a01a40ea815902760184413887704163e0c9b58def1e85218e24e83a484170e5c112820b0446218a105c395072e082c371d36b044a3ec2105c3970072038402a8025002e04242a186e326d60dc437383e3044a3ef403b820a90ef0e541cb887702f637bc70d420b8316031401c80e110021fdc105820706f20dec8514877872e21dc9b58f4290ef0e5c111822510c74dac7a54827872a0e5c031806119123c546f782231e15208e1118f4a8fd309bc03082251e86458c7c142e5855a2312145c4630c890a061f08cec83ab0754034810126b604ec46341d583ca01a400b8023115a0b946c683931b0e075402291651aa107560ea8823115a01a402f8d1d01c20b946c681e507ea0e4c6c38863033212043f48d7510ee1ba441380611aba02bc04f80551a1a458c6a881d90d620ccc6c583e319d2030c856828b05013436056809f03a2330e246883483ab22b41728d8d03ca0e4c6c38827015a027c012801706de0754467c48d0395208e45681e505ca36341c98d8700e2208c67483c71a191fa602f8d1d00c2357412480cf0fd1218e41388ad03ca0b944318d8c90ef209c45681e505ca3634034805f1a3a038441088639b1e142443b4827915a0b946c681e507ea01a402f8d1d01c201846ae8101015e02b404f805502b6)) (q (ReplayFast.packedGroup 6 0x16bc2d985b11819122622684888bf31974329865918fd17de336838c8a97152c5ec85bd17bd152e2e185bf17a5127e2a1842983d2080a20ec45909690de60d49234866f1304844431b8a5200ca084c64f02110b1e19883c907490afe2af9332850307bc831420b8a86014c10141e59e82089466241dd863a473c18b41d5882212bc27a41d38a560ecc2d241198bee02dc2fc40af8c7218fc848808184ba0862034c04d010d017e19783f507a2010c8ed90950da6046c3ab8380808b16e429a40258ca2144c98486728047011401181d503ca01a472e8025072a387c02f80af1a2900960ea80451cba017c01181e5004a020468a40af82f6336a040c02300be33ec70f8cda804b017c0308397015e009475d8def010102be057805f00c223a46f781190446089c75a411980c2017c75682251d5d02be02f80611d7223a41128ebe808b008c0f28069008a02bc286805f00c2046475288e9044a3a9a08cc39500be05ec08c8e1f1ba9046602f80611a06374447482251ba502be02f80231c3e336c02f8023008a143467d8d14808b008c022805f03ca00940578def1a2d02be02f8023008a02bc9b58d1a815f017c03082211a3102061118eb2808b008c0f2805f072e01149b58ec2808b008c02f81e5072e01841128eba804b017c43c8395072e3b52011c1e5004a0e541cb8023008a01843718f82808b075467e808100d2009409f81e5023201a401281e5072a008c05780610a0e01140e98f85044a387c24f41d380d2009409f81e50102152a022c0611e2223a40ee40258046020403480e103aa07940808045027a00940e940b18546151202ac3931b61009633e849708f611640128c951949009605880250a1a141c6a488e9090234ec464887d1a5212846a283bf07c2337c94e805483a719f424c404581020794022811982321262022c08103aa011433e8840808b13ec040881f00460794034810100c60184338883526a2125c240848308f619cc31d863f0ff21fc42ba86bd201616ec34b88430bc217a441f883d0b5e182c306841b072610841058da3008a14246a04023804601a4040813d1055025e22584688047075433e8081092e075433e808100d207940118281012e0d340e9839f0ebe1fe49b641d380d207940ea808100460a0404b8061104e23a40e98cc30a0e120478b82251e41074e03481e503aa02040118281012e19f40e942818502075433e8023010207940348cfd1bde0afc09f82c703a604fc0308509198612047c882231ecd0b1e1a680af004a005c1b9857720661fa44118f42857f075467e867d00460d3404081e5073e1d7c3fc88e70a1236c4240879685030a040ea802301020794034809726a108ae25e844f08d1025e33e80e1020202c404f8061027e34e46a38d0311d2337c69d929d00aa126c2208365012d01560308d39049201c402a84fb0a0e349c0cc840109022354866879f055a0ac426f8d3f0d2621ea08cc54b0231074e41b936d0ff61e9c26385048213403434b4023810207940348025002e042409e802306e220cc9a884210aee20fa022c13d04920b1a011c1d50cfa02040118365092d008e0348109027a02040ea867d1082191c1e388df106e207c066818b03ca0fd41cb834d01c20154012801706e620e4661837d06f2120c23f86730fe61fe43f887fd0f5e1c5c3a581d304560114011831b254e0afc3828255064a071218dc0610d65008e09e80af0046088420e823b066d08ae03080551a9a323c9b581e31a9e092418d41d3903e01540fd853b0b6a08b40e9822a866b088469c4281992a0752107c67d0b11042604088c703ca07540408025072e005c08483710a8634dc0f2839700c234e49b582211a7504261cb80611a72460c1b2936b1a76025e9a082211a6d02060f2806903aa042404b828101020fd420d815900c2083c19a8d391aca237c03b84290d674dac6ad442980c2056469c818b027603840108429215a092c6af8173243a34b2214c06102b234e409d80af015a12046b4841d049609346af91751ad510760c580e100c2015437290ab038a0ab419188c51abd083e04b8025002e083c246836f00d207940ea81090502020420d8e1f07d50b1e066818b07ea038402a86e50a9e1ae2107c1e500d207540848097050202041fa8159027603841638d4500ee1074107842903321204856824926d634ea20ec09703aa056408481e50cfa124c2398c8b191a02c405688cb11c60df4240848308fe19cc46e8d4909ee19a446d42c780d207940ea8109012e0a040408025002e237c465837d0902120c23f88dd0232124c16383c708420dc42bb88e0858f079403481d50212025c140808111be046447186730ffa1d2c3f9873308e6237441480cd03160fd409d80e100aa0b1c20e86b90dca0afc2a7c2770389107608c88e30ce6191c12a824904ae20446488d8311ca157446d42c780d207940ea8109012e0a0404088df105204ec070805504de0afc127825502e60bec44342bf819a062c1fa86e52156071415883248103056415f82c7057e056409d88e901010dee93b850481030184040817b1a710206040817b1a76351494e824907f60dec0c881971a5234fc010921c86f701540bd808100e2038401090ab056234fc90e8824857f056409d80e1016202b40308055057e340c4568cf119be338c1e3807707f6) (q (ReplayFast.packedGroup 6 0x3c743d651018b6227ca87ec35706aa2e2a73fc4531cfd43ee1ab90fa9cff39fc25250fb86aa2e0a87cd1470f5937ce18285bf1be543ae03f9114a1770d5c76150b58cc21f2a50fca1f0b5e16c451050af8cb216fc92d850092a3134c26a89508b3314542cc41ed8d0207b498047498e921842850c6830d02283a84ec5bd1399422628b865f0b7a41b61068552a0c741cc20c88e4875b13ac1d684b69cff39fc2435053882213c2823c4131b020f123c9c7930b2d35ae01884629ad335a46b55037868a0e426a2c6491a89390e1ab8e42a033029427b47498d7a1d22806c653240d3fce05a84409fc716ec2678dae9fbb10642784fbd81f204d27d9c6690d4d3e4613b89a89f1f49fc3084f858f1a129278ec78d1e393a762118e9c8f231e443bf822a9edf13545b947e18f4e1f8220fc423083e2e6a7b3c4cf1e970bfc472460d84ee18327a4c7a9102a1a5a7a1c67f0d02320a7a0c41107813cde1a8905a9e6b16ec3524f2d83d23ab23a7c6af0e9e0d72791c9d70b6627ca790c44f0fa13c7622790129e2f0074018836e9e2318a46e94f0b8a3a498a780cb7d098a2e4a631c68118c53b5e50c85b313b93b264f985af13e93b1e03c807f013a02ac9624ec3889a374a652c4bd19493afe20884131b5d3aee05284f09d73148c0fc4eb5816e447a759c6830d023182757c7fd2419346668c83ec9d5b096c11e4ea990061e348094ea7898a4baa752c33b07813a8e51885b313d13a2e74585b30b5e2792750c05921693a7620f89d09d3728bc2d78a329d3328bc2d989e69d2f16bc4c44e95a67a1a62749cce7060a4cf2748c4d50211318e33f868318c5387e3418e1e9d1f13548474e8b945a16dc4f14e81890a39fe3c48790943f28b42da8a1e9b633fcc7fd83951b61239e26388e69cf3114c2514c3b89a630ea739c66d0a521912738c0d3010d311626c84d3188939be26384c118b139ae3fa908a9ccf18fc31d8e669cd3107c27f4e67842a15d2620c4d9188139962638b5e9cbf193c3288c149cbb1f042cb4e598b6226d2603c4cd098e301a594c4c7099a2ca2604c4c7099a302272bc45900a6013c23d4e538b9635dc8509298984313042638c209ca316ec137861a889311248714e4f8b6240549804e439c864c02726c3551176390e97287b49c7b113c71cc44d187938ae1ab835517111dbe3b783c29c4b16e41ab8dd29c2f101c70b4e2380a60dca710c5cb0cae1a5a70fc44f1ba5386e1ab92429c2f10dc1e14e0d9b8e12046e64e07844236ea701c4d50d2d37fe26487ec9bf70df433987f90f7a15426fac5130ca2405a648c5170b9632426f9d33d19cd37be33682e299e71d2c6794dd58e8e1bcc0a44c8d89aa32326e9c64b2585374621b850e8def1e1437b81489b5f198c3524dad8b764c426d0c65f0c9219d26cdc76f0781360e025808c9b030d1c98d4d7d82ba12d26b4c5b11ad11dbe05b80a50edd35de28b85cb0b2d35c620980b89ad7287c2dc89e29ad316cc4ef476f84f6353a1eec8090ede0f726b2c36f0a892fa626584c7099a2fa26afc4cd17e52c8e2668b229ab707048904d59860a44826a7c4070826186a6a6c4070781166e2d9859a9a9713549744d498682103c1e04d47a23a20726a2c6810a2a16c46a0c1ed0a6d34fe136861a9a731a0428a85b1262134c630986a49a5b101c2234d298cca15d24b0c1c103722582693c65909b241ea692d25509fd34661e2840707dd30ee26a8c3a9a2f06e46814d158382344e1808c0c9a1b0704681c305181933f6329867499f7069c18e4cf78b6a337a679c26f065533b687c867299cf196c182869888db1a0428b865108d93396334851d0ae921e633485748f3f19443cf887899c7170c3ea4171834a05c2670c0d9088d337e3d48cdd8fe619e266dc5130b6a4aea662c7d90c15166e28b859a96e7195c2e1869696d72dcc2e18b6a99873a2c3038e888977113c25d4ca5889e48048368468993b033c88b4c9b8f1a1e8264ad16b065132461be8550991f0c0c57e4c8d8d3649549b34c8b86aa416a644c3890ae9321e3c187fb21c531d62df87d4982f0704606d2192011302e2e1929897bf067405c492d80b242ba2cdc6810b350dee0e0837a91d306ec49648df8c92237a473c1c10301239633186a891c707045bb48e1833a074246fc6810b6214542cd48dd80a6478246dc1ad02711c760c9871c91ab032499d48cd88164aaa465c19920a50c4612883109193032481b44898ca61222463c05b119923160ca9320917716c498148b784be4a5a456c1a325510f6e2db83da846b094411a4813819a204a407c3fb101d202e129880a900f0174403481f83e2207a24fc053093d0b1e1f982c683ab06a40ea489b835247aa443c0d300d121f613090fc8297067c0a5487b83560c8243cc5af25f521de063929c90870c143e948418986495a41fc1a322dd200602c88008fcf02f43f340af8ab602ba41ec26520ad12b60d484ac9077098c80c483987860f0422c833b08f520de0a881cc906b106413380b8906710548c4482b884613fa414c6bf0ced209e0f38216904b097410e482384ba43aa40fc2c104351fa60f3821a8f3f482c33947978c860b8a38bd09d00dd1c1e06a808a8dcb104c13385a10bf513d620c81af0d4613d2371c1e126311ace35986e30b6e16d460546e38d6631d42dc8c168d67) (ReplayFast.packedGroup 6 0x1654455542d807601baa15c21d04320b2c848542981ce0492a13d2b10475509620884af2655508e208932aa843158410c541f867e0dc2a0ed2b120c9506e2ad8644841f150c107541986660fec1c15417806e01baa0ac5b51395504e05080b50885504607c81389d4b101c752540f874212caa06c16926d7006c9b5540b85120be2a04c1a902d1501e0d68136a80b25345fb811d15054dae017837083df07bc1318216a67b03d49b54c0b981609dc99e492789aa07040dd8926a80702bc95b8544a80310141fc84fea7ff10142eb53fd80b2016c15d53fb876a12e29fcc4e309694fde0768134a7eb09ac10e53f3835604da922c4d124894fc61f9842ca57f131c9744c87889a321c2354d418c924afc31386251a814fbe327867f25b14fb631f84b509720d247a046f78dee11c29f5c411077d353e6a785dd0b494fa62ee85a6a7cf0ef425953e589821ea266fc647099a337a837d06f09493d2e3d492e90e8a133c7a58326a78b4f1487146bb8cb61aec3e950b1833a01ec06c90b0a267033c89953e3a122086a9f0c56709e54f7e40f8391206e00c4165821aa7bb0fec199838083ef08fc11d81f70b4946060cc9180a7b7147c2d353d98bb6169a3aec77d0eb94f5e32c86bb0d354f568e8932088af038422b8486a7a716841e0482b898a20aa87ac16121e903ae07580e108d54f4614482b6a79f113424253cd9eea12047bd53cb89964b629e4cd5d0a9a36229e3c28906020ada9e2c7f327871df482d53c181d215129dfd2b104794ef62b992b48623064c188534d899e4d3292dc5b124b516662d885989843132c61053018b624c021edc4c507b54e0e33f9382960b19fc582414b81da052a942c0312509017e02c805ea68b19249a252e380ee4b8a855c05921550c360c6830ca6e301649b8512f873200f403748d5828223541cb90510fee0044002912e912b01cc44a53bb89fe495483b53b980a2416408a53b783724e9a9dac6630d4a09b447253b38e9606e419353b18a0e36ba9d7c6690bea1a9a7c7cf8f0ce54eb613b90249e6f132479b53ab80a20dba9d4c1a122e549b635286a904da49b290dc5e524354e9e260844f020a11ac3808336a74b098494853a389c6143a22ac1c108a94e8626987d2a73f02cc05a85fca73b169c41d8574a73701e403f83eca73301ec03f84b8a72f0ff4250889ea72b04ac17153938c7618f407f4e1f897a387a9c8cb190b962c6a9c7c6410c720b822b8c5710c89242e181890aa71b06bc18e52a9a3f2056a780cf01098613245c14c59988a4aa462c532da65a2dea9c5cf71044636129a8c52326a14e261068b2c989b17e46265107a54e186a3c8c4d5220d12ee3c884baa6e70a34932535d8bbe4dcc30d5353a6a634f49ae8d04873b01b41ce538786fa31429c2c22f02ba0bea582c6850d022c129c1c6830d0a2be29c0c36326ff116c23d53418bb2169a7e5c22f26813f267df8fc90d2a3f2a9adc07f26b525ce182830312e54df618182f8a6f7102c27b5379898614129bbc09d015209ea9bac4f7096d4d9e05b9366a6e7096c13085a6a6db096c11d4ff381423fca9b5c1a502654da6972919ea6cf029413d4131834a03d409853658882186a9b0c1a7201d483661e920d189d4d6e19d8032a6b30cec6a783bea6a300740188d64a69f0384092534d87fa15ba9a5c347077d4d1e17182df035604ca8d9c0a123654d062dd85a6a67f09a410c533b89022252996cb0b06022aa2993c64719bd4c8618183269f6f0ef49184fb182660b726bfcd7f1f620e547db4ccb999634f271ccf41097110e621c8e3918494c6e2a691f0a633353c1e152c98c9e4b2487152ab8cda4b14322529da53a4aaa988d2cb0c894c261818a3aa607236c0ad52a184824b4c9185219a542486297dcb3f06062baa976c2e325d703e432252e58146028418e52d38b56177c11d52cb851e0a4401952c585264b1289cc04d22714a9e05180a50c0111b6323846ca5434a9c95052c5852a00ca961c40b0881346e6bd84811a354ad61358218a5572af41848a5ea553135461e52a7844e08846ae52a5899e0422951c64305bd290618183051481257e57b9005152d254e18182f692430c04490495192a2256426c895292af257c2688956a5433dac9a58d74955f19bc3224a53955e0c24529529d860a0c0c525529b95162bb48028b40a52f2b8426c8ae2a5131cac40b527f81e203cc32251e18c9e478293ec1a309ed47e60d0831c85db0bb416f471d83c21c72693c4bf1a4d32fe65f924c989b19446264ed588be0f021d5c3eb23f20eac3884ed3889e12f47c24d219daa34841cb8ed2a4ef145497f526b8c9e19545534023804621527a9cf451eae16547a9526386720e3292dc5150b2d48666a88f3f044a3d1a906c3a317ed482e1828324a40f113c2268b42a3df192467b51ed869a00928bac35722e93e167c28802a1bb196486e8696a3c3196432d8a8ca39f474434c4d47860a351c67350e18cb2136422990e10d2d46ce05284f8a34b469425e84bf17e5469661284c9180145d61aa8b8ca2df0d5c1aa8b808873113c2298c1c886710e421980b89d53191c67e45278d0212fc754431b8a4e0c6a8b5ce73006545961af847aa2c700c410150dda1ba121a79ac4cf1e694526029847aa28f014c8c2511f8742128a88ec13b05e144562d88a2e9e3b))))) (q (q (q (ReplayFast.packedGroup 6 0x15841138dc71b9e36fc20194a90d9250b41cb9371a382372a105ccd9018a370c05a820b1b72089c6df8dc129ae373c9b88dc70ace4f7aa6bc0a1235d4dc60c3825908064dc42408dcd035236d4938807321554dc69b8892d00ea53560068dbd070e151c95c420b99b2031405981e726624ab46e385470ac2373c20191f104163712a69c2ad042d53466e580db044e36faa24c5a72891533e0d58138a92b52546de54cd849609646df8dcf01b6103489254cb8276048c0c581591b6d532610b802d0269531e06b9140a98b0fcc19883a6a987007410c4e078a8e53046e582631b7a09746df826b1b9e016412280b701464abca54879d0eae52942ea85d70c0616546e485671b8e0e1c1978e070885529605b80b30d261a54a528dcca983098c6de807504ba36fc1358dcf00b2091405b80b3019e0fe430386e10db21d0437c85d10baa165434986951b92373427c849d095e36d493894bf85e6059a766c19700b20ac400586db219a1c340078210801700240058ecca63f0844376931e993b181c64e54bd86461b7c39f82ad0592457c6d98db5028242ac06f8168a977062c0c68db305aa370aa5cc0f725d552de1f983f5296b37243e18dc6a05f0fdc81754b3835e1a8c2d084b909f152c66e090a71b7152be1cb85071b9552b60c6824b0dad52ae0b48db4a95301d412886daa94f054c6e054a58a0e13daa51c2251b7552861a29026a93f088c6e082c91b75499e88d9266a93b37041648db28ec3089c66c43dda26636ec0f380cf0ec21dc43e687570f3a100c02e839708620f742a392b9255a36f413492af1b86065c6d9821b29370b246e043dd872e100c3f79119070a0f746e484d706423732392c253046e1c942e8549988225122a4bc12d05c152560f794938586370290ec2ad1b7a49746da5133844a3362752c3df1d49381e1ef8dc490f703d490e432187ea0c843e687610eae1dc41c19133065a0cbc1e38e071b890c861268607019e0fd42e885d50b161a4c19083830eae1dd421884fb03aa36d40c981911b8621ec6d94321830e0cb438884af1b6a064c0c88dc3064236ca703d423095e36d446e8193032236e46e18db31c0e0b540988dc087bb0cbc6e2800d065a093430380cf07ea017437086df222e1de43a08723078e10c41ee85d10a8e15346dd88dd1b72076ca48d2b91b794cb61138db887bb1314199832f192e32642d983dc8263061c0988db7029e04da098c1891b6a054c09852cfa2b636da719c55d259d323e05c921b238a102c30d4b018b7227a2551c5b911f12a7e6ec8e3294b7323c5b34a4794b62c041808aa2948b2a7c5b4830115fd25ce4b98a5906122ad24b9c3050606291249bca5b060a291a490c92112ea263c18489be924325cc4c68301134d245e4858921126d242e4858916a53b4a749964e9fa9223a7c1e78dcaa9230f441e48dc8a91f105c9de857300620e42a46c0e1215538fe03a8e3ea917139c8e250f7817a43daa44c3c927e216543b98763074d4fc61e493f0a90f0f846a4527584a649d2486c0110701242e485890ca457113c91584a2a90b195c8e7548384ba09ea984c30526112d065458aed06022d02a40caf1151e0c045a450e182c24382a3fc4cb138551362dc89c0a6eb11a43c087b30089291e1818a46a0d712442774bed803a00c41b948d9899613345f648b186065132293c5b30a4d220e45883031105230e1749238917340248359004916b22e496884cb099a131c45a92db118522e626384c111724b6c46c52df86ca4e6a3c9c3a30b661e4c2514edd8156029c03f807b26e938fe12890aa9a73192469c4e2fa5be38ba6f2cde51dba05e471f4de78156029c968848b09e137860bc8de68d6b378435a437b898e0deaa3ec0a9014e0c5aa3dc07f00f612daa3cc0a9014e0c72a3bc7c323920faaa3ac36501d248daa39c6810b6613343d44ae5898e132c5725471805e117ca04c4b9281212ca59bc4c7166d51be26084cb15c52bce26084c715e551b626384c1169551ae03e807f233151a634085af25b1473e18191cf26411f7632387dca8cf4ae405785a6a8cb131c3d4546386ae4c02a30c3a124b5517e257903ea8bb0f8406a84070885516e28992ba92d3032489749578b6207b24a8c95112ae25a2a2cc66d05cd515e32d867f0612430aa2ac5250b4d41b632f906ca8a71494a28c5e90b4d513e0d784f0a89b1a14812544b862a04caa24c34709560f12a23c2df05c606ac9768132a88b12e41bc84b2a487490c91254438c8a15d4167d091059d51062dd860aa30f00748c342cf84d20b3c10b543f809202329d2c419274950f62f48daea8770c2432a93d1258e438a3aec419082247da1cdc39b0eba08aa9e8c20d27a150e602b805900ba348aa1bc057018e091c04d533786620e9c99b835ca86b012c92550f9897a113c28a8357008a0e8c87c5015a02a22ea9a0c30925ab0a2417b4ee188a64b526edc525268137666ec8ee11bb503ce07780f3096950ce21b83e6a54717648fb4dd982f6376a5b8c17b02e6376255bc63b2545296e5b88ab70612296aa18c1190bf61064354542f8cbe08349e34ee588120e3a361d00506021b0a720d1d125f137b632584cb0f51377e6ef817902e637b26efcddf02f63b926f4cde91b7538c671b81751c8d37a671881751c81376e6f481731bb53b860bc8ee09157) (ReplayFast.packedGroup 6 0x16c03980f901ee0b4c04d876707ea0fcc6e38dc90ad21f0a3b3c02f01ee03e404a80f51b6a064c03982d30ae236ec02d87210136009c010806b0ece37346e591370e791f3e2fd85ff0b3a1a7432247678802371c2b493328e430084013806b0176203405c840d1b95025607a8db5032615c46dd82d30042009c016806b1b9e1c8405d880d0172372c204840b080e371c6e68dc90a9a1a5425080950f9e1d9c9ff880f0ebb162c11e8dbc812b20346e5840b1b9a101c6e484a1012a1e6c26e84fb037e20dc6db47219b9e1d7407a8db500e60b4c0c985711b76016c82a86df0f3a00bc8df8dcd0e4215341c68dc68e431a5416993ff0b161c828dfd055005e46fc6e38dc12936054ca03549b8ae236ec2a6805b01ea36d403982d303261b7c35b82ad0dc608446de81d9226636e49458dbea0ab100c1ff94b48ebb373c2b88dbb00b603d4017806b29b219a433681370e4241542c585471b9e36d40c9807305a61b7c04d879d0df61c242eb86951b9a1d7409d819301be0084013806b017213e427b849d09f607240b38db706060712390c0f51b6a064c2b88dbb00b601cc16980df005e00b411e8dbd03c20bcc39082390b2a372466c949b01361bec11281671b7e12749b383c4a9b3373c07a8db5032615c46dd805b01f203dc01686450a4a08f46de81e105e61c8411a549b805e41561fc84031b96409c6e3472180e60b4c06f8721217e1bec36c816708060ffc24e8dc720aa37222b8d49b0ae1532601682188ae300b410b42d3a99209140168217299215c46e7825905a5535e1cb8cd88ae35324122802d284115ae2b58570a99336ec12a8dc3049e36f401690648d3f1a7c2cf86448263066c09882c51b855246018838ca05f063c8174e678526399c739531f84ae12042a6931ea91f0fe420183ff1b96371c6e4807f0ffd43266df826b0ac242e6956932c8023065c02c880d0282432496786c50d921d5437381230012004485c8dcf291e371c1fa87ef2952151ca4852cf901a44bc6e2911b00de0e5c6e38567071943260cb8059101a000c00380050076048c6dc86f10dd64adc3ad85470fde371c2b98dcf21730fe412c86da90fb370c0cb8db3031a4b3a39ed1331b7d1c5e0a890c8841f0e4c85c412f8d6e1b8a035ccd900d604bc6e5820f1b8e02d41cc94c880d704bc6e5806b07e63724107904b1b8d01ae66c887d1b6e04bc6e5880d00d636ec39e8073000600246da81a5034e36cc6e181410e2e478a85ec77908551cf61078dc70e7a373c2af806b1b7608946df8dc10c2a42f239ec12f1b9620341078dc700d636ec02d8187016a1cf412b86db0d9244bca64d1891b8921f60978dcb101a01ac6dd8187033e06740d08cd91b6636d49388dc300e6095415890ab044a1cf46df887d1b9d20360648cd8841f01ac6dd880d1b6606ac6e18255030e06946da8073025e372c0cf8db7019a06b46e6805b19b20e5c817860307ea1b6c3ab820f0a9a53246e7420f8706088c1978db91b82083c6e254c9825e372c4068db3033e36dc06681a51b6a01cc0c3806b1b76016c0d58dc304aa06b46e68cd9072e40bc30180b50166151c2ff88e50b0d52de1c991a2901b04bc6e583f500d636ec0c3880d1b6e0334a5b84811b9a06bc0d48dc31b6a49c412a82b100e642ac0a08cd8a96f04bc6e5880d1b6e0fd4066949f91aa3362406c12f1b960fd40358dbb033a068c0d08cd91b6a37346e180c909022032a4ac401292a371a097c12f19b1525620283fd277b373c6e4937f86820afa097c06b1b7602cc112812ea6e333346e45033818e3362169d4931b85082e2b3821880d701ac66c820b1b6602cc39e8dcf1b8240cc1648826841702cc9b882ad19b201ac39e814100da373c6db9033033a068c0f392ad24e237349de85471b8e460424084010de21d6c1c2412fa38236fa093c4031b9d01ae0c380b319b201ac95692b9043a36e48198dbd055a089ca4f8dcf00ea094c6df8db31b820b0c8e0820b1b9636dca5b80c9033a49c4855406b99b2015c0c380b30a8e15842b385651b9e371c201806b1b6606ac0d2819f1b8636d46db825900e603148f886d91b8a42fc093821703de075c11a8dbc824f02b40538215293e0b4c09792671b7101ae2b08dcf0ace371c2018cd926e201ac6e681af0346049a9b8ccd9014202cc10b81e71b72089c13d8dbe824f082c6db406b9b8e12046e78547030e0ab409386f10eb64f7c1c3806b001a0044855825904a652546e150339b72089ca6b8dbe8e7b40cc39e8db6a06704ec05981411b6637048198dbb05925322819c0b5027653640a08db31b8219f4062818700ae06ac6e18259034a36d4039809b0f361b7c3ce81ad1b9a1a5481993ff0b1637346da8187016a126424b84fb083a13742508dc9078a0cec9bf51d7868611ea819c5470a9a0e3c6e3473da9b2015c059819f033a068c0d08db31b6a37346e1873d1b7640cc8eb80c701924dc46df51d784b21a540398187016a1b844068741090217548eb8dc6a9b3100c1ff8dc72096372239ec1411b6e0164033873ca7bf12041c2473d8342370c12c81a31b9a1a54202819d1b6a01cc0c380b301361b8439e8741206617542a3821d25720ab41888dbca06702d405080b30c0640cc6df860722a6372a105ccd9018a370c0c380b300ae082c156882703de08746dc8dbd0ace)) (q (ReplayFast.packedGroup 6 0x1bc43ad86eb001636ec0cc8481010236d407d805905a600b486694a9001a36f41c382630a8e076410f8dcf05c219ac34a88d6845b1bec6e380df00ce36cc04791810de21d6c375800b1b760664240805905a608b486694a929a908b60408db501fa40cc6df825d2856151c04a408f801636ec2b88dbf20660ab40338db303321bec6e38481005a086c70382168017019c6d9800b0562023c6e1400ba26636fc37d8dc705ca373c2a686ed00ce36cc0cc848105a6037c04a800b2199023e0478db7226636fc37d8dc705ca373c2a686ed099e02046da80671b660b4c06f806b055a370492e831f1b7a36bc03a822d018a3362116c19909024474856408fa26636fc37d8dc705ca373c2a686ed00ce36cc0cc848105a601ac116808f00163b341568310845b44cc6df86fb1b8e0b946e7854d0dda019c6d9806b061a08b404a46ed8df6371c0338db301be096c12f8dbd1b860ac43769180861b1bec6e391331b7e019c6d9819909020b4c06f806b23aa42b2172d1331b7e019c6d981990df6371c24082d301be01ac130872103b24334116c2ad0f9d0766016807500ee4dc46de416784ce3332040c0811b761cf40b38dcf010236ec0338db3032201cc37d8dc705a6037c010802700d6098439081d90172035c06d8cd91b6e372c0a083f5267642ac6e682ad0ecd07660b38dcf00ce36cc0c880730df6371c02c82d307e2104c20c840d0dc237246e68dcb0eb60ccc24094d70701059e0408dbb0e7a076405b86fb1b8e02046dd80671b66064406f806b04b6097c6de8dc303c20bcc158931f101608b46e6870b101a1be46e582e502cd076637d8dc7010236ec2a680671b6601ac0ec830d012a1f3e1588311862e370a186c0671b6602046dd822d0562370c0ec8836845b1bec6e3840300ce36cc0c882d300e60164370875b0dbe1adc0408dbb0a9a037c85581e38422004c1c1806d19b1076637d8dc7080602046dd854d00ce05746d9819100e6016416980df192e3264156829501fe112c04a86df0dc242ac86686b70eb6120c8998211002607640f183830e2601b411640958df6371c0338db301be0084013806b0176203405c8dcb0816101c6e688cb1b9102060168311012a40cc0408dbe812b0c443e7802d118a098c134825d1b7a370c6df80950619231618894c89183102c45bc50709e11f3e37d8dc70042009c035840308020fd46e78dcd1b9609ac89b90c919b10c46016831104d2524c10b471d8d4646ca188c311101a40cc6e58dbf04ba4702188c5471b86156c2b0871d0df6371c6e7840300ce05749c98db3032201cc16980df005e006c0108027005a42ac09d83111b7e439c14a92ab05c2401c8c1431180ce36cc2a38dc30ac2373c2ad871d00b21bec6e3840303220b4c03986df0e7e0c44016830d047636f2186c6fb1b8e019c6d980730322037c16990cd09023734855813b00b20bcc186914d1b6d0c460c88263298236f46e594a506211c7637d8dc71b9e100c0338db3032201cc02c82d301be00bc016806b055a15c46df9033042e07bc36c86df016e36f437c879d05e6059c24e85a7078a37242ca88c50bae47646e646fb80ce36cc37d871d1b760ac46e18cd9055a01ac3e78316906f01ac18b47cf84be224238ec5670e391d9e15891791b851d760338db30042009c03591a701b6370c89282b11b751c76017838c8df700bc1c686fb082a37340338db307e206642048dcb101a037c169840f1b9201dc855813b00b21b7c35b854719b237042b3867d1b76125c371822308ba36f46dc849f08f51bee01783888ddb1bb4371457184ba00b4a694095855a086a033c09500ce373c1308dbf04d615a68998dba80cf15a404a80f51b6a01cc07c80f705a615c46df825d0df6019c38e904f1b8d1c766dd805b08061b64406814fa526372a033c6fb012a15c46df825d1b76016c07a8db504be370c12d8dbd05e615a403982d320aa1b6438e8dc70a9a370466c80c500ce36dc0a7891c8e3b025405b802f07211bee07a8db5012a15c46df825f1b86096c6de82f304ba36ec0f08569016e0b4c06f802f217e1be411c81670b16165424e83c51b9115c68998dbb005a03dc07c8dc10592086c2b2941a8ad3025405b80f51b6a00840138189032636dc6e188b704d2230466c4095812a370c2b88dbb226637048bd8dbe846b44142e840958ae236ec02d80f51b6a01cc16980df005a064c04a87210ad21bec11a83f1082e106420986e11b8e37346e4876b0942231419982f30eba0ea211ac09501f203dc7198027004201ac05c85690df6025439080f51b6a064c2b88dbb01f203dc06f802f005a1d9c3e782351b9220dc11e87111b7a1274a5f4235805e02543e793331b8e1c8407a8db500e60b4c0c985711b76016c07b80f9004e008403580b90ece1b843b586df0e4600b4199871d047a36f40f082348e3b016c035858b075212748df86450b3e1c728dfc69d09f11f3e04a872101ea36d403982d3032615c46dd805b005e03dc07c8027004201ac05c87670dc21dac2b486fb01be00b46e691bf1b92128446282f31b7a08f42c583a906661f3a8dfcdb5106e12d41e2483780b6162c2d0871d8e3a36f23b3c7671b9a10043e7d3331b8d1d9e03593331b8e0fd46e5876707f637223b3c7cf087610f47a085db09ed15a604a872101ea36d40c985711b76) (q (ReplayFast.packedGroup 6 0xfec1998227002636e46e08dcf255a429c41382c905820b2c12685470ab6370c6d98645032e1b6c3ab8383100e0e546e68dc5295e19f445240af806a372c030806b081202e40158567239100d60318cd900d600d46e383f5015e151c2b085650ab6373c1268607044e36e46e083dd214e209c16485d50ba2370c1608db30b161a5432281971b9a23246e48411095643aa057c06321723362031cdbf015e018c6dd825d006b159c01a4063861e372c6df80af00c601ac098814f07f20fcc6e78dc904c201fc05c414f9b7e053c8d78dce829f36fc0a7825b1b7a093c1878dcb101a336402b831100ea1b6c38686e3055a04c46e080af00c6002c03582351b9201fc05c825f1b860ac471a8db2846b36fc0a7825b1b7a093c1878dcb101a336402b831100ea1b6c38686e30dbe1c8c370874103c208d42ca825f0bae08e41848dc28623370418f8dbe8263096c6de824f19b237041878dcb101a36fc057814f00ae02dc1f88415081e105c6e68dc91b9e08d409881991b6508d62ca80750dc21d0411a425b84b636fa187d2931b7d04a61ef8442815f4a4c9b38dc7029e33640358dcb101a0e5c1fa830f1b9244643ab8775015e36f403e91251b760c44301842d2506127c1118db8815f08bc1878dc91b8e33646e5839726ce01ac2b88dbb015e04a489285ad1156373a2b8c14f19b2093c4648dc1063f467c43e431180d638b4893430fa6ce01ac03f91251b7633646e08223054636e2186c1d91b6d0b4e3ce85d4829f053c169825b84b609ea169c80d235e373c1698dbb0a9a371c2a387c31b9233646de82e51b8a4d9c27942e58b2a106c1ff803d07323a7c1989337291214c48c942d38a8e01ac12e93672615082e84882188413093436d406787ea0e4c8b84035a922082a008cdc1006a36fc12e825100ea0824a5d80c5055a018403582c9002236cc6e58067125a38fc938807b22861ffc706406781b6097403583f1291e44940338dce806b094403a820929760314156806100ae002c03582271b8236e4a5e81e707e20b4c01a806f05ca3714029830c806b0fc4030800b006a00f46e2830da6b64f846e483fb1b8d0b4e19182d285cb0e54a4a8dc71b9a159c92f42d3801601ac362873b22be52aa104c1412939078e41280d71b6e036c6e581d99b82004615682c905860b2c1608db30022370a0eac2c3062d04be28f85448103054c099401399b20204009412984d61584985412181b2184c2069152811f0ce415f408184c24702032c18f253d008666c802100ca22046df402180ce01ac0108261226d019e0058029003200ac03f8dc907f6371c2af933480cb0184a51402199b2004e6df8225219236ea005c02f0df6371c0408db501f603f400583f1080610041fd83f51b9e37346e48dcb095e0f142ce86450d3a141c0ea400b80163734032808f002602046da86fb1b8e019c6d98021062236fc8a18dcb0242527c6db412180ca002c6e68021062236fc01393672521019600982e51b761bec6e380671b660b4c09080651b9e153476681d91b85048605b801305ca36ec0058dcd0df6371c0338db301be024440690331b9636fc3ae826104b604a46e78dbd0dde1534097406580260b946dd80671b660b4c06f826d04ce370c6de8197056244c2009c2e51b76002c6e686fb1b8e01ac009880d2066023c6e58dbf016e141c3ae826104b613c46e78dbd0a9a1b8c743830c80271bec6e380671b660b946dd800b1b9a02046da80df0042009c009818b032e04846db8dc30a1208b466c80951b9e37242a6833300ca44d46e582250fde36fc3ac929120a20734a658dc080cb142405188e080270b946dd80651b86004c0ecc25f0e79004e00982ad00ca20dc6e140138df6371c0338db300b20b4c06f801280cb1bec6e380671b660b946dd805905a6037c1588013861e004c6e781d90db242ac0f1837f05ca36ec0338db300b2037c10486b100ca33620f1c0671b660b4c06f90ab00b21b6c386875705ca36ec37d81e31b8d004e18782e51b76002c6e680811b6a1bec6e380671b66016416980210a9a0c7c36d87570e1a44cc1088dbf0026450c1c194d71b950c7e37d8dc705ca36ec2a685bb001637340408db5005e0084013806b00ea01dc4358dbd1b92104425783c5017246cc2d18878861f0c3c6df831185ca15a2187c2e51b761bec6e380671b660164169826104b6373c6de854d00ea427c37142e5801637340338db300b20b4c03582e5016e098c134825d04d636f46e18dbf1b9e01d40cb90330dc21dac186830f1b6e1424278430f85ca002c6e682631b7a09ac6e7807505a609746df903300ce36cc02c82691b86065c370876b061a1b5c38286df0e7e1b6c37580b701be01ac191830f0fee3362187c19709e213e427d8693038a0474187430d810236d437d8dc7093a12bc4078dc885cb02046da80fd005e006c0108027005a085c10c855b255508b620c86a311590256208945e811f0084013806b0176203405c840b1b95002e016800b1b76023c13494d3001636ec047826900ce36cc0cc86fb1b8e12040408db501fa03ec16980df005a4604378875b012a433403a8077001a36f46e483870a8e0a0410f85a305ae191204ac02d0129023e0058dbb005a370c047822d206636fc12e8095812a151c10c422d9b8608b437d8dc701be019c6d9808f2302) (ReplayFast.packedGroup 6 0xf764e786030d1a151c32589c30c8e274c1ee87bba4424ed490143dd939e180c32389d3192a215442c86491396192c4e185d713821a2c30f84e3139210fc74e83dd0fb61eec836897705d6331a346cc9510aa216432489cb0c8e274c32589c30bae270434686210c3e36bc2678793138e138c4e4843f1d3a335264ac6491396191c4e9857d0af242744e84c29939e215442c86491396192c4e185d713821a2c310861f18521f1e4e383a30b2e1f1c3ca8c95202530a64e7885510b219244e5864713a6192c4e185d70d16187c61484b90f460e8472e4c9582c22642614c459083a12e42678f412702044424588f7211e27222ebc5d70226043491182a9246d29560b0940a925b130c3258685192a3d9c974491da0f20ada48cc9d5139625dc18285791816273248bc2ff0d591f9634282890fc9242e1fa842c91af053c31f93fa91ab0c0c34d48cba1fa2e6c1a98bf09193131473448c587ea235231bc5130cba18da455c459076a511423d41318a3e053c09792fd03d2012c09848a58ac24fd2448c66909ce17cc352488182d205bc0d484b290fb00dc02080431aa521ae1a28388906f00740168114904b09a48d4480f8146474a406c0512339201e068808a8fff01348ce47f78d0a1ea23e7c6690d511d9e8b986a88ec306ac93c475d86020c24590473f880e0efa39ec3fd24f51cee0d0926903a11c8604e80a703a11c2e3f5862d0a691bee146937322d51be6024924a8ddb012404445df868a0e322ebc36528ea11ec0ff8201200d1756230845f204515ce5208a548ae300c411d824104ce074a2b4c6690cc61612296c3b5236113ce296814e893f35d47d283991f3d0cd624f83351a76088c7864335844e0cd224fcf051a6e08947814417805a006c101440f8d0a4b621eec4230c150ebe2ed86a686cf0c04190c1b918190c7e2ef91a0808b0d5c022431186ce11ea187c62d202d0c3614682e9021e0aaa172c1b922ed0b060dc931684c7132c13142bd8ca627ea14cc1b1262d098e082922884b728cc50e842313cd018603f806104d635c211ec07f08224a3a11ccecb1d1204fc6c642358352414a109c1cd09ed083e31d864305c1082695a85a683e302cc10c41e3a462507c2d2412380c2048a0ecc44d06ae132423441d5835e13da0a7c3b50b5504c604380a301aa417c11e41278996131c61440af87ce027e86283ec8133192c76940818c8218e416f406b87ee066c36b403584da4a52010c0cb041100464858917060a0c2448c400f819a46f2005c04d26b500261d791f6800f0f8c8fd4005800a001c6dd824904ae36fc6e7861504f9001e0048db7000a0264008809d19b201ac0038dc3049653346df8dcb03b2027a004c01101ae36fc002824b1b8609246dd876129610016002800b1b8e00246dd800f07f20fcc9de400f802233646e580db112100260088cd9001236e4a68800b1b8e0fdc1fc8dcd1b9e15cc92f400b87ea100c2008dcb1b9e00846e6400983ce00440518219266215840938dc6800b00146dd800b000f0044051806b03aa3702002c00b006a36cc00880bb014a336402b8225044636fc6dc80db01ae372c6db81410316002436b86db0d8a1d5c89780811b8a001c00290ab041a1fbc0074009806a36cc00880d71b6e062c66c814100ea01cc90e80088103004405d80a519b244bc0378dc5072e003e8c48dc6801700d46d980110176029466c80571b86065c0408dbf01b6035c6e58db70282002c6dd82b10446003c6dc400b810236fc0058dc3013f336484c8db9007600440f180351b66035c6db814101b6372c0cb80bb00ae439c0f781f11b7a1594a5486c9259d02060058cd9044e08940408db903ce36ea040c0110146336411282171b75002e6e18081001636ea04ac5090129002e04f80731b6a002c0358168813f0ab401a8db3032e004405d80a319b2015c36d87570dd604c4057809f1b7e37141138db926624ab46e3854700cd04c601a8db300223364005806b057a36dc86794aa813f3364008809f013a002c0578dbf1b820b04165932d0247079c93340af8022336406b830c81030ab401a8db31b86065c00880bb014a336402b8081044608946dc8dbf01b6372c007c0090dae1b6c85586c50e1a0014007912f00de08446e283970a8e13cc6e340098022036c6e580351b6602ec66c8075001236f4091849f20a23714365912e810300d46d9801119b205046db80d71121018e2a18582806b002c03594a70265004e0a881328023018c2b480632066336402b800b00c2004c054824504d6098c1348dcf1b7a370c03a80111b960fe430380811b8e0e5c1138db903ce0f7405785470aca17542e886950b2a37046e68dc9006a0c841078dc4815f018c009826b002209bc6e0867d0c36161a040c0111b96004c1318dbd04d6373c05b8063206633649f085671b8a1f0c1728dc8802300448948dc680233364040806300221fa4996401199b2004c1318dbd04d2370c0088db71b8219f4286815909310206009826b1b9e098c6de807504d2370c12280b7015201840318565042602bc6e481311b8a0cbc04041318252376c75240af9b9e36f403a83330103151c201903319b2015c005806b044e36e46e080351b8a0e541c1875701021b6c0cb8db2806b0a64933401380c2018c8198cd900ae01ac01a8dcb2166372403b80af1b8e)))) (q (q (ReplayFast.packedGroup 6 0x5cc77f4eaf82d200b407e82251ef2080c10b8f0b043102b68f28eaf015a39a4965481d80ea091c36d40db81b6111a3edc81d0fb5454e0dc91cea2870fac03483e6a26f288c2dc89e6a22b445451151358c2a4f6a899c5b7100544c628992fea25f19ac896c4e30d5144ae2679020a2530ed48fb512790d615d2892c7c128c1247648e8326a23b07040b08730a20b19242da87f6a1fb0c0499c942e9dc74154771942ea1d719244ab47d18e661e3c17c86350fa143a60d4816c8e630c04398905494b329642dc8a508c23108c30850d9a6122b4a790c4cf08a9326e7908c9b08a9427e061909ea1a3093484a4d3f863a097c69f50cf89822aca2f6c5ed23ed43362658161089e41be837940aa193083c1348796a173014c896509f87960fcc84a4d5b898e356a84ecae5099a0c4484cc4c715ad423e2638afaa10302fc042507f83824be282ac3012815414e0e09320a067402c94c50178c820612297d1e50a5e05a259bc4cb166d404e2c782369e6b2cec2e58b3c9e1b07048e74f058a8a04bc9f64f038d5209560d3876684a309541288f68926725940e0893291c7238c6374ee1a62a12ca522c1a723c925ce4b98a449da718f432193be9d9b03dca674eaf81f605ba74fc3090fa53a0632a864f151d2aa68f08661155139762298e811cb9320e2dc8c82990303646404e9d88024f7a743c3ff24e9380e32c8e029ce712f49154e69876251c272ec4bf1dc1390e03a9436913f0fec44f4e41879253123b0c3f5296d0b5616a87608e2f067c38b4013833e004a71fc0bd282d38d612f91f8989b19c46264e2d80564a126acc67f1ab133f63258cfc9c37192c973405f8726017a706c29525d9381e2d88e429b9f191c7574dcd8cca3222626c64f18990a4e1498e729b970ce48eb4bbb97422eec26a8bae9b93412c8dd83ea9b8f03448fd4235895e08d26e2c04f20fd370e0c894289b83013419d83e306e104a620381289b7f069c9394dbd895e1c42121c2670b42090a3cbc63b0f2d36ee0cd869525c1047e08f8fce9b7309a410e44c5898a0d5c9214db7a64243a48714db58c6a0be26d9cf1125b135c61ee82fc9a7713549dd4d378602327a68dc66106fa144c10685548e9f1ea421387a3259a3cd427f451b8a26146c3a74cd98612338a666c65f27a11bde08286f6998f1354184907a89d713ac8e242138346084a654c1c11231328610a81f8993f0a2483a4c998c9648a264bc659060643c48e89076992b13040b08f849907132470d42638c96098a640c40d006931f6144918c98cb132c082882924ad30a60dc867721d24c8248cce411085239e22c8e572309215e2718dae8a6f1ebc3be85370d1e495a42ac36d06e601341f5485382c2319240ec81d18fa172c640481d8b7e170c63d47db98fe32142de8c828f930ec41b083ec8f8f16c44dc46c1817213ac346d18f096d18de2f491f68baf19ac16f944b05c5165e324864b172914162d585a504ce17fa1eec07521a10ca628690d882bf165c4e185d707ba199c175828d0afa272c2bd89a913222734406815f0c7e0614076814d23d223dc87f81b9096a4e9c4e3418585c20b8c134820a82bf144ca3f86670c06270c080885310ae49fc322844b08d61e043c2877d0f661ef43a587030f4601144e0863711ee12440a689c513920b84171865d0382239c17f82050aa650040c2850502be0ca40618271222d18de09d811500920fbc21b849487bb27142eb859712ee19844e1844d13220a2434283dd13520c042be857b1396273431b86c127a11a2e7878eb702823572304c27d2101175e4e88597020227144d485d7138651fc0dc92570f0a09dc89545d78b2e270c47b810b021e51fc4c8868511ee27444d489c5089a04041ee885910aa12440a6846b245227243c2877d282a16dc0e087030f46488c2bc854513820614282845504fa0d8487b8609071a346a2cbc48b0b2d0cde0b081b906020cdc907940a8b2f165c4e5811111ee04041ee89c90376131c23a89c513221a142eb89c70d161c0c0c0815d083a133c97485b10b72273c9fd89c08d17131c1ee87ab0d22423c2d885b9099e273c91789c08baf0cdc92892448b2f0434089885910aa14c491185450afa0d8c23b89d1259619143318667123226a21eec68b0c92272c1ee864b1386191c4e9885910aa165c097836306d64b2c33e82aa8b2f192c4e185970c8e274c15191e9091e122c47b81cf26a5165e32489cb07ba147c32589c30c8e274c311885910aa1a2c9c089c50bae080414e81ff2046401c07f8645022e198c333848b13aa24842cb89768baf1a2c4d4864913960f7442a88590c8e274c32589c30bae15f409789d125ee09f413b8ca1193e05e4654468b8c92272c1ee864b13860aa430fc479025d165e9eb89c887bb215442c86491396192c4e185d713821a2c310861f139e32543e389cf192a192c4e1864713a61164614815d07ba0e84910859713221a343e482ff12ee199c175828d23d20b823e4c68d060226a2346c4cf192a215442c86491396192c4e185d71382188c30e82f90e72207434b89d50d1a138c35189c9087e3a7466445978c92272c323857d13a50f7632489cb0c8e274c1ee857d13a10f764e78c950c92272c32389d30c96270c22c8c2902ba165c4ea83dd0af227322cbc68b0c3e32542cb87c90e72188c4c8937d1351) (q (ReplayFast.packedGroup 6 0x270a212c5bb1a710f368d78e6b0fd50d66816869f28850bd625f835902c6165c8d78b95179e2c5c22783cd179616cc1d185272042133c9838bc90ca2145c17a859a879b2f3c22784bf0bb60f345e4930725461cbc26783a105fe128c9899204879b12fc32884250bb6113c25f908b0fe61ccc3be878f04560f3425184cf0d4a18e433593d9112629b2212d1af0ce90d665648ac515820b3e1ab85b91c3d07b6146869f0c89058e16786b302c607b45c08abf161a2e2c2cb91af16fa113c1ac841f899e32521accb7d097a46bc3f686bd1b5e09e62dd860c8463041449c41ed859e165c11881ed172245bc4ab8bb483db08c40b1859704f207b45cd81ed074612fc8d791331a721e342dd8daf099e39e45c7434f883e2e4a13cc4bf04620b3c3598b991c5608ce22791af1ba508c616781630462165c8da8b9484632b345648ac1158a07b61ab83a321f23f8c1bb4163859e1acc0b18b81171a2df40b2d1af097a4c9a0b1c2cf0d66165c8d790ed17222b044508b99173622745ca8b9d07461e7c5cb8669161e0e8c25f913303da237c69c878d21960d3c1ac8233046216ec2e0827902c6149c2538635099e245c17c416382c605948514279884a09e4926479f8f3e2e6a90ec35712af13244ab50ed8b2e0b3c87691b50d6613242cb91af0fda1fac3d987f506ae4c040228bdd0c4e19ca8fac4cf260946d65e58bb1089e058429350ed89922b345648ac5089e381a04cc099099e46f2167c2cf0d3e18dc2c14ebf860229ba6b5c02d1ad51a7e31d934b21da46d22bfc1ab0ecd0d2656291f515950b3e2bf902d0b123afc1df8349059e1a7c4e042cf8cc619142f48d29059e41ca8face7d0f6a1e0c115457f8afe27042d6869fa35e47d42cb89cb138612fc8f18357235e491c11545ad8a4a17a42d6457f8d3e15fc33190732562483e2f8823aa3eb2ec45c88bb7176645bc2648cda8aff18dc2bf51eb8ca24b6234fc265047607dc0fa869ea3c716dc2dc8bcca3b3023497b804b025d45d65ce9175179d475e0118eaf27ce00ca2cec4e30c7e18e4259859d2391475633184591b5e239420e92210b3a291432251d3838224fa7fac0231fe947460e493a2a393138c35246c187761b028dfc52b27d546f62f493049b9f1d2c6e751af8d0a26428d3c76b0751222e01e80c511153e162608f84a03f1a0c80f51a181da04ca8c9d4b902653e0e1ca8f82a31b0cbc1ad5183889a32628c0c5b51bd945ee34a82b6a2f3113470d4c8d860a3232048c09100dd13162dc84c4905320a48b95177890236228b9c4cb20b545c626087f6a2d714942f488788a37324c31f922e8a33146428d4cdb8c92336a8b3cd6922bf16942d58267284d3b4e1328ed29e8f19f47a34e4b86024f44963908a9c5f0f2c3f34377a6020ddc92d4dd79bae38ba6f8cdf102f205d47254df1800a05cc6f84de58b2a3e8a5efc07b17bd375e6f2817b02e6375a888c16116253e6e7cd8fbb04a63e527cdc247049a3e6a884c0ef23d53a860398ea0a1db12ac208934a871713f41c550018dd21d441ae4fdb84ee28ca7eac6490c9630aa740c6531d013f3e1f983cb085643b40424fc7a00e11ea7cbc66d1eab0a348844f2988a62cd2765c6451d5f118422f8032868f0d1c9b94e898d4e13e271ac3f90c0e10c206dcfff016e036a308c5b70c21357e23b9042993b02d41df4c6987aa4002620c43d0c3530161658644961719fc3428b0a918f0df435a4835963a07045e1423783c2093c11b46ef9076412416f46e3899a131c60246b788264f4a350c07d10691386039911087170fcc066806522cd0ac605080b5088d09866208c688473134c2688bac832f13345c240fd8996357a01fc3bb007d03061fc8c9c807f138425b40179d12005c8f48eff007e030491c403f802e47a477f8e89007e03dc15580c19d5e05e470a403f802e47a477f8e8902e63ca40cf8138802f005c7d2803f22be455c7aa82271b19005e01f807922be4304155923922aa18f400b92871f86248435393a50d5100fe8af8e891c2a00fc155829123ba1a8201fce891c2a00fc8af8ecb01c203047d2928b01ae520c7cb8f79047203f47e182b123c61ba437788c70d6e0cb4371854726ce09ec13083911fb6202c7e740fd8342097c71a8317051a19ac17140c19d1238540388ecb018203f40f4883b20ae41941338f79016609147e18fdb032e0ac41c586a182f23bfa1c5ce891d9603840b6823921560ffc202917081fb3854744915f02f23bfc8ee802d003600bc07e80fb047245ac7cb8e89007e03043698085078e457c0bc8eff23ba03ec0ce816d01fa00bc00d824700e23b2c02c838b1f9e45cc350881d03323f642578fd523ea3f1c2a083708d43457c11c802f1d123b2c07086450d420ab433590ab032e06647e18fd90a12420a8b9c40107f645c67ec84af1fa91a867cb80590d423f0c0cb89212952100c2008fdb0d3a3f62350c319062e09b435080b70b4e0f04259438b81f603f4017904b231e10541c5516b9c2a1b246c682251c7e3de4101853f0a8619147e38565072a086c2fb8fcea2bf3a24794915f02f638528afcd8d1d5e3d548af80d3044e3e928afceaf05560a4431e92391e52056c7448ecb027a022c8a181731dfe47940d3889b1f861aa40084eaf8096021c0688f291d1236340698fa50142028c025829d1d5e) (ReplayFast.packedGroup 6 0x138c35482ff10ae16ec22691af259a106c9d181b12242098c4914349892246bc5e68ba5128250542b44231822e02642cb834904622e6c5c588cb23c613242128b1d178646bc41a8f4a884b2e2c2718ba9089a07643c087b30992381c73e8424846308c41acc4cb099a2df2118c3490b6a02642cb91af0462138c3d487d906b246bc2cb83490b6a1fac3bf85330c232c340ec8b108a670d2404c823109c6133c2cb91af0b6a1fac3bf87a90f4614cc22a8b828a6707644158ba284630d242da8117132202642cb91af04621ea43ec853306b32df45878359172514ce04c8991022e0d242cb89c10b6a46bc40190cb11ca0bfc1ab8dd3089618d46be82f8846312444e188e505fe16d48d7880321960dec6e9835704622dfa1bdc44b0c6a4c349fc4231a35e1fac3bf844d03b208c49144349822e165c5ca8b17235e2e1426491e3179a1ea43ec8349177a0d6613b861086932e148f191af09222e942b48940822f045c4e942cf8ca6113496c86730fe61df43f2853320b5045e08b89d085332c7418088351819045e14c879f1386045c32982cf09862e8a167c5b506b1045e2da8116853302643cf82cf1322165c1bd8b0f06920a643298b8e8533008c96b84e30ce61fcc3fe87330e96107c532866b23921aa417f826d062a10cc14c93a2883f41541808177064d0dee3cf91af099647ba167c79f0b2e0b3c5cd8b7d173a13341a442cf8f3e46bc1678f01083e0dec5c58be11196478c6d9437b8b2e46bc2da87b1171a0dec5e247b18b2e3c041a4441f961a2c7c20f8b14859f46bc1678b8b17c24c3c8f184c925b10b3e3cf8597059e16d404c84e30b2e46bc5c691750992336c3f58bd70f6246f49808bdc8f3f2f345ca879f177a50542618bcf235e4b643298ba48f3f02645ca859709962f34a0a8b17179e46bc3f686bd0f3d0dee211837a8f3f46bc9408a6d0cd609e48e44569889a098a262c63d0555113e146886a883f13241ab84c50c4e18a49ba41ed9906489208bc6730fe646bc6f6409993861e7c2b481170132165c4c8841f138e165c0f689a90af6113c5df8161193613445d3444f851a308433191af02c2272464d84cf1b5e176c309859b208e4854a2d441f8af6107c5898baf176629a40e090fc883f46bc22781ed083e2c6452785130512197c10690671fc61f8a20fc41f177e4474537441f889e46bc28981610f9629ac20f8c9a8f970a2432f917f20a91e7e4c88569138e12444d493b711ed1e5633188e52752374239bc1611dc51cd631e8641051e0ebc83293d88ad315a44e146b38982200c8658161260e1cbc26782ff1b6a3e1234fd1af0fd64ba43fa84cf0ceb422c9838b968ad326442b489c7135227240b08c9b09a227122e0d307139915a64c88099022e165c27391af1396166c2b48bb9057a4f2a2cdc5b1139d15a68d781610b35139e21b85db03a6186c2e084e7071216142b4860d8a4a4e722e0c5db0a1e452c352866b250d166e25e844f1006374c3c6834d09520e84a194527a466502a253c22f0b4d107e2688a668133270c04c81170b2e26444e389cb083e2742212cbdb287a2f5220fc5b5097a113c8d787ed10061ecc3c690cb02c2325490084cf074236bc47285bb05fe4b3417c841b0c66485429a43cd8602356a17ac301275907b658b8bbd02c2326c2688ba482cb01348aa40999386271c4e9809902ca12f48d781ed17b616c499341ed8b2e02640f68165897a2f345e591af0b5e4c9c5e740998b2e02640b28bb717720b3e265834882cb02640b282338b6a27420b2c597013208cc16782f502ca2f5c2f483cc86b346bc9934349a35e33da0f6d1af03d90bd611982cf089e0bd45f08b1f069219ac1ac43cd8cd6113c1acd1af083e1a921a4d1af097a1fb435e827885eb12f41e642cf897a113c8d782cf0f521a443f9873905ea0d248048b1e869346bc802822f2502514c5eb42f594de18dc2f483a123ea407a167c4bd089e46bc28982cf0512197c80e42cfa35e47ac53a4233a35e2b145678ad103db12f467b409997622b245e681ed179250548d78161013107b65d88bcd179e12f48d78651282a4b6208bc1171381058e293826503ee1a7ca0e4117859e058c2cb81ed17222e5425f85b9022e2e641198453171d08ce89583a3097e10946d7411795822e4433185db06b20ebc6d781af0a4e08bc13292b9062e176c6d784cf0cc60ebc17f8233050e18ac17582e3022e166c5c74233a35e4aca0f6c2cf02c6165c17a81ed046648745da423386ae16e4264823283db0d5c2dc84c90cc6176c1ac83af1b5e0bfc0d78527045e099418b834903da1eb43da90cb0f060bdc31a846883db011428881ed0b490bd65d8844f05ea4c1c1ac84cf20422f2a17acbb1089e13245e482f51796145c253912b1b5d129e1d185b3235e36b217acbc91762176c6d78527045e4ae417a865d17490bd62ed8daf099e198c1d781af05fe2b2422791af094e170417a82f70a221cdc2d28795223d1706267828705d60b8c08b8ba50b37058473f4527a36246fc9ec44a785fe2b248d78a6d062e0a2413282f50a224f62167c1630b2e0b3c5be8b81089e2e1455f91af0b0a4c1c2678359171216c464a43598e5e1784334852506b24a8a17ac7cb238e1cd41d082f7045e46c2167c597235e0b3c5d88b910b7213243f5877f03b22e82167c2f5059e))) (q (ReplayFast.packedGroup 6 0x1fcc3fe826f0f821d2c19382ff0e5e14bc21b861b0b7600941a683ef28660e8492d8acd176a344c27187d914e114be26689c089cf045c11884e704f1065e0dc87bf0982026408b819717622b24689843709ce116427193a314da4fe4983819d0cd614ba3dfc7bf13a51f6633586a91ba20c5485b47bf93961efc08b8649235e1ea43f9867721162b0c5d386b30cd217848e48ba08f7f045ca2684e70b35058e1d781630d491eeea1886a68b331eb43df85988c13130496c4279898213345c04117813246bc2c4848f0916045c58b8b1d1622248c58a86490b6a06ec95f84cf09a236bc4728b1308b2475420e87bb148a38ca08bc0990b12045c64f82790c92122c8d78609106a2f0c1198bb28c13122c24791af0fb224fc0dc86088fb3070426387d8927309f478d47d98b6a19249a28f67224109e65e69415013216242458bbd0382327c08b8caf098e09e45e642998222230a08bc29905d6045a13cd1af0f5236b43ec82ff04f241ca08bc29905d2126414c866b193e02648d7848d022e2c5c58e8b1f0c9216d467b867909821fe458986bd2746472420d9440822f02643358941174a08cc324866b1b4213042668bc9128e24e449e867909c6116408b91c90fe648844a185bb22492f265e482ff0d52138c4e34bc983722f226dfc7fd0e96437a6d0d1af264e1ea44a38bab0e8a06e419382ff0d52133c2718bb908a632525d2c649235e2b3c568891b19ee0b0456282ff225925065e78bcd174a25043298d45837209dc67642998cfa36848d78bdb0c920a646a293271b7e371470f86790fe61ccc6da4bdb95922c5c5de8a6d060207045ed4e1f898e2c526e2c4c714d536fe2638ac69b6b0c0482a8177262d368604c848d1b4129a62608a68958b13045624db395922f3c58b894106ce29b26d6d1af0f521d14193902504ee20d26a2d1af163e2f146a28d5a9afb46bc6be4da1932226a44e9897706ce23da6bed3e5162535165688b1f060229d269cc645208e11cc1f34bcb830216bc5e54d1d814640d264fc099193e1622678c5610aae511a66dc6ab0342077264fc48f0916073a64dc19f026d2e1605280b503950d268f183491709233e46781d0916722cc1e483d119e1323e75e8eb1044e3472640c4e90d511eee3dd8dae984327244bb89c517a623da5efc313275d2f4e18081c32672327a012c0251c9e2f4a14cc5b5159e2f8414c8a7297b72f3c58b8c0d14d92f5631f8643224d2f2698b89d297674afc7b38d5a9753034c0454b8f89e202949b388a08047008c7e346a180461a825c4c02317bd299e0118eca92af008c75749458046371249dc023190124b60118dbe8bab008c2ea423d804608f218dc0230635245e01193108df7008c37d431f80460c7a46fc0232165002e011800a9197008c9334035804600d2450c023191d227601192aa9127008c9114857804642c2415c02324351f8e011935a8f97008c9654433804610ca3dac02325891ec60118e2c8f3f008c9484797804647f23cac02320891e0e01190228173008c05c4033804600ca381c023200d1b068d792808d3f09dc2e0c1b906550d262dc85b5171506062d885b517b5045e271922e813306045878b950692045c04c8597235e17045cc869f0b622e4c33ac4c703823d2a2e0cb0f0cc646bc118852d075e2e4c5be82ff0ce906064e58991022e0d242cb85c1099615ec4e2859b139e27348d785150fd6113491481010cba40746a2828703f60aac17581808d3f008c33184eb09c61aa49da93070d3e4fe4314845f08c210dc6e88795002606848fe867d07de1e5ca6183728d3f069c0b484610a5d18a627193f91daa12da2e0c9cb022e02641a482310a5a15ec2e086288ceb16e46ad462997462e0c87d8bbf0b7239f43da878303b11706a2684c3235e270485d89c4869317045ca8099022e0d242968b990b622e742cb8b0f0cea2e4c26386288b83026408b83490a5a19d42cb89cb13a6132c8d7859b0fd61ea43fa87a313921a7c5888f210b811a7e8d7859b1d5119d627193070b0914b62ed83b50a5a324c0fb86390c2309941d74349822e264404c859706922e545be85b9173a2c3c26687f70fe618445c9862983821a7a308c4e30ce9109682585748693045c2cb83491396109430845c1a1161702308c703099646bc3d487a30fd61dfc3fa87b121161e7c98384cf0c2218a422a90fa884b165c04c81171396132c72286c1084918a68d787eb1ba61dfc31492d90f6110962ed91af289a10943f546c1804602dc05280b50d8110963bf84250f632e340ec8baa884b1dfc3fa900921161094335844f0c1a1e7e5c381d9174d1e162ed914b0d4a18ec31c866b096a49749ec43498996045c04c82311ad20d244e547038b7216c45c443498046138c98392d7069219ac27591c90d52179c24b8315017210f48e84569a43e4722212ca6303b2299a1a4d1af13a627346d089768463176c27191c90b3a452c31d866b27b249749fc4117822e270a0c0d1af139e27144bb8515089a0a2485a411793a226a408b8991030250544e481c104ee24b20c0c231022e026427188570b7612441a48425163a25145d484cb0372041492b87810f0a1f14381818102ba12dc1d083b524b62f6a299c3b5096d109608b80990692165c26585b50cc6138c35482ff092246bc2128b11127606e489044258cc6) (q (ReplayFast.packedGroup 6 0x298e2658a6294ff131c2668a7e9733132c2668bf49647132c5914b97880a36ea5cac9830b62261a3e3c7c71cb22d8a5c9d10113dd2e4626584cd14f12c5631c8b14971f11743c14b8b938216cc4e741818ce206022cdc59b13952e062718b8090a7214c5844b81948a1aa253ec4cd098229f25bfc4c117f92df63178468963b03b487f45418a8224fa58bc6850d02268258ac63f09c63b848e44b11862a525a569d27f02292b3e10a82de95731a143408ab88bcf0c4c2f3932895870d8c5614acd92ae12ca564cd77099e503a538c52114e12b1e059827f814209fa53bc6390c8218fc0c280ed026602cc0d58a76888b028c05b8444958b0ba414a8782958714741b5891a957f13942874209a57208222eec5dd265529de2918219010129d60dc81c112c529ce100830c94e3148c3ae41d1814a02d40e84a6d82660b82535c66b062a3202534c44d1c492996018801f0405298e2668bea84c309846294a55883a10444e34a4f83ee16a251dd241281a10724e3c4592889250e0509018928311dc322493f88e6191249ec4590c89246e381889c921f4f0c40a48d182b2054417147b1803e1ec23aec1130eb920d627b81a909711ffe1f387ff07d51f6621b885528651f46077816e8f7f072401a475d821a00ca14ac29527291b064ab86fa881f19fc86143dd81da0b8a1a7c83b28a50c866738e5124150b3e1a78b7c849f0c249d084d302c21f4440a41ed93a6060601284ed030207b412782cf21c620d43f987f10ffa1ccc359874b281605845899053175d0b3e0f6802509da438c3f987f10e660b3c359940b2222438c3f9873328161fc43598d0303720584246893c859f12343ae424f804a1f64246832083db009453b8a3b149e36dc0dc81c1121e12345354181804a13b40c086c10caa07b433987f30fe21ff4399877d0e4e1d2c3df813b0fb220443ea8405106a0a243ef934125924ff415b80730322039c0f0824f07ba0b3c681832520a605cc0bb88d124ae2e4a167c6550c8e46bc59b8b0f081e0b3c809908d1b8520d65558d0d158d1f665908c17178d1efe0c0849b03db1b0432a802509da1efc87188110faa1fcc3f887fd099e101439987270e9607b414487df26824b249fe82b70322078412783dd0fb2340c19281bd02ee4abc207872320251f6632391af161e132c1678b1087bb438c40887d5080a1fcc8d78b95162e37b4681858f037a0f720f6d1af15922b045558ded1a0616e40d881ec8f7f191c01291af15a62f445cf84cb059e2eb23aecaab1a2e246a190cb2106422522360c02509da29dc5368a3b149e29943278811099636dc267840f036207042dc8a6b1ba2298a1bbcbbb09a613645d141ed9ba22afa0c0c025235e06040f68be5179e2f8453a8ad10c9216d41a48bb90d660ddc40146bb823a0a2418486bb20e90dde53a8b1f098e2f1433a81b906ed1ace184900b21961acc3e946bb8e521aec39986b3899e165ca05467592321cc4267859782ba10721a4c16109821aca0f6c02509da07b432a8349030219cc3f987fd0e661d2ca05815d0b2e19d440884cf083a1b040b08bb68d83191c2da8d7d0cef09dc90546758e66502c5f18b21220a05dc60645979b6612345ed41ed804a29b42768a730b6a29dc32791af0cee4b6426681ec869306040128ac9159e16d45698a3b235e13b494087d51022133456285bf099e2afc22c922f159907b663a8ce30faa16ec360418193a619d42cb875d0f7e193c87187f30fe21ccc8058349030229945cd8309268216d466c92530fee08bc5cb8b99099a14940a78b7c8303438c3f987330c9e46bc0f687d90fbe4d040ae822f106a2e2c6f688d7030120d687187f3235e46021a4c733235e2e545e68a6d0fbe4d046f6815d045e0d2446b8bca8fb346bc8c08a728f7f00948d78bd114ee2f8c5cf86550b6a4f2a3aec02515922b045678ad30b6a132c9f746c194e229bc8948a628d67200c86587de8ceb009427686b30a5a00942768597235e19d43f987330f52272c2da86c1159e29545db46c194e628ec53491048d67165c8d78b9d179e2f8453a8ad11772132c2da8c7c8cef29dc5398a690b6a4fba33ac67321c6195453b4233846650545e6452d899613045c844ed89da293c276875d155513b686c8301261229da212c42523ed045e95882408133192495d40258132045c01286630cee14b422c84ed11ce123c175828d247215ec0868133030914b601281170cee14b44e586b31352166c32491af0cea2722359c6630bb639141d78daf062a0c4c5c7467793520264012852d1322123c610452d804a122c04c44ed89da23940d3841c89cf13c43b34025804a274a1bbc48d128d065e20a886a804b26a401281971396045c1bb944d0b3627244c8852d138e27140b0900c86ef0ddc26389c886ef026408b81110c8e46bc3d487f321160ddc46184e71d52356c9788ba689cf19ac08b8099235e2b1c5df86b311ce2eba1bbc1170c8e46bc3d487f321160ddc6ad82ff0e5e3afc56543778d8229aa0cbc099091a009647b813b09321efc26684c1013204ec08b8025179e2ee45c6823108b2138c5ee93f9244237441d0880f23be336c23d85bb069a0dda012c9a90f7e139c26684c10d1e026408b8197004a2dfc5d0843708b2138c9d193f9260e477c5d391ed08f500960dc84c10d1e04ec329867719da) (ReplayFast.packedGroup 6 0x164650c8d151341107e32a8b1725b10dee0be87c70caa05141bd848d167a132c61d437b82fa2d6c3e386550c8e19cc3f98ab928c905fe33987f30fea1ebc385417d82fe132c0bf88f10caa107c0be417f91e219540be86730fe61df4399837b02fe16bc7648a0524ae25844d1437b917627f4478865502fa19cc3fe874b0fe21c9c80587f30efa1ccc3408b33086e0c8494089f106f6269c5728a0886f7195433987f10e4e1fe43de87f30e6615dc59d830120aa16440b0844d06f627ea4f8c9950aee50bc4f84b338d022ccc94048bb9176287c0bf84cb02fa23c445d8a1f02fe195420fc6730ffa1d2c3f98733083e265245dc9fd11e219540be86730ffa1d2c3f8900b0fe61f0459c868f172610dc1908bad1c9e0d34a198181074222ec92d85bb0c3609bc6768b5706492e4e4788b390d1e19545c7c6730fe61a046404b3991e219540be86730fe61df43998681250216c45c989ff133a2b964b0925693fb23c432a817d0ce61fcc39989fd1b6a2b924fec6550ce61fcc34092d928d22ce44fe81c11a26268c0e08d130caa19cc3fe874b25f2269c3fd87a708aa133c3f887270ff21ef49838b3b98fa267a4fec9fd133611342c84b39932a34544f645918caa191c2c84b378a3a2e9a599c6550ce61fcc32385b31e4627644c9844d0b2322e42c887e491e3051424688f0942f16cc4c948f1828a04444788a1714e24b7c1b281ff15af08040114a1782fa285c56b817c95e70c0486f4ad78d024a0432a86730ffa1d2c3f987330c8e31d4a39841f15ad285e2d98ed71a2a264a478c145022205f44788a171a2a2672478c6550ce61fcc34086470b6214547279281069a490423d8af308961f9237acd8b1b2216546b642af8b66337a0bec65502fa0abc42886810ce61fcc6198c94855f23c45998577135e195433987f10f0e1fe43de86f5136e0abc4d44b33966623c459c86550ce61fcc3408bfe966716c447886810caa19cc72787f3135a2ccc59b846725b12cde3be84cb24ad28069038bb091e305f4428c48d02890d9e271930482fb1a0432a86730ff21fc43de878706ce05f459b89af25b230cc4d689a9055e343237acb0f14022cea0bec1450222212437a817c909351b491e8b288deb3084428869f86ca29c45e88b8f08f50d9e32a8367166e1a0434f43678caa0514088868106ce1a7e3e392d886cf51b4920834d1c9e2efa160c3610f950aee22c8e39083905fe32a817d8d024b620a3c5b311f105160a28987028a240c0a2814705820c044d04147937205160a288f1028a051c33c87fd0e9605f434f898882fb05140a3817d0cf21fec37a87f30c8e06e4a39897902fe25ec632897c82ff21241b28a71040207fc0118101029201b44bb417d972a1a0499386790fe61ebc3238bb713062ecc160947309824c044bc897f069a2f9c22c92411242426c91a93f8828f25d40a2c6810ce20bc432386550ce61ff43fa874b0576051413e88f5120a16bc3f58277065605dc0bf817d1de6382473a909b246905161b381450caa35120a2c3670caa19cc3fd86f50caa26a403689af023a05140a3817d28d1345e0dd89b286cf345c15d83671345345e15d89ba96af06c418093a328dd2406338858885772d5c15d86550ce61fc439387f90f7a15dc48042bb91ea2d5c32a86730fe21c9c4c78289135e047415d820d1a1b15dc4db4d03855211ea67bc3630f95280628b820d06fa1552480cc7d1202267c69b8a0098fb145c106942f0aaa26441be899696af31f45ab89b499c718ec3544cd9844a3e72640cded19be275a63ec67105e21954727834d19b206046408c7d20121fcc39986810b624a046da87af030249dc4c94cd98ce2126264fc4cd132531f62d886550d0219cc3f98c7d192b37b44d64c81886e50cc825811f07260e546c64c7d8caa19cc3f987af26020d3434085b118ea26cc3e08647264e51cc26089b12482271c08983a124b616ec4d58be7086e39c430d496192c2415263ac4c7264d30fe4bd8d3312fd30ee55c92d8986716bc4dd4c218b6626aa5ffc7c71bd90abe2268655055d11b62d98978855f145c236837d0aaa0abc2444a71a46e4b7c538947496af23fc1b3899c92c305cc68948e992c223a45ab43118c860c425fec0cf1c692fc63288e4a9553194c554430f8c4a0c3a5f7c4112891231606288c4970318f45c04beb834e05b25f3c43707dd2f8e19e8d5e97b7191c7ea42d185a23b325e8c45b22c91c2e324870a979f1064a5940c1849a030202fc0c300bd0c3e343830e8f27032ca56400f831e003a25fc4bf0f252f362648e06979718ec5ea4a55938e0f0405a923514a92e063218b8127f10dd688d805106e92f26322911b08ee4eaa5dac34d26012be62608af891771ebc5828a25176a2f2445d8a8a9793195458289f9144a40545da43e9888e0fa25e1c4cb09822a1a5dfc4c716ad2ef622c84e31e064fe24ccc4c113312ede263898086230a3c3ae83110f952ed66f68c32966737b45994bb39bda25ea5d8cf2916652ebe271926d27452eb626589ee8bfb13042668bfe888b11142fe4ba78cd2299a54ac4c115292e9622984d919292dfe2668b7e9747132c2668ba189822f9a5cfc4cb099a2fba5cdc4cb17352a062668a80973713345f845fd881a17f2523cd3324ae30fa130cc3b04c124de49b8a4696e337a45b88de11dbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b446f04de98a2235822a9c5130aa5211626588449b87132c4ca4a3fa25e29ac271837b0626480c34644a9950e28fc0b084a89b6b26742da89a282c7176c0b14aad95fa2b742dc8dc28d771aec5034a5994b24d0455a85b915592f4e4d2890717a6281a46bc22f02ba235a639d2a71881303e5ed80cf222a3d0c63b8c0f185631cc54e8c791b6a172c264865f218525ae607896b18f22d9c6da867f05c937962dc89aa9bc33fd449e4bad97ba2e341d18bb883f3147c0fc8bac9baf4b642da8a3494d303f45344dc5819e26f26e1c91f157a0b9456e4829968215cc414929c843f02dc10f4dbb883213e26dacb67153a0c1463c4d1f8a4a20ec2b585a695f318fc31d8bd50aea10545c284090a1d293e2608a4f16aa2be41808a98949f293c1828309219d293e8818a5691733b3c68f83951da11c2e38588b90d3d29063e18a4f006229026d9cb3316ad36b64a1868c99ef0dac67b4321a5b20c845e188b928dd368e981850e9b4314942f690570b5536663598aac947b28f41848305155928f651e830314a10b061b482c09b2b07446704d2d9a5a0fb2463c4ed0ae6231c49b4d57868a413481b4d079a7a355c79245719cee341c1128e628a5714ac1d9c57107652ac605180a50bfd29062958d528ae752042b9830914822ac26c9c67f1e9127be4f785b913ad0ef6a2689ca86970ef41a54d33986a16fc61b4be197c234cc6154d8d819e288a6bec4cb168135e626584c118490c86265832096832d04529ca5306060c1451f4d678c72354a534cc31183229a462749dd8cfe21be34289a690bf21bc42f424f960216e44c9897913ba093c4ed4d618b56099c2d24d3386a20d546074be186a60d545f94839a0062f821dbcbd11a6650241db883896bf06ec0dc8b5e92cf259c0e089349abf159c08f4d57872a3c9a491d1d31245293e1c893330f8602dc5274d53a5a616926a2c7e325a6078a699c02f19d924be53a892e9a4315842d34d198882047a68ace3d1931344e2f786aa9a1f0ef44e34987930e30aa686c6830d0a2bda684c6830d0a2bd2676c3bd28110ece1d985aa93cb1a1457f49df93ca16dc2da89de93cb28842dc89e4992b325463c4ca3946a289488289a687d301e403f809d01560fa264acc5f15fa0d2454e46f58dea4bca63ec5430b0931961ca8f6097f711e49dc4b7196e220ba59cc053167121b64368bfb072a0e647f3486d9fc2364c1cb8fde827b21b46328ca3027a31f263ac6b5105e0e546ef800518ea05d471b4c65827e319463a4c8187320e5c7d74c7d9a12343a63ace47072a3922632c1430282389c1ca8e28988f00bc1b94a778a3a29da5f0cbe1171a108c5e24c3b89f2143a56bc1ff0a862b5a619c5d90c192ffe291854496e3375c1118b7097f736541c98d98978f469c37044298852376a5dfd3e9077d2eee0f788a527b52ede8708bb89743317c26c8c4692fb2e846ae486d9a4225f44364bb3a1aa28da5d8c95512ba13644b8486d90da348a5d6c12f0fc646625d3cddb27b616125d0cf75072e3de25cad04b0abe48c202acda300aa36a2133c26704752e4e2d385a900fe3fd25adc05115a52d5e028837295b33b9456c90269677150c59c46f59676089437a4b3b9f2637947d44a7b9f423e7c1ca8d7494f329e453d4b39a2c60dca599c02f003e0452593c56310d52b961a2904d10d52b662b18344957335546ab83931aa529ee53d8d6686ef0ddc5dd8239178d29ee6b083931ac529e653c8399072e3e0253ccf831f1128c601c80370009287e6bc83931af5286606281c492fb0e641ca8ed8823f047c4be93551b1927f660e811d151127ee9f994070d5127c63db877a930f2bf454e90cd18bd26169cf841909ed25f69a483931b0d25ee05b90c691d723ac7ec48f18c961fb43d983550a6a18c46e948bba8660f143888b851ba121464289474913b13343478c7509822fea428c365270234640258087014a03541e29060908f51cc5d048458982309a3fac4cd13ad1f1e26684c113b51c2e26684c115a90af626082bc8d3f13342608b268b23133456c448994d619ac27191c90d1a104c1e0862908db00bc0b4437b8cd64722190c4c116690abe26584c1184505f6535889117be10cc8e880b8828b499418d889c819f05f44c380cf064205f4265897a819f1a040be80cf1d2e4b64329897c819f05140be80cf06f60c84157843712f625dc4be88290ca61134339834d0fe215dca198787130a412c1be9085023e133c0ac8dd0855f1a0423682af19fa337c53d42af8d020abc53c437b828a05f4067837b091a1a3c340867917661fca190c851019f05f45db817d028a0c841bd841f078e1a0409d8679264e1fcc3f887fb0ffa16bc3be87870f4e1d2c4bd8975108a211c4c081c108aa4de4195832707ee066c0678271222e25f492b905b02060e4c855848886f705f43408b95264d0c860be8a7f02fa1a04236932682fb05140be832106f6164420f87c686f705141908591083e0dec0be86550ce61fcc3be873313e626845728a028b2316440a2817d091a195433987f30efa278c4f98a031e6e273a2c8c17d0b220dea20fd2df02221a7a1bdc17d13710c860be870b06f60514190841f091a1f1e26589f28643195433987fd0e961fc480587f30e6635a450f89a1086e0c0482a8321064e058451881b12746283a385c37b02fa) (ReplayFast.packedGroup 6 0x128e05884a3053a1792344d23d10a11796148828f0c8218f4321854506d20d843f187cb209a161c03d80a725b612e427344a381620a7425180b10522190432186890bca151458194090d3b0cec6cd45e58d3a033c2f2469d819e19042a2887319ed1a2639a85868947128c14e80b0894702c45c08b030c8238e409743cda8d633dc09740f393de19cc3f9877d24ae27fc64189d8816302c40794321940e0df44e94301819e39c44fb864b079903ce07984928577033c552888716e902c605880f302221262079c585016203cc087811102162c541548c1d05760c0421b92db1c4e224c1d58cab23721a7430d43018576033c05880f3162a0aa460e81111d361f449a142bb81622c5407982a9183a042c088810f020251ac703812f0c9a0d345dd858703f210dc2ed82bb045e186c71383a104de133c18087ed1af22a242388e730ef6432c4af430186021a3c34483208603128c33987f30ffa1df43a58471187e0c94180899489472804912877d0f1e11c42518b34962b02c4079810b0222043c6128b03162a0aa47448e49179103ce05880f3055229c424b40f3816204046128c6d09c6125c079811305522fec7444c6d819e0cda612c0b10a3e161c11882bb27b232748a59423055204ba571c9a50d0a0f32471cc6703822d9a2f2c12713ee39c474d88e2816316142f284930b0e02c4155820103fe2b8c7128b0295c739142a180228bcb161405882ab190207fc100858715c610dc63d8cdb0bca31b49d145e5984a179266dc437005e0cec5f391551b4531ee2a1943295c72b8c96b84e30baa08c425a84b324c2366c01791dd02b52b8e5718b0298db455c2a183ee984b147c66d4ae3891a07fc2ed851f1ace4f6c017883d16de452c059935d0272142c0ad40b1816216123c2c0cf222a39c41e6c98b134a26f41e68a1c8b4b2ea4383861a8577176c8d885a50c720eba058cc81016230945718c81016230942c38c7b09263094920938102b24bdc1518785057605746cd89bd0f5731b40e0845924425024267802d0436115419a8cf30f5531b654d8c6d1dc62bea3c2c5db0f0a48c411a8bbb16e131ee06785db27b607bc91891d90f0a0564151823516e130b6051844126b92dbe82b93510475238e32587a90f72238c0678a5f16de2ddc8448b7491c7033c7388e9b1cb2238c0e08e63275930962c38231184a161421b8b1509c60a8c2a286131d4a15a2612c15927450ee6059823a816316140588c810b0e0ee4581c0cf18490ee62ed83b9025e4f6c918833b1a262b8e20f8492910f221c58140b18b0e02c4612488798c21cdc63d40b1819e176c28f93db03de02c421b82a326ba186c09790690e1e221c0b68b708163176c91893db0a3e32748a5942301612b5633992d90fe61a0c31686851a121ebc571804515a930964de898b1452269439b8a12951330945448c2d0e6e2baa689cc9d1a25320670f8c809c4b150c9204e1f80f601e404e80a703960bc454f4d0d93ce16dc51943b98bb607fc28f93db1a1a0ee470f4d7fa702299248accb91229320624b8c810b0934366b38cdb9c4a4f649ae905699030bc456b82aa82fb4b5c1bd817d0bd2122261ec5250bd2466c43c834308c50956448866909c618a412a87ce943f35fc6408a1e93fb109c27f87e10c1d047661e811d12b9253e4fe894e96234e1c5f247118cd62c422f2c711078a374405b85e519b532ae1458544930f2d9c73f8986983b042c08784e325ae0554449850f0a8a0f7c90994448fa31f440808d79069a498c60e8d0d0fd61dfc4fb8e3d08dd30763258aeb185a30746128b9d06fa058465545279af2262c4d289bd13ee281c509830120b6058429347ed967e39cc5a946118fda26f21d7ce6b0c220eba48ace59122a392a710c4c114252b265648e209d634ed42fd4eafa88a0f047a080b5246a12d274bcc1d185a0df45ce4c7997c245d25dfcbbf1aa5296e52d8c789d133c142a2807b1125392631d86390a8a511478b87e2875f176c72483ae9cff2bf41808a9c9cfb27dc79b8a069c6303644704ddf869600ca52aca551b02271a5e9d4070ecd00166ef8e3100091fb64c58bd314391ece284926c8a2b192474c87ed0f66279c97f91310a2a31ea738c6850d022c0a698cd310a1d39ae80d90490d4d1eee18b87ba9cc72bec1808a9a9c97392c89046ad8476419405980b70be23a2435649158372245272cd121134a0c044c54337937a2694483898b066e284a728c645262a5022727c16d034e06a43544c9da0ca099418b80311939245648f83011229392e0dc890687730ee42f785a49c9346a43524e47908e194446c48478c8e4b643398b9f0996211c3f944438886047a145d11b051538e6321863d22be0cec5c083bf284602d43b34d13877e508c689482b94d620aa71bc08701a631ca71ad2db086e19ac2f38a6b291646741f380b91b0207249d183c48d1b104c3464e2da8f202021a5c95706950ef61b68c75077938ae5808a249c5300ac1b9939a87673fd41d980329c4f05542874d678bb6359c0b1861b0c724db49ec4e258bb610dc21a8e1f27b218e41d7944f0d49387e82b9065016613c48a54d6782c61cfc6b34d0f9a1e1d72703cff506be191401890428f6f1edc401435f9fea00cc6c085a5241e16aa057c35f1b0202ba465c66b0e06008c465812b227e0b8418a816c9bc3)) (q (ReplayFast.packedGroup 6 0x179c98388391c6a35a48508101057a31e46bc87311a2a43ac61542bd9ad2428442382bd264d065e2928c330ace065a255c1551ba10d7e2c280b1015e0ebc2f384ab255a0d7c29380b10cd60a3417482e3029a124c2a092408a4f0d7c058828d075e12ac0ff82010cd602bc17485e7255a0a546ab80b10cd60ebc14680af05d21c442f38839238a0b8c0a6849305d20a340ff82010cd6107c4658541013a346442c435f89560aa405880af05d20a3433583af29161c442f384ab255a0a540b4820103fe0d7c468852709c617c66e886288a4f02bc058866b051a0ba41d785e709564ab446882950e2205a429390c1153d149e335828d05d22344a4582df0e2234c445b85f0895702c405788c30222124c05780b1118604441d785e7095608643978c1d26a112ae05880af05d20a34461866b029a0b8a1d7c0b10cd602bc2c384ab075e110e221817d0925110e08888e70fa249021d7c4ab075e02c42c380af0ac20aa4174866b26521a9416a815b0a12149a1d7c3af055212aa1d7c4ab0b0e02c41468443075e00a400c86891e16080a1d7c5890b0e02c414680af05d237bc33582df052a110c61e84ab06261c443c1834519ca17cc24986a30b761efc287841b08662e8c74590a10dde0ebc51946ef8c8e1bba221c0b1015e0ba414684ab0cd61fb40148019013a02ac1018543083e21ac22188588fdb02c405784ab1afe19ac56285888ddf1fb442344ab81620a3405782e90b0e0c344618111021616243358f0b0a3a32ac2a284ab239605f43778ec719422cda3f6d2cd261d1cbe46181110cd61cbc16a86a7256a35ac848472f85d20a347aa81851ad64cfa0f9c1f3112602a410c456b9126299a1afd46b06bd0ebe1d78cc4815f15ac15480af092d058e56e83a315ed02be05887ed0ad60a34086811302c629c415285d7093202c4146866b015e4b6c01982150b09058e2b58113021a02c43f685e70cd60a340b18a5511764c1c39785e10f620c5444382150eba413404e84f104f6141c30d48bb8ad602c433587ed0bce221c10c84752121221e058828d0cd615ac08682a5268d058e089810d1bc2058a3f6c7ed092d21e6a358783025d1fb624c80b1051a15ac23a87ed1e1616223f6c56b021a02c4535813308ea19ac14682a503091a26013802b08c5065e2f09307032e21e22f8c6a30c3515ae24c87ed110e15ac3448915092e299431f85f108b211cca2888bb0b1124564438689082e29943f6856b0be202c448a846328a6122248ac8871b0602c45358689082e05a4335856b0fda2244146847310d600942c493070a1231d2344c7ed0be2245434480b10fda15dc44888870cd60a342a1849710d62b5c04e88590546110a48ac5e927b51fb6443856b0fda125a251d46b09451fb6058866b051a11742c2858703fe179c10c87ec910f126444380b10ad648e424b80b108e64d0c39785e105862be245ad0a1116a4c9c43948878ad61e142c24851a7da50240b480b5078120e631b84f104f602ac45047ed85464d1a2b5c56b092d18de0508eba8ad7126431b80b10cd60a3423d914724721fb41619091265215ac95a47ed8c6e02c4335828d14d61614719858917be2244982837b0a1222dc727861b04f6034c5b846898d12125a356c37d1cb918de058828d0cd6191429e853f2782125a2f8c5f1016219ac73544aba37a12ac31b45f1816217c4356863f107602c433585850bd21092356c07d016219ac3c281e90baa1ab23c2c63f0a8a1cee23984968be319aca0e94270be24ca239bc1e51ac608846bd47359bda1ee2398ca6918ed18467ed89bc8bdf042c08780328b3316649b7452783a240fa274cb2f16ea0e8c5a944a38be217bc05c43af84ca1ea21a7c04b05090c064fa85b713ad0bd655e8d5b15f5099632589f684ab16dc2da8b2a83d7319c54e8c5f02c2128c5b34127899a130460040b183d602c43348255075e376c2bb80cf04ca27dc09380cf1446445473888f103d909969838669075e376c0678577099e138c4c381ed13ee0d54293425583d602c412a826509d23a6c18042658cd2033c2f4834f019e1494212425583d602c43348265019e39c474d82f525ae138c5d782550f9e1d9c17f81a727f212dc1ef860d17b626f44fb8a3309964eb2306c63f0baa151217ac265019e28cc06789f70c9635e474d8e71137a262c17a89a483d71834398861101621cbc2bb9115260e06bc3348825062e02dc12f81eb09e21cec47383350f0a238a0f5c48d0c2202c433493070e5e06bc18b825f016e2094a3e85770bc20bc45ea921914ca105c0f58945229200ca308c7350e6202c433487370c22044492085890fa34b4428e8cf712791cde39a860d0e623a6c39b8a230f0b192457147379d36184413e8e71083e26f451982771cde10fc41c8cbe8e6b1234398860d016219a45de827d05e228cc74d8e711c4226f413b89148e63033c306c0b10cd213a41d78dda89d302c42f486690c1a1622132d1bd09d217a47d9831704ca5152306d231209618322f2c5e514962a0c54b81611e3a518a2f2cbcd15ba304c5978737180114565448b3e89470704398431186222a3432e8aa08623197c3308c4a8163128c05886430a2a17943e887351cd24e641888bdb0f0914563e885e5019e301c73884a31446145401247d181622e0439acb030bcb128c05887350b01) (q (ReplayFast.packedGroup 6 0x2340178019021a1174155847b05e212340a9815906e203fc0ae80f3075e15dc33786450a3e366c6e287ab160503ce00c82ab05e2123474080cf0ce6147c3f987fd0c8a2eec399874b0cde15742bb93db045e093c1af884914fe1b8c5798348812f006408c809702fa03cc09a810f0636065c0ec41f786da31e47d541d9a53a0c641b68c7902ae3efa0cbc019253a0c6458580fd0aee07dc13e86111a1a32f48128dc4826b006409a811500a2065c89b8bdb06320bc494e896b1f7e3b14a028357129d065e00c8577066d03ce0be8097020204642a380191d02125c08780cf0636162c0fb819701e635f45c88b23174619cc3ea88110fe61ff426784050e661d2c8eb832503ae09dc6e1872525a903ce24b80cf0032040408781f71d0203cc0ec4197973238ac740819683ef04bc5dd8f17179207e43f1855d0bda07da0cbc6470ce61fcc3be87a90d0a18bc2358aec82fb025c08c8019022204d40be819705f60eec51b89a5226e2c2c18c82f1253a3b146609405099a262c3598802866f0c64178827d066d0eee1dd8119012e05f40cb82fb08b2044417880cf1a1e347c82781ed230e047c30c92188777046404b817d032e0bec2c44349899a426219bc611253a3e7217dc1110aee1594178826184fa486208ec12723c24e0c130864910061c9c08e8a8d174a2a5a08ec28906120d2408e82b884c34e0c64a8a9d18be2e84310830902c241ba0bec119012e05bc0be81110202006419b80cf05e250fc2c48ddb045e3a049c186730fe61ff4399874b04c24b643858a7c84c30c644908e2b14b23be47078175064d05f604b81110202187c636409782320064155817d04c2025c17d83ba877b0db463c8f5887772f6c07e8b0b226e1fac3bf81ed1cfa279a1dbd02513790bee74080cf01d604946ed822f048307645c88b230ce61fcc39990051b850766740835e824b3a040928d7d17d22e645c88b9b1646204460682771f1e133c90b41259d0219cc9f78ca30fe503ae06785250632248471589df0bb2376c0f7836d084a18ec06789df1bb608bc951860313de1a3c2c582f10276151c0f6904b0cf220443ea81530fe61ff42678405287222e4399877d0e9612d40cc80eb14b20574193832505f6093406585d10f9a1d0437586e1024a22240ec8884812f006418c851d0aee151413e834d1052277404b80fd0c22343465e9025167e3b0c5a34097803215dc4ee86471d0219cc3f987fd0e96025c3d48b9917222e6c33b8b22812f00642bb82ab1d0219cc3f9877d0e6614742a2834d10521a3c1808241076e025c71943b7819e4bdc18c82f127b608bc17d81591bd509860be801902324e0c5d1826117b60edc89b82bb13790ede08c82ab02fa09845d1816f00323a0456a80cf05e2277c2ec92a30b4a40b40ac83bc84c32e8c00c9383063214742bb8cab0a8a3c5c2ae834d10520dd40678e9904c10dd69ed9231047602dc995417d85560bc408c801902fa1234920845928120dd41d785770d3a376c8c38525077630b411d43afa53a0c6413e86111a1a32f4571437585560bc408c817d08b20edc9208019091a3a0406786731a3e1fc4805837506e20ebc1af8a7f18121acc84e43afa482461c06789211c56277c8438ddb099e08ec0598a3a86eb19cc3fe874b0fe61ccc06792f70aee0dac0fc822f049e0d7c53f8c09165219dc371435fa5b24fbc437424f84fa0c6412089210ae20bec0bc8df719d6089c705417d80320c649c1816f02fa049c94e824f226e288c4de86490577200c805898b146e2ecc421426184fa184465e902516a62dec5a38d27165d093e2bb93c104fa184497b8e0b1dea05e473b417d85560bc400c817d0f8e3a049c1848d25b22484715824f04c220420bec16f055605f41784241932616dc4d1417d819e2eec8ec82ba8233046400c866f02fa065c120837506be006494e8319054a31e47df435f80323a0418c866f06ea50fc080892113ba0a947df8e0f06be4b6446c8b9116460f5c5f8899286bf1a3c0794241803219bc0be8119032e09049a8856b003e01443068eae8483006433781190a3e2f240974197822624f47fa8a54823316140be819700320c643378241019e3a6407e929d02324d442b5801f1b365024225860d069a033c15ecb051ba627da15dc15916e1046613e81190c221f6c7d6424180320aac33791d90a3e19142c393511aa6177c258831905e205644638ddc832f00643379241127a116488d940910a239442d1851f174e16020bec24102fa006433782bd0b02125c08782bb1fea065a15ec17d0222044c08080190cde31b47fa84750c8909060be80190cde09040898893128215120bec585003219bc120817d27024f041b580331d722eec581417d8b0a0064337817d003219bc9c093c106d600cc23992b08577033c60789f70872179415d4241815e2c0a0cbc64508c635ac6c08d5282fb02bc9a88240815f147c655401986be02bc058866b02fa110c1d780af06be4c1c05885e7051a0ba4388866b10720ebc1af80af0aee05f453280b10bce0a341748711082e05a43358891091a118c8c28019021e012c02980b90392413c63a802482fb0ebc1af85e1015e15dc058866b051a230c18681110216065c275817d10d6399c360809d26ee38a49b24197875e02bc1af857701620a3433582e9032e230c088830d0e22) (ReplayFast.packedGroup 6 0x1514785911b021217bca3c814d1f2d042610a8ca11bde2adc0969226807f19c400c817d02da05742a285871186042c186803f03d6051c0fc8671069a161c0808109099e12ac2494109a1c61fcc3be88ed0212438c3fc87bd0c9e3cd467c8ae915c22b046488ae683f319c400c817d02da230c0ae8545007e0d340808c4d0481051e0be816d11860c340858671003205742a2858703d6051c9ae81f9049e19c401f8492849f0ba433880191c4e133c9c6814d02120b742dd92b927b507e60be816d0ce200640ae85870a8a230c186810b03d6051c9ae803f03f1090633987f30efa23b44fc41f98ce20064626810105d205342498e27099e0de49c682dd041e4ae49fd9199108a0e84912877d0f1e291c60f8e79184d07ae1a6817d007e0a3433880191e2e2f246a2864d1c922c140f590e30d7e07e20f5cb0503d5081e9b3861a83f3211c791822b13b616cc50741eb97323a8c96c416d8ce200fc24b415d8a46148417488c3061a042c2f781f31c59051e1ef8613246100fe01f9323007e4f04089810d025e29c433885451126217c96888b50b0d00fe0be828d02da081c01f81eb02fa0d8c1a6829914e2051c9f787c71b364884267881127de438c3fc875f03f20c0c64f4147807e07ac0be8299069a29c404b8b8b21c61fc480587f90ebe05744538db7099e06c44938ed70a1e106c1cf806d028e240a103c6710b0d07ae0be803f053229c40f541f9899a09020f5d0e30ff21d7c3388587069a05740fc820706061f542dd81ea82bb26bc4db88f502ba26a2120cb2d164a2c340ae8924840f438c3f8900b0ff21d7c3f98733069a07e418188a70faa133c2dd841d270a4f6a0fcc997133e23cc0ae899083d748c40f7861b26ce4caa0b6c66d0a3a24fa01fc17d053200fc538867100322c1475181eb264d00fe0be828d0ce200fc3c28f0a807f05f4538851f025e0a341a691d902da24f423c803e83ef4ae490c403f8ce2006491c8499059600fc0f5c4cd13d105761be839c807f19c400c8c4d0ce61fe43af87f30dfe00fc0ae81eb0ce2006432387f30fee269a0f5c1eb137e06e448441eb830628244f489d518d228aa01fc41d007e22b45b8416d825e11e4338812f0b0e147c538836302da07aa0f7c613205248c20b6c16f02da00b4059823b177d07ae338801902fa0a3428f8c4d0ce648e4538812f23b2269c0f58b7108e630120f5c7f30e6631345c28a152656058491891990b7608bc17e8633141227546fd8a2a82fb19c40ec808d14e2033c097834d019e147c33880191d0220a433987f30e661df43c7817d0faa20442dd85a7192648c411783a103d60bdc9a08635178611a425441eba52e51bc9e2899682fb19c400c89f9099605f20ecd46b019d04764ef8d690b72264c4bc9341287608bc6ed89e08233438c3f8864f0cfe047496c89df1ad226744c18309023104765bf859114c61acc5404119a1c61fc439387f30e661f5440884050c06193c2c5943b05124d0415b82070e4903ce32a898c812f285c4d0408d812e03cc08e808d023203f400c929d226e2c2c5ed91e1218616ec83d84cf063203f45ed913700322c2c3488739050e0db463c8fc905363a344d282f902f205cc70c88071e5d04760798119012e0234143801903b2301c246811c83b3006494e913723c22c2c08e848d03b2192454e8afd16ce07ac471867483b31a4483d82f50e72133c62c859705f1047694e8319226e2c2c1788cc1155a04744c586bb120d065e9b6913481e7025c0cb808d00320c6494e80fd01e60a3c2bb821b052e0492079d29d06322c2c0794197811a190467b85448233006404b8a36808b438c3f9877d0d1e27bc0228c870c622764237835713fd025e00c808d0c8204640cb8643050e18f404b81d903de033c18c8291051e438c9f787f30fe21ff46be8b911646298c5d187af0e4e1d2c676905d241617bc11087f50a76119c72a41ef973204d6740813483b3033c0ec8584832f046404b8019011a190431e8643019e12340f6858503b23a040cb867f0ce64b643f88a7f06921acc44e41d993be03ac8b341979c56302433992d90fe618b434287af15fe4bfc56f413590de4b6208cc08d023200647408291051e190431e8643019e04bc1a68bbb026a15dc21285bb0ce620a43f987d50efa2e641af830122e6282209ac34d026a0d3406788290faa20442dd84cf27b60dd45b780b302d212d209ace810ce61fcc3f887330efa1c9c5cc813502fb11c48b98af1169225845474135935a30bc576942f151504969c58f4c82330f3406740eba09630ca04bc0cf012e0234075828f0c82354c31e904b18661612075c589012f023406783cd092d023600c8097005a023407580fd16160c6494e80f302322f6c89b91450fd61dfc2c2929d063207b41de81251bb636344fb8c8b140d049663c81ef26da3dfc11081f68233006404b801b01d6023407e8b0b06324a74079802f0aee359431f851f1b36371474c801901fa28dc188929d023212cc267826520f5046658585150c960aea079c27d0c22343465e83b681d7023404b80191d0203cc08580cf055604640be8525024a376c2ec822f026a03ac120412593be04920bec1190b0904d6017802d1aa6169c39f935d0475046604b80cf011a416409740f3811a125a022c673190e1fcc3d789ff008a2762046c0970036)))) (q (q (ReplayFast.packedGroup 6 0x9022b9ceb11b5d001600286b5072615c66f88ee91be2378c71d456ba67e4ad483940559b6201541cb83991fdd112633f8ea91d22181422440f3a19203ca2b2c3511d850a6e14d89ba8a771c3c9b384f88a6b147c9a88d650a8a00bc6a2452792da25744a686ad12dd148608e806082cf406c2cf81672541083e28f8c92829f135427f925516e504be2e187d6815f147c1078667268e130495c8209015e04bc0a78f16841f199c01682091c19082e292883b1a41079e10c8d6b041506060f38180837b19b410740a789164b44014828d015602a405380270cce06f49a384f1284236ba28ac6670af6053409a4505804a2c8209ac28d026a3d52275cdd30c620262269c4c7099627b2266c28d07ba1326155841709834d1c84b92ad05c202cc09944bf882e0aaa258c28d0cce12540f8c1f1021a11d4848934687bb20dc0f8c1f1267e0f749a341f185c20b7c0f891a0895734b421f44a98cce11be31f8643288d0f3632485b5079911b62da88f088cf16d421384ff0fc2182a231c67f0f21114e4878e02879b19742e183cc8853412c6e483ec879b13546c943539eb63d741cb8ab8865748bc649814f27f6250c0d486a0861f2c4463f42fd97ee0df460942f7876a417c97e8d61003a4312107cdef01da4d1a075c0eb254506f61468027014e51e45364181a56a4adc30d4135a12e0b8a040d4790ab6020208ec0b3016a180208cc0b704da3222079c31d041d02c633880b1023a04d40798118826b19c4058811d079a19249c181350302195433987f30ffa1ccc3a581bd0b6a11b43d441bd9612214c82a4181823a19c40589383026a0f34067858b0c922a9c43f8a4d153216d413b816109821a446e787dd06560c9492692d91a821ce412c81bd031a0fe431581fd1ae104d61e686710162298432a8466823319c405883cd0ce61fcc39987af0232033c2298525029e08bc08e8353061e4a6c2658134823b060406784530a4a0f3429882f7023a36d44cc93ee85ef060487187fd0e961fcc1e682fd08c610a486f8a948303033c22985250ce202c408c853119260bdc2dd84590faa294c4148355030111b652790de88cf2de45aa85b50c1110a633880b1079a0c0c21444638c92295c52e8a390b6a45c217ec3cd05f9114e1e685310ce216021e6c4530c0619c405880cf0232118c6ed822f08ce11b411780cf0a4a151c33880b1079a03cc33987f30e66263480289a6879b033c2c590e30fe21fec3fe900b0f4e1d2c1e6920b023a0c144218ce7049a0c9c202818f0ba2032c3a0884b109a1b82236c671016226fc87187f30ff61ccc3d383cd2682263a233c5250bb210dc9ae861b20d209ec8d9850e88c714c4338858488a7033c08c83b50a6219c4951858488534e0c5248a4d148616d43278608884b149408e43cd930225d44bf84d308a90d4e343868f1bad0c3e22c83b5115650241a6802d1bd214d217ed3ef0b6a262217bcc93245e16ec952411da1c61fcc39992dd1f964d0208cc5311202046402281fb061e033c3388019023a0bdc5429281173213046fa8c03182a395c21442f7808a07ec87193ef0fe61ebc29d82a9069a0d4c92087c6823b19c400c8b0121c61fcc399811c823301140fd85b9099a3502046d25920661eb2022c03f02320bdc59586710032304404690e30ffa1d2c0228a630532252c0dc93210b210bde2668045807e04643388019008a4fbc624865305fa4b62022c08d0ce2006408c803f136a38ac3278119007e27fc4ce8c2905ee0a64461810100890236338803f023221a404642fd8cfe279217dd43b156906ce26c82fa828f09a48fc41198ce200640a389e903660bf408c8299028e4fbc4d589931b6e06e421241b38ce200640a3803f1c5616d42d881b285fb051c17e83cd007e35a217ec14705fa0f36338801906a62fd45cc8adf0d0a33f45fc4353879a4fba17ec58b028e19c400c803f1c5616d40d9cde521c61ff43a587f1201600fc338899310ba216c1818db7114e43c43ea81bd036609c420286e10e8217440bfc5470b0905de0dc8db6828f13342dc817f06a646bc66f411988a60bf408c84670caa19cc3f987fd0e661d2c33880b108c60c141938177028d119e33880b1150a29fc5c890e3091a1ff451e93b312210466338801908a60464231c8bf0ce2023208cd3ef21c61fcc399803f02310bf62298a5105fa2cc487184630fe22c8c6cc869e88c737949f74453899a16e433893ef016204d2221c22f12a505fe323817f0c4e189495d4439976a4902212c4cd11f10f5e1be8a26879b132c3fa43bd8c7e2fba1ddc49100310ede49e8d38875f16dc753439f8cda33c21cec05711150de632c8cc686eb09645cb435f819a40ba1abd47b23ad0d260c88ea0815b01ec05643378cb234ea180c46d1a990bf6338801885f7114c25f42f99aa20e547a84119823a046217bcaa311fd05b6264835102d90bd63f18acc8577030c7e7429b8b6e26aa14bcc2113710a0628f85ab0bba4f6a0b6c64702da1fcc33986251e2105b63be816c84cb02dc849424f86fa07960f287371aa9090631f9016847f19b4140823f2036045c05b8bd483f315cc276837d126d07ae0e08b0c8393071c0e4831e82fb0ed46498505156210348a1416d96fa1ea20aec473155d051e4bc89e90fbe264a01fc671003205f4146803f0cda14740b682e91186) (ReplayFast.packedGroup 6 0x3c12188130eea0dc636487de848701647b580d71e1e063c6ae80d91ef20fdc42380bb014a17142e486bf1ee601ac3ba8799085613741e3849d265501ae42380a10eae1b2474e8e3f1d6e04ec377400f9e1e01c406c8f79108e028400786c5100d0166038805d01b23de41fb8847017609345fe87710dae01ac27081991ee21f4c778400d80023dd402e8f7b108e03647bc80d301a23dac787800d1eee01dc02c8f7d049a181c1af40599eee0ccc0688f0f01a63dac6ae805d01b23de47bd83f7108e02ec2dd80591ee64bdc1e3842b07161dcc12587631ee24e5c9088ef080b300f434f83c90eea1dcc1c582270ea61d8c123835d0b323902006c0d11e1e063c0698f6b00ba03647bc83f7108e02ec02c842b08622ff41e386031efa0dc47b48247103a00343ab824286e31adc372855d1b0100360698f6b00ba02ec052800d065e1b647b990bf009a0dc2121c84701b23de40698f6b17fa3df41fb80bb08560f1c98a84310c060344787818f1aba029405083810fde12042a38eb70dca2ac47b486931c861e6c26e849d26960efc322802f0cd604e202cc0d11e1e357402e80d91ef20fdc42380bb0ee2090c42e40019ef600042508f7700b237f4121c0d31ed609341238f7d1ed2090c90c40599ef600042508f77108e214436986d50d921de402c8f6b01ae3c3c6ae8e3f10be050c73048519ef600046ae84a11eee21a47b580d71e1e21443534869868209341238f7d1ed21adc1e387e690a303647bc83f7108e02ec052885f0d9a1de4428485f908e02844348e3e894303647bc83f7108e028442f87750ee61b243b184a11ed6034c06b88071bf921a609d885ba3421a2a250c0d91ef2092c1268f711efa216c163849d09422fac778485f908e03647bc80bb08560f2c1e48dfd1ee6034c7b5824d10bd000606c8f791ef6211c0008dfd01a603446ae8f6b10d22ff402c8f7d1eee023c34f8f7290d3357402b8f0f01b23de41fb884701761dc442ec00309c204ec345933d1de1000e02b87750ee21b24007800300dd016642380d91ef22ff49bf8f7c800303647bc8f7b07ee211c05d80a500e2000475b805903321b5c3b8885188560f44428400180e203647bc8f7b07ee02ec05280a3013a000478794c71aba3dac02b885d09c201ac778887b1ee1217e0478f7c90bb211c06c8f7901761dc42158bfd07a23df442dc08f1ee50aee6ae803701b23de442382ba800301c406c8f791ef60fdc423885b001e000482582bb1eed216e42380d91ef202ec3b8842b0796214e8258f76909739844208f76908f211c052884b10a346247b9484b81b23de4424c3991ab9211e06c897c908b168476994991c664cba1b8c33b0d6e0f041b88f690b16150c0ed8f3e908305d48848ef0907314c401240d981b23c3c06a8dfd02f63984417c0a102ea48d4778482982ea3bc2412c14d2341205e09d868b02862c7473048079aba3c3c3efce3f02761a2c377c1430ddd1f4e43d8eb68ddf468473046a782f6398234ccf0f1aba1a2c0a1916d1cc116a63318daf23521a9a28dc3b506121a642dd851b0b52133c11787d321de4d02176c66705d91a6632d83090d322054399934111ae1f7a371c783007d03fe5c2880f1712450407f46a58dc624ca2ffc6ef125d128e2ff84a30bf516b633186a50d4e06bc93c85830a4a45ac2d6858110d607d483248018a860db23fbc91f12e2473c49a47f58c8e15dc3288b8b21c909ae2b0826b25591fb626a8d251c051fae25793ea8fc711cc1b946bb8d763f0a3f0c5cd074d1f766fe8e1319d24c6c70842b78cb60adc94487d28fb74f5446a47d18faa1f361818990811b172c2d8808c8f8f0c647b847ab854600fa3bfc2eb0efd1e4613e8f6a8f0b0c24666477f85de45723afd07d13691cfe2d98d768ca319cc871865117b11ce60708d008e6f28c403747318baa245a397c57d00311c965eb8be50b962f72385c05d00ee0fec36d46ef827629d40dd8b588dc706ec0dc8b5c8d5b006433e80190c5615ec130462b914a18aa280c663280e1ab447244c385d648e2242c1ab2341114e4ef8ddb1ad10dfe226865709861354701845321ba205440b881b0efa1e243d38841090a1404023880106fe400236ec64b1bfd1afe1e8903100cd1aee1cb8fc08d5b06ac5e946a18abe4a3234fc3f30792404234ec70f24691a461c9890a8d131d3416344018dce1d542408401121a208233bc03d00de25a40628f148c9b193447a41a18342068c472464d84ee241213fc9f504ee26b212fd26f04be09fa319c50923ba12d2317c4c7268918b68628c74899b21aca5084cc8c0318044d745ad8b5a412c8b5462ba0e620946d746279b023532312c6630ecd187e387861524de41ca306c01b188d182e15888c10ecd07360e68ce08c1302848f24605814646aa300c277140917ce6dc93f520e515c64178571072e1ad22f6ce1319d20e5470845e59a5e3bfc1cb8efc8bc3384c67483971c29177602b805d1b11169e20284031fa116967428d05072a3a0a2d1ccc31ce9167e92f928d0d49165e4758d8e85f30be47a74591881a17fa237c63b08dd160620c86dc8a833dd42008f7a899b105428744c99616281c4e9856513cd081e772838f251a081a04fc09f087d12c6247848b0962199c14682ab03fe08042a0802283e30a3433384cd03e20a3426442418c72)) (q (ReplayFast.packedGroup 6 0x1260a18e61027606c442d400b88f22d6a000c0a100020124035805f1bfa35740698f6b00163dec0248f0f01b23de442380bb013a02147b4409d80ae063c27e83f700ea091c721835f0e12153a042c001014606da035c13b051a1a6202fc05f1cc201244178f0e80bf01240bd8f0e8093017c36980a1014602943cb8dfd1aba00dc02480d91ef202ec8ed8e2f010a3dcc7bb83c72655017e02f8e610142028c05287971bfa357400088470d9238fc09f800d1d6d017e00082a101ae4862024c00b0002190c25a86090001003607b80128017002c7b9884701b2017c0788d5d0cee1b343bc86cb0e12000478780631ef202ec0068dfd01a63dac024863709f62ff40e28f7d06461c747b84049801a37f402f8f0f02723bc40b98e61009200040058f7301e201ac42380d91aba19dc362874d1ef2027424e82c71eee0d043e5413980163dcc42380d900be03c46ae86770d8a1d340008f79014203ec807889b03c500360058f73108e036402f80f11aba19dc362874d1e1e00047bc80a102ea00347788f7701f6403c24e82c68017002c6ae4063831a062c7b882d11d6d00360bd800c80b305cc778400b80be3c3c09c8eb7031603c402b800101b23de405d88331eea0fd402c80d31ed6018c364881d1ed207d40ed807700e63ddc77880fb0015076e000805f1e1e20cc7ba805901a63dac02b81391d6e062c06c8f7907ea02ec07880630d9220747b4864303b63dc40108f7d1da629145e740638002211c05d806f243200e403141db80be3c3c4198f7500b2034c7b580d91ef20fd409c8eb7031603c402b884706461e4c38292191432150c27d8025128504e600080a101ee0a3409c40f180be0004320863d014204ec8c9868a80bf0004320863d0142357402f8f7301e204ec8c98eb7027e14247308479092903c602f8f73013a0294051879f1ed602843cb8dfd1aba000431e8643108e03647bc8e3f0d8a1c6c11683c707963ddc19d87eb1e823bc42c581791cc203c40288033128a07d479f81db1ed108b642390f680bf029405180a10f2e37f46ae884701b23de41e890f704863bc405080a3014a1e5c6fe80d91ef20f440388d5d00ae02743cf8f6b0002190431e88470276464c75b819101823df41168f71049603647bc83d1108e01c402b80c11efa000431e80a10c8204ec8c98eb7006e017c84f8f7526fe3dda121c0a1014602943cb8dfd01b23de41e88d5d0fce1b3c3a685090c6e08d40f1c49d058e3dda0dbc1f50475018e1508e60801f20e41ae400d90823982000c00f1bfa00347ba8001108e0294051809d1aba0164787879f00c648640f181b71ee5078e78780d91ef20fd42678847017632dc19781e31c7e04ec8a641e3806e1b1c36687510ef20d74216862f085506de2a180251159018e04e80a50002028c0068f75001e0164787879f1bfa03647bc83c707960f440318f7680b337f46ae80d91ef20fd442380bb00b21b4c3b2877523b63dcc0db842b02ea0f1c1e58ef1284a3dda0dbc0d91ef213ec31b849d036e0f2c7bb84af105106de050817b113e212a007c00d0002211c05d80d301a23574007806b1ee601340db921900de00e47308479167506de06c8f79000200347ba80d1001e01ac7b983f5108e02ec36286cd0ef209442168431078e13ec02680d11e1e034c7b580d91ef20fd402e88470176090c7b882731efa06dc7bb82bb1b8106de126875500ba0e84a0c91ff03c6151c0db93910a0a0aee2a1921884e71a8c4a142518eaa000400680d1001e01ac7b98f0f01a63dac6ae80d91ef23dd41fa805d108e180c3038f7d04863dc48be85471c66446423992491eed090e191888d0f2501ae0688f0f01a63dac6ae80d91ef23dd41fa805d108e02ec05280a3007a47c403785470d8a1b34364874d0ef201ac30186071efa45f42fd8f710b160634a548e411ed216847bb406b81b23de40688f0f01a63dac1fa805d108e02ec9f884311eee13ec11a8ef100e606243c98021103a3dc47be88451ed1003e78788171ab900360528001164e497a000c0a5000200347ba86a1071e2f2c827400d8142028c05280d91ef23dec27e8f0f0f2e37f406b800d1eee003c1e383d100c73dcc19d88dd2431003e05080a3014a03647bc84fd1e1e1e5c6fe8d5d006e015c06b8f6b07ee211c05d87e70da61b543ab8779243210b43018273212a135c3b083851ee6151c031400d81b23de427e8f0f0142028c05287971bfa35741fb884706660f2c71786d30d9e1d5c3a693dd09a20e92000cf7b00023dd40068dfd00d63c3c00782bb1eed003e6ae800f01b23de41fb88470176090c21587730da21f9a121c0d71ed63574038805d01b23de41fb88470176029405083c707a2090c7b98f690676091c1e0858b04a21c7c85f87230d921b6498e8e3f032a3adc09d8ef101ea04ca128c33b03b6237479f406b80e2017406c8f7907ee02ec0c7806b0db601646ae406b80d63572121c3c707a21adc19d8f7280d7063c00785bb01b23de41fb88470176029465a8cb700b21dd43cc842b078e0f2c1e983d507a23ddc7b9833b26561adc24e825109ba136c32c90c280b306c442380a106e1003e02e80d91ef20fdc42380bb1efa01647b580d71e1e35740078f7706660f2c215838b0eea1dcc03587630fc1003e7be80591ed6357406b8f0f00ba211c06c8f790142) (q (ReplayFast.packedGroup 6 0x64436d405f806e398406f80e100bd025601b8e6101e201c401b8e610086069475b80e1012a3dec0cc81b710ae09148258f750a82120485680bd1ab906de0d28eb7012a3dec01b8e6101c2001c7b980431ef206dc0e2d04b1ee906de1c983f501cf208424086f10eb6468a003c0371cc2010c0038dfd20963dd40738f79018605ec0bc8f0f1de235744be87370d8a069475b8401012a3dea0d2c0f50025022e000808a828712bc8744139806e39840cf81a500b23c3a08dc8e11de1001e000800681cf101c1ef80e706523c3a078c1791de103be000919125864f32073c0371cc205ec3838dfc81b300dc02c8e60818305ec6fe4085806e1a9a024cd49290e10a201ecf79007a0ce48258f77071210547bd8077057e3df405b92630a8e35740648057000242e402483751ee248640428dfd009a0a0c2bb8372810b00dc730817b235a3c3a024c03d1ef20ce415f8f7d071202dc00086030c0e04e201ecf7309f63de40218d5d10a600ee4b4910d0d3d00de01e8085006e3dcc23c833908524eaa01bc03b1aba02146fe803700923de428685071e1e3dec0608f7707fa0cc41e781751de203643b586d5210103660778f77074a12740b7406b8d42141c02190271dca0d0c9b9930500d50306825803c80d700443e34049807a357403583f310a500f6000803b1aba13ec0218f75007a3de44be83f5019201ac7b9847901820f1c21587750d920122060c06b1ee6032401d84fb008600048fd93ab1bfa0cec71f8f770d9a0f2c85e403d807614342838f0f007a3dcc028913908f237f407893ab20b23c5c01582f502de20a201ec03b0a1a3c3c2838f7b031e357406285411eea017427d8043072a00f403786c50d961b2420087091d6e2864076814d27ee04cc242883114d63dc436d8307129101ae01d84fb008601aa056cf7d049a3daa04ed1391bf9021600090a88007063c06680430eea1ddc00186c90e1238fca168a191bfa09c479f90c11ed501ae4b486cd0ef201ac8084021800200841258f7d0f2a3dc2035c001078e0212024ce3f215237f201dc04900763c3c0aa84948077036401d8f73018202b442492f5013a01ac7bc40c180763dcc00083c70dda37f41e8811b1ef102b60218923029a3adc06c89c51aba031401d8f73018202b40f58b828183010c33180250a6215e49b1859f065e3dd2056c03b1ee602b419780c0815b012424a810f0086357401d8f73007a031403786c70ea21b143a684d302020d6c226846b0ef61e1c0738f7520963ddc0a18ef1015a06dc1bb83fd10c506de7ba8f7b24be12b482741438e9a1b9c852873d0cc24f3a073c049092a010c6ae803b1ee600f4062806f0d8a1d3406c84011ef641ac24e889f1dba3ddc11a83b11de217bc03980e703ae0e7209cc2831ed5046e00083c7079e3fcc30288df1eed03660248492813b00ec7b9800110924bd48158f78807701240008493013a046c01d857d207100ee01d811b06c202741ef80490002124c06c80510afa19ec29e844705624134147828b246a12da08dc04909262d5c33d829f2235027601d83c7009212540aa8f0f029a3adc0c58d5d018a124c04e8f751ef225f41fa88c509023dec08d8b57004a0cf419f833b20d63ddc24e84b90656227c0d4874d09ee1dc420c842d1efa34a42a5411b9eea3de41fa80c50926010c2be89d10a8615e433d8f3f285a1b1436487550e9a046c7bb9249046a20a46fe411b86661c2ca0c889f074e09142e2849d0b163df427a943080773574024849502aa3c3c062814d1d6e124c04e8f7500ba01441a684d30202010c65b93ab06da0cb419d8f7700ee0fec08d8f7912fa2314240848308fe15f416784710ef61e34400867b1e7e472c01d942d050e1b143638e1b0eaa1d340ef87ef0d62145c07384a50751046e2be843e81e30f946fe805102ea2cec778869d24310366024860d092619ec29e927e813b01440249123013a498c28e927f0cca124a04ec09d00a2448c19c836f00021b8c85494770af215dc3088790813b0ce40558388809301247bc80d9078e027206cc0491ef211e47b9884908ca010c6ae803d12d21b1c3a8918d06b603067ba833110a5027623c8f73000202161e886ed1bf90126000804908f202148c8844125863dd42068f7b24424bd44e28377090236bc75b814d093102160248001080e1102024c3c708ca11e408881cf1ee635740008f0f00924bd42048447093201ae2bd8ee48093031401e804300de1b1c3a8918d06b63dd4196902680870124787813b008645447bc404380923c3c09d800103960124787819f1d6e010c6ae813f21ae3982021c0431ee6021405a918900d63adc0248f0f010a068c7bd841b1eea25f424089c4810b0124787813b0002072a035c0491e1e04ec000915880872124021813b0092473478740439aba37f403587531aba37f4021806b87a21b4c3f340439ed635741e8804300e2012478787572432089c0358e61009e021404e8f750296015c75b80d901821a847be40d98236271204ece61027646342328114810b398402b802f01be03b40778eb71de206440608f7d057e3dd419783f5070646343b0835d0cba14642a985370f7101ae0248f0f027e3adc0358f75001a004c01780f9209e0e32035c32f06ba14c420b801280bf004c75b40499aba050c730804901660004154827b2431) (ReplayFast.packedGroup 6 0xcd4137827d0c32143c267803b175600f658f8c9715a100ee1be8a06800f498c01685230b0e11cc24c86450596001c2868619066a079401cc03706fa251c0dc8b1e806f25540dc8b46800f4bdc00386332812143ca128b70800f05bc5b88b85239a453c5d98037000e05e46fc8cf504463812003cef7000e089c69a40379cb639b41118d10804300646424013a7923642007c3051d29003627191c904da1aa2003cd2b1dd60894776400383521fac18f92308003000c7bc800f00260e241a1838f001a0084787803700021434223847b000d000e0018f77001a3dcc19880371cc2357401c804301920e644b4803b07924d8c36286c709f614c43a68089004a0b1c11c8f7a802700347b98d5d001e000c7bb8043081210547bc8f7b073225a401d89c50d8a1344344400d801e0ce41c482bf24c60084787805f002600340a88c9b08de413a009c00f082a3dec6ae91bb1ef203247be83f10a8e015c0018f7700ee010c75b819900263dac303824d06ea4b8c8558f710d260ab44bd40139efa003c20a8f7b1aba03242a3805700423c3c0018f7700ee46b47b883750c063ad2007c0211e1e003c01b80010026054401380f901ee03fa007ceb71eea000c7bb80371cc2010c6ae8039008e003c02c93dc801f011c00780371cc2357401c803d1d6e03840018f771eea0ccc1fd805d00423c3c03b804312fa14340908f7d00c63dec0cc8821002a1ba437881d70ec61d6c1d383870b164bcc2e690ad018e3ab47b5406380423c3c021800100ce40ec1f280631bfa02f444a811a808f003c6ae803d1d6e000c7bb8f7507f6008478784811ef6068c284804712fa0df481d904126f6180c24e86930242018c44f8f7d05a61da2023c0211e1e14240d180371cc200e40018f771eea0ccc1fd8043008e3de4064806f0d8a1b343aa874d0ef2506444f83a700d610b2023cf7500423c3c0018f7700864104023849d07ca227c6fe87650d9238fa007c0371cc2357401c803d1d6e03840018f771eea0ccc1fd80211e1e010c7b992f501ce3dec0d1850900f23de4820937b093a227c3b28753001d01e60108f0f0346000c7bb83fb008625a406486c50d9a47c43a687791c820b1c9f8806b8b7a12747ee8f7c808f0084787800100cd00f601b8e611d6e03840018f771eea0fec0108f0f008600041e380471ef200f47b992f501ce019c7bd40598eb21d6c82886cd01224d3a01eceb7008e3de41e38f75007a01646fe40678a164b0a02ccd5d017a00dc73080e100063ddc1fd80211e1e01dc02180010a1a10fc96180ef1ef6066403190ac807b00f4023c3c700063ddc0108f0f07960f246fe8dc71ee500860428dfd00423dcc0268001010d008602380211ef213f40018f7700860252023c05900ce3dd497a804680cf0364001806a808f019c01b8e6100b23dcc0238021031e000c7bb804301be1c2c364813680d7409c01783431101019e6ae80590006019c97a8409071e157c2b18f7d23ee21ac12c82531ee23b4c7b4406780b2091401b8f73004206c400080671eea1024813802b017204e40ad806b08822f4424a4067808600dc7308047012601bc362824500063ddc1fe800123e210042a38eb700ce3dac09c8079081a185c2c884a3004901e67be85c500c62742033c0010496091c1268f711ed23df403e90d280c7186430980ac80b300dc730817b013900f689c8f7880433dec01e802112fa00847bd803d25ea3dec20585070002110401b80591cc100867bd80371cc2000403380210816141c220805987ca0302010c043006e39847bd8d5d0072031403786cd0ef21b143648067007a3dd47bc80851bfa01340318eb70316016401040639ef6019c0428dfd009a01e47bc89c5007a3dd40018f7707f60ccc02180371cc2357401c80c500de1b143aa83830cba1b343bc86c900ba01dc0008cb5196e06b4010818900c606347788f7101ea49843ca82d91efa446c2a4803303ae1abc07180e522c2115a010c07900063ddc1fd83330eaa0e0c02e807700021b5c122802101723dac20c8f7d0b8a03c4216406780ce037e0628d5c80cf000c7bb803d1eea0fec1998f7301be019c36380371cc2011c021813780de357202cc1a900b1037e7b980031eee010c27d85071ef2025601d8d5c80cf1d443b180371cc2011c0018f77000202247bc840b08820f1c03383a481131d443b183c9058e019e1ae849d0a620094277403d8362000401b8067106610541c48343011211ec01e4089882a0e241a1925f000200dc0338f7910663dcc0018089011615e44248024811720d42774089811610541c4801f000200dc4198493248213c404481a9153d022e000803700ce20cc00183e680cf105428384470712497c6e580078af6124a001c0671e1e000c0428dfc800707140338f0f006e398402c814301160f847bc80071ee60e4c1fa80671e1e03341e38f7b09fa10ac0018d5c80cf02546fe8067080e0f8419440679ef2071402180071ee635744b486cd0ef21b143aa86c90192015c04a8dfd0002019c06f8eb7002605440d2819f026e006c7788073032206540c98f7b1ee2104411e8313115906461fa80071ee601fc00086db048a02e42098f7d0b8a09343488f6b01e30f1c14240df87ea017c02180071ee635744b486c50dce1b240648057000220847bd8509046a08f4778824500e6))))) (q (q (q (ReplayFast.packedGroup 6 0x28a405680a901ae4d4c9e0933d286a2a7a06bc475019a29dc1548544819b19bc9f140c98a1e184c69886ab0cd636e203ec039007a001c246850f0c32184c0018e170aee15f403e82f12432032451480cd08ea035c355883d00021bd41068aa481af15dc2be853f0cde40f2066c577000e00f42be8311091a0bc401b800308f618ec7de8d3126a602a2064c07d0006033a03ec039007a001c287861900fa151431f88a3243101f61008039091a01f4154847b054611ba03ec039007a001c28786190aee15f40148bff0a8a224c0868022807300f4003848d0a1e18642bb857d0a8600fc514807d00720cd2054c9471762149c4aa407d86d600f4003850f0aee15f42a18619005211cc1b1853d091a019c03584790a861312035c6450f6a4f8a033c2f1103e3012030c03d000e143a026cf3d06463faa01ec57d0032000c29d85770a0e186c08e8dba805302a40148219005602ac1c4803f11de234c12788ae806f1cbc2be8037000e37442bb925f086e000c01e8067010e01ac854801f06d21044a3a83c5157e125c01f830d1a7e4a7443689d2807b00dc5f38365000e10dc6e880030756125c2bb83eb082214f455f8369067636f4a4c925f099e4b6c01e861b18e644ec0308369122e0b043378eb90bde230a01ec57704de00fc48b866f05d200ec01e4037800601f2003c0370a86013400340c1852e4fbc4df40078a1a15f400c857d019215dc30d80070006123458280c10c3600dc2a182a30d42047a060c0c113a5032601b85430aee15f400180d70c2a500c38791ad0a121aac8e688cf02b2054416e80cf1d3203f426489f681830d643fa40bd80b61ae201bc57d017a15dc01f8a29003200dc0e381b1000614340ac80c11a7e361410386ba81831c945f28b1f290a2b4205ec03f003200dc94e82e902aa48e205ccd6d1f26089c7a240ad8cae1974628403d938a00f45f24037a39a00da04ecb7516a62d1c0d98b2e81273ea47ab82271b2100de01b850d0c3500de2bb8019000f000c639811d0395000e0018437006e186c003809302ca0fac1da85430aee0d94a3581c90afa16ec96081b1007e28a404e89bd142626949db89f6813b25c432b87f68127001c001851f0a8a01368ab8be6806f001c001851f086e4d748344007800e147c00180372182034c2a28369010d00de0038003086e147c9ae827b000610dc1f583b51ba21cbc8d94007800610dc30d8007006e0fac1da851f246e15f496085bb1ba215dc92f8d4f09f206a402689c50a5a00fc5f28bb715a101362b882a50077332c2f081750bc900de001851f000e15141b0857d086e186c6e8857724be51ac1f185ab2572099c01686e3007628a2003c003086e4b046e8854320be2f9c02591b3010d000e0038201000e15f4049851f28d615141b580370c36000c0e484968007024c2bb851f000e00741048545006e0134028801f28d603745b880030a1d00de003851f0a8a01340288577003a082400d861327b614345b883b902d1001e2be8007138a00644e989a913aa00dc021cc29132100de049857d000e15dc00c851f1a9e010c30993db071e476495c89d3007e07ec32887f30ffa1d2c4d489cd13aa27142a18037013a09d42e791af0bf214bc96c89c10efa23dc24689c3089a11a41ec82a30fb902764d490f3241617042a6897711ee0ba47d040438126186c2dd857d000e00644e9803793521f444ea4007800e141c01b80930aee147c6a7838f015900de04980070a0e186c28485770a3e51ac2a2803723b2037418f84e503ee0a0201bc037091a14d201bc57d0126147c2a280070a0e4b04284946b092e0bc41b184730f6a147c2a2857d05e215dc01f80371451001e2be80930aee147c6a7838f28d602742ed86130a1e072424b80ad007e15145148bfb06c611cc00384b5034a02e417887b5008502e62cb890700da323c8bb8a06800f147c2a2857705024ae490c851f0a8a0d8c01f85db0aee51ac17887b5000e059a056c5430546047a04ec0930aee147c6a7838f2462186c925850d013a07bc1df8545005e0aa40b78c74813b147c0498d4f27b648c4620809d229615dc95c857d071e51ac7db80ad0a8607a46ef895705461cc425a866f01ea0b72056c51f1f6e3594246841d267a4f6c2a284590afa024c2bb803f1452353c9188c41013a452c95c80ad06ae03ec0ae804305b902b6246851f0a8a11e401f8a2927b64ae40fa815d000e0b7204ec92d107a15149ac833b083a0dba04acda907fa3692049c093003a065a049c61527b615f400c857728ce024c28f946b251600fc2a28a2906761f2c1b7870f26da4da4246847902ba00b40038fb081271854918409199b23612044c3030c9e1f543398db710221fcc0d884cf0efa15dc6e88b8b0112278c2e589e0811316cc0dc8903091a27cc79b8a02810b269451b8303137901f621b85430aee0fbc0258e3680f301e471183e680f3388c8c583ec80df07044d6406b87d6450c033c0d3220d018e29284a680bf135485740598cb21354226867f0c96352c8c184631012364c83d818d019a1e2c1fc8259291a121a023c20d0001010e24c9263006e203c8e6942b00770c840f240378076498c023803700860794137827d0c32143c26789bd0372247c64b8970808f3c246a1853d044619141658f12807700ec021c2cb0a7a191201dc039061e) (ReplayFast.packedGroup 6 0xd62718035096e12cc0ce863b0ecd00d62718035007336bc00c403589c6104c01c80350142189400c4035a5ae138c5c4803519c64fe201cc4e3276a006201bc5bf0fd900a60a7868f025d001e13b88b0800b0c048c740038afa00640028003007215f42bb83211451000e2be8037007203f40018577145202b47a180071d32279c51b80291862159462740298a2e02b47a185cb0aa227dc3dc864b0f51001e2be8037007203f40018f430aee28a45ee8b8d173a1c9428b85b30c961edc2a84005807215f44e98003007215f42bb8a29015a00141be8b11189e172c2468b4712aa454c5774005807215f451b8003007215f45178577007215f451480ad0a2e172c2a887bd10321ee43e08029000a00dc0018e991591001601480390afa18fc22c8037000a15140018e99069a03f422582bc800b00dc1548d83005200e42be803d0a86117c02a8643000e18ec266800500f61752002c4b70a0e001201ec8af0ba900e601b8577009a00f434080030052033c2448039171e337c72f4039805200dc00180cf091200e202ac037000e000c7a08d4d0a1d013601f80290552389201ec029007a116401f85431a0500f60148037000600f424480ce807b00dc0018b9f160a4c9c01cc003006e3a8c01c8296805300dc001803d005217f43978c6301824c9c75180398112025a014c681006e00f40148577000600e43478e46807300dc001803d0d021cbc2bb87f50c8e00e46268679009a1fcc1be947313b10136001803d0e5e1a042bb803725b216cc60a8adb01122cb201ec04d0afa00f42bb8039005200dc0018a2900aa2f741be8c4e80ab28a428b85cb013a46945148eb31d2e16cc2e586570c961b7486187c50606058c39f404d8afa15dc01c803705fa2e3201ec57d007215dc397830e807300f40038039009a1864287404d809a15dc772861a809b00f400386130a1d00e601e8037000600e41f883c30152184c2b7934d07e63fea01cc57d0aee01845148039027600a401e8037000e000c02686150c26019402b8077175a01ac50f807d00aa047c53c80b302a6055c1128249041a348ca468d0a80fb15dc1359351256901ae2a18f17256a079202bc007009a185401b8003263200e409d8577007a13ec7da8da51e723fdc0598094809b00f4003850f0afa15dc0308a29007204ec014803d006e001c001841b1c2e1864032806b00ae01347da8fb91f7601dc5d680b300fa4ae47b6820d04ae3e8436d81530dd6055c76087391cf501f67dd8f950b2a01f2026c06b00ae001c30c80650006385c2bb803d0c06013479c8f3b1e7a01dc059824d044e089436f8f091e261e7484b92b91e623c6434a8e86809b01ac0018e1700c215dc2be803d006e01347fb8227044a3d8c7c590971fd20c8c274404d80d6001c30c80650006385c01480370afa01842bb80390276180c27d80b3009a025604a82251f0d025695c8f991c861c2450c822706463d7c84b8fe4809b015c51484fb00ee089c112804d049a025436f8c610f3a02f2026cf651f1a425c02684e8812b01dc02b8eb3049a172c36f809b0f3a1e6c061809509bd030e63085cb09b902f6759920d012b197426c85d30b2616341d185550e6a2fca035c0070c32000c70b841b00c200a42bb857d006e350c6d58da5175a01f42ca8d73257201ac0f2407d9832318461883510735019605e8d43019635ea030c03d000e019403e80610c2618640548095017b031c0628f1e815302a41fe84051ff102a67fb83ff1ff9025601b803f00fa018405e861900ca015c01c813b0aee00f400384fb0152025479d8f8b1f72425c7f4818d06461e4c3828a18815300dc01f807d00c202f40328007007a00e43098619000602a40598f3b031a062c7e88fe91db60b1406740bd80e201dca1a8e1c8153089405482571f7502ce003818f032a066c0cc8ee71e623aac07a9360815304ec1128fa102ae054c0678e7b1d820ab4a46409589f6001c01b803d007204ec01f854300ca01f403086130c3202542bb80a925721fa47cd943505d2019a054c0571f0e3c4c7b68f8d031e0934a1a91f31c01025602b8fed1fde3ebc7998ff10196063c12691ff0e0a28641918fdf1f8a429c67f407d806e000c3b74065806e000c3b780071a8600f46d4818f006e00fc2a18d9f0aee000c30184fb1b4a025403b80650c321854796834f256e369c6d58d7319de22cc6b180c304a602f2032c03d012a369401f85431b3e36a40038d430c0613ec6bd80cb00fa369c30d83c904d610bc6b1877100b60924032407d806e00fc0038d4300d750d4677817b0552342a01cc57d092e00a62bb803d000e143c7728619007200a403582a501ba150c0f2406ba45a0002014c577007a001c2878ee50072186430980031c2e00dc95c8f9b005211e437c82a500cf384c7e685dd1e4e3f447d08fc507fa063c8f940298afa001c01e85770192143c01c848d0c3200dc0018067005200fc2a187e901b211ea014d3811dca1234514807d015a00a49e080a90a7a0dac239935300d60b6c06640678afa001c01e85770a1e3b9401c848d006e01f49e0853d08e6019a03ec543255a50d423d80b302d61ad201cc03900fa035c06ec2a32781035e152807d8aee01f401c848d01ae00fc3f48d0301b318ec321845d0981035e2be8007007a15dc03e80c90006143c01c848d006e)) (q (ReplayFast.packedGroup 6 0x22400c80bd05d60a342bc80c70556032690c80190cc615ac8488475106d031e00c82eb0af20a3433181ff0a7e15aca2340bd839e006406385f30a02022400b867d243207ec05e8077006a3af40a08f1a818f00642bc8088818348e43d881bd042a1d72044c01911fa00940368017011209f401a4089802e01da041c0170b0501de13b8a1a80d709f400bc0190cfa005a02ac05500d501be33184e680d723d40e088fc80ab06e468b4017803215f42bd8663002e01ac2f9805480d702cc02c40558032198c2be80170c3e015423991472431015600b806b2431005e00b841b00a901ae00c857d16710166146880d117a130a00bc0190afa15ec0358663002e184c8398daf035e497c283840b00b2123c269883f00ee0a342f38083020220340a6810f0216341c171818525724c2c2258b93087635a458b8c9900de27b2041c019002e184c6d780590cc601dc41f848f0af6497c2be806b098604d459c91e90106012c63a408389862ce431640778032016400b861320e615f403b814d299e0b4425f407780b2006400b86131b5e20fc0ad857b0be6186402fc2a92431016600c857d0af602b402c405d94f600041128d8680b300642bd85f3002e184c6d785070c32486424a80190c2636bc83981af0afa198c47388c0802f005c02ac0190af601ac08f80190cc6167a00bc0190afa198c00b8479053e203201bc1cf1a7900a626a867f00520ebc01483c70b6e108c02a85c90b8e13ec32c84d5098e00dc301869300b213bc466849d00be06ec0df81b500ba075427b8cc9035206b41848cad0692329a02ec411082a3344667807700ba0ccc5e3405f8d2613ec02c84ef093a00a41e38603119a18842db842300aa17242e3865909aa131c01b850319661e8c3d287a124fa084c37f876d0f12402c208841502760f6c83b8e9f19a2333c185805d06660ea43b2876b0dd61b8404190a5090d016601483c7084613ec26a8603087e334a02ac4d50cb21f5a01bc6030d26162c2df8d93006e23344c28cd4806f335c2228cd2805300a406684c709aa196433f80370c9216d4060907b1b261e8c18185bf1d1e01545ba848f126101562638029006e16d4324837909aa196483d83031b2616fc33f80c10f463a3c44b8059167900de014805f098e272c2138037066e0c0c5b14029818e015426384d50cb2032401485250012034432485b50112364a068c0c7019200a402a80090a4a017c26389cb084e1fb4044c5bb03a6082c6e640298052017c068881511aa2d8432485b501122d3a068c02900be131c33f878f018243d462d40c9818e015402f86030d2613ec1da80c902fa18fc91789432072450a064c3b50a4a0024332832b0c8611643ff8447056236b2063c0550052017c06684c70d2613ec5148525018e0ed4894832b0b7618ec32184590ffe106c3f640c7819a131c26a86590d2603243d1881520ee296c32485b50112031c5dc40c9819a131c33f878f018243d462f402980be131c1e680291395017e02a80c90606033430184c709aa017c2138029006e1fb427f87a30f1e43d42dd80d116a6083c5ba40d18b7603442bc8b6a81a3083c2bc8b4e80bf032418180cd0d2613ec02f88151ede015c2bc8b1880bf1e3c87a805501920c0c06684c709aa196406888f71d1e06ec02f87a120161a5c2dd8b13041e2c6a068c303061214c434984fb00ae15e42478b19161e170c1bf40c9898e135434d881b0f4e115419b84271351015606484c700aa2cac58682550c92109c23140c981a215e406440d1819a131c30184fb04b60cdc1818b2e819b131c26a8448819319640648b870b863c3458640c9898e109c014833706062cb2063c42709fd030e3bf8f47093e29ec8138ee50af22992060c64922d102761d084d90139020e04181bf030502f6489857d0af225944b1865f041a24ac13b82290e261c9c9e3899a8053109c32c84d5005102ce24780af8af602b617581f081530cf43f140a18a3a07ca04ec4bd2385026e0d69410801317ac00440978c86042204ac031069502263418ba480fb014c59d407ba64241e469b406b8afa0092032c27d1f390186399844280af2f145f28ad1163e01560e087da809b187474a4049844a000201ec3b51b4100e628681cc806b19f46ba400d990a0c0c5bb4005803200341b384e30f9e224433492d709161244002893b170221ac01a8579004a00e46d982eb023d00e6006866906ce2244271848b25ae1f3c002893b170200d42bc802510d60bac26188bd023d00d600684e306ce4b5c00286690f9e24ec5d74005a5ae003444883670bea00d427191bd274610cc0028628806b003427187cf260e29ac12f800d09c61f3c8de8367034e12dc0d08abf00924c1ca2e80a1025200d415482a50ac2486201ac579004a069c0d08c74801b4b5c271800d274600f401c80190cc623949da804d0c2e10f445081a70069013600c848b001a138c9d188e5007a15cc02685830922198c3b3867d051a02ba026c1a70a66504a01ec4e3080e10342b4403589c608c42f8400d806a2e04271800d14d619ac01e9235083a0a941ee403da25e0dec2718a6b25ae1a343df400d803200d4335800d092200f42ce8b810c8a118433e9347255a0aaa01ec035147e4b5c248848b06f619ac001882b170212240688be70cfa46743069347003a15aa01cc4e30071) (q (ReplayFast.packedGroup 6 0xbb2035c38d00f2047c1f08a9e8083199c0f8808909220a3400288c3061a05348ce85df05c63d54120818528724b94841936904d203cc0438cfb03ce02d40c384b700d60f1c17b852102be01bc2f682f91fa6093443b80410b4e4252035c441023e057a02fc1cf0179016673a8ebd027e35d2023c35315720e646324037828a161201acb5f12cd00c68f08aa918a100962a188bc80330e341c78031043d005e2c485850bb22e9a002c019006a0eec00282eb22b9001601a83bb000a0064331848b006e0a3400b84c316660f740de90432835005e01a83bb003200dc146848b002e198c0638583004a0164448844f023e141c6d7826b095238ca01bc037008e013c01a83bb0032198c245801716662b4c08a853f0c1a160c01280770aae4ec408f40478182005c13040378182005c1308019006a198c3d983bb13f6122c00b81fb26a623dc13e864d00fa030a01ac06b0362006401b82ef0cc6123c00b8035051a011c2c1802500b2017c17191e9029a48e45328077023e023e8c58a9e80ef157c8cb8dae80df29eca50849e80bf0064331803705de123c01a804700b2009400b8583051a1c4403581b1042a159c2b0855b023e41cc6d79443087e230416a83e908be17bc0ad4047806a006401b82ef0cc615e4023802d0ad60a52023c037006a29cc00c82ef002e09f433185790b3e0a34035848f00be04d403e81ff029a15ac16f91e9008e1a8c0378083023e10fc20692ef076615ca037ce7502e63bca023c035003200dc17785790cc604d40a6828d03fe15ac16f883d23d214fc322848f00fa29cc00b827d00d606c40238daf077a027c1f385a31b06376202fc019006e0bbc00b803504fa198c2bc859f051a1c441568047091e04ec2618169029a3d540c282e3048209a42b592b90a8a079c78b84f3075a17ec9858573077a02ec64780b90126094c02f806f1f423bcc201834880df09dc4dc405f9ea616547d182271b15017665c9024806b01ac0d88019006e0bbc331805f00ba00d4148810b02b60aac04d9194806b006401a80b7016a0c5c8314035806e0064177866300ba15e42cf805f018201ac09d8017006a150c13040358a6209f490c806f023e020c7cf8fa1006a3e9419780c526c60f1c1e88d831c1101be21f82b1207203541f484f10f921e0a02ec05f099e006401b82ef0182011c331848f09a6005c2c18025011e0404087810b00de0254053841b01b64864150918510d6112c5e585bb00ba27f403b40a784fa047c90c82a110d50256055831b0b0101be0478017003200dc177858300be0304331848f101a0db45ab8641054216047349219158e01ba047c017003200dc177858300be01ac0d880a70d5901de26989ed08d61e0435e860f00ee26ca02fc037011e006417788e50182005c12f805e811f0064472806b036200dc17786630afe056a035c019006e0bbc00b806b004a023c2a18261003201ac012808f0a8615e42f9815f0985023e00c803705de01ac0128579002e198c13e80831e3606840aa81d10e423474044808f00de080404a405d89a61d7c233805d13d9029e0ad841711b5025600c85a90d42005c33185790a7e1cc404a87ba811f0064177801705561ab432085450b0501ae00c80370cc6123c00b80a7011e01ac0d0815102aa20143908d1d019a0344064876681a3006401b82ef0cc6123c00b86a31eaa0304068807d0d5a0aac160858281a3200490c40cd803200dc331848f0b520326044857900b1023e04788331b5d01ae0538019006e0bbc331848f002e03242c1805906da01ac734860b1995032617785431e0e332c06d8f1b044e34f2053c019006e0bbc00b8663014e167c6838d95023d029e00c803705de005c06680a71b2a347408f855f0b51029e00c8579003200dc1778017014e006401b82ef195e3c9465880470cc6123c26980c8819b006401b82ef0af2011c331848f09a6005c14680cd19623c9465780a7019316d41aa874f13d9029e13e875f1e35011e00c803705de198c247801713a2011c14680a70af2016406480cd1e4a03441aa8b6504fa41f478d40d184fe24e2066c8d11b2a357a064c0170192005c4dd40a7806e011c00c82ef002e274433185830b3e09f404480a7168a22645b6837d1f423c9c066814d1b1204d41138f50819b0a3417784c31d0a07fc100853f026a05cc53381711df9029e05380cd03823c6c1eb8600819b31ac1be8c428193070450d40a79f423c9c0e0807681130bbc0a88155026a130a023c017003200dc17780c1011215e44c48047144d022600c8037002e274424784d3011228144fa844d144239345164089802e00642c185e90b59020e7c889d0806f029c8ae803680d7388c3564037806e029c00c80830af2009404480170cc623cc34281cf00d61a9447485b50c92131c3a7406b8182000469e822500d63c6a01bc019010615e4012808900da06ec01b405d86aa0172060c62b0031020e04180a7003217cc00b80c1053a0982060c019014e17cc00b827d092a486400b80190cc6150c0ff82010a7e191422d845d0e06413443c8de70ae5029e00b801905d6029c063857904fa032491c40a7814e125205ec0551a0d029e00c80170b060a3417580a70182006414682eb0cc6005c2c1839f20e60c540538daf004a299420b88e7232e175c09188c1023d02264d9801704fa) (ReplayFast.packedGroup 6 0x7424884ef06ee3e9a00ec00b051a23dc1ee84c101f2016200dc00b1396166c0fd801b1a82274a00dc00b06b209e4473866d0b09002e00e82a5003a0a8c00586390cda007a005c00b003a0bac174801b003e18fc019401f803a0bac00585450b09006e00d801d05d60ba401780450016007c14680052686184c619823f0c4e00dc31f8575058600ea01bc00b003a0bac174803388f6125a017c02f00360074175800b0565006e00e82eb05d200bc005801f051a00149a180030b0a19b4619803307de00dc30d9369239a208c06982e70a1e021c00d90fe806f155c1db84968067011c022803304de186c2b0822114f100ce4838a1f239a1c3c5d4857123ce04f2017c01d05d60ba424c401d803a0aa4017800b003e047c00e85a5231617b48a8817b1a0d00be005801f023e0074019802f0b4a462c2f6817902f600dc7188d06806f3bf477d83951a5d00ce005801f023e0074286802f02b647a4047402f85520072015c5850006161a00ec00b003e047c00e802b005e017c01984370b1100ce017802b003a002c1469239008a241c439806d1b0e31e4089810d08ea00da017c02b003a02bc015801d0016007c17c811f04fa00e453d8d070ebe0154245822726be09fa015c01d001648e453b8544803b002c91c814d005600749a185450aee0902015c00b003e0a3408f830d218a17b443e923902aa341c05f814d0bba001433384911eaa0b8c84192e504ca467c13484ab088229ec18e8613078e061c7e985a721a10076005801f051a047c18690c52472053414c82f9000a16142c486191f2e37bc53d9479042a156c03883ed044e01145f08d8680170074005802b001600bc02982031672123c05482930b0900be00e800b0a8600ae0a688c2801700ac005802f051a3c2c175873a805f1474336828d1e1600bc2a182aa805f11dc5ad402b801619b400e801f051a0014017802b24720144076880d08ee191404081448057007400582eb0b1201a42ab802b016a4d9c30d843526d604ca015c01f003a002c1758589051a19b403485570a4a025403f8dc11d4a00cc30d91e90055025600f801d001600bc03485250a2218fc33682eb0b120d340028095160a47a425c8117093210dc22980451446049c04c4095803a002c03485570c7e0bac2c4933d000a186c8ad849909721c3c61d4069851a002c336801f003a0b2488d82eb0b1219142ba861300d211cc42a406985d6162400f801d0592002c33685750bb2178c146864522360f1422c8496805f0a8c029828d073e399c101402ba39a15c2005c02b0b0600ac2c385430a7a199c00584c280570074015802f0afa000c889402b805600be05685848057007414685430afa14f400182ab059a01a4322401d80560074175802f0b0a161c0018498806714a419f875d101900be336801d05d600ac1468005005e4da4a2c855b0e761912017c02f003a0bac015800500660b0c972910f012a241c4de81b90669025600292e5221e51e401f80450b12025402a8334812b37443ca90da806700bc146866d003a0bac015800528b220ec2b0855b04161914019861b1d4a00ec022843700d311cc24d403b920e0214517806d1b3a365c2ca8d6e806700bc146866d0ab61914225800504162c1410a801d05d600ac2c4803f120e21cc74d8ac304c627da017c2a3003b00ac1468005003a19b46f782e1042a51e40198123005e0092019d11b055601443ae8ad300661474306402f9586105a00ec02b051a00741708667005d0076015828d003a00be2c2858718fa000c45482aa803b0904146866705c64cfc84b801d055611e4569402b805619b4333802d8b0a161c63e80030532124a015cf5505d20a341718269000a51e400f92e504ca33ec8fc815b02220144406810b223602843c180330c8a025c034802b092215f4223803a8057161c013c0030925007e1468005003e0ce42fb802b005a009c1748f5505c651e413485ef2551009e016802b003e009c19c85f7051a46248cb902715ca014c02884c3170a143c24c4027867217dc1468005004e006c8c4926304ca0b9c170856d05d6246c24b402d8056007c19c85f7051a00b401792eb012900be19c85f7051a00ba016c02b003e0ce42fb828d005a00be0958ae500a60c32016c01f06724624931904b204e0254052851d22864daa015c01f005a00ac0178095a31202d4099402f867217dc146800505d246249318265159d00ae8c483390bee0a34002826505ce08541c6401f8136007c146802b005e0d0c0a28345040e025204dc005013609941c4409b871202d404d82eb05d217dc24b80a72326468407440a7871a17dc146856705cd027e2bd838c81370e342fb828d000a413c2ac8567156e37bc0d581190639025633385630b0d0226a2a8a2880fb001418c40799a3627c4645407780ee06ec0dc8b4a80ef24a40e0895880eb09dc4d8407380261f0c918405d99760172037c06f19ba00144268733109e01cc03a923f10e901c6336927f068e00ca037c84f10e201cc03a800510ea01c4248806f10cd01c641681b910e201cc038807710ce122c430886509960414226846b0e02060a03bc00510ea01cc03a806fa4121bf4865923f109901ae69f818105bd010614680050cce07c405984910112010403e8a65026a14541c691e9025a273408f937b0c2601ac30281dd255a)))) (q (q (ReplayFast.packedGroup 6 0x7401c802b000a3a0433987f30efa1e3c01b86730ffa1d2c5a0827f064900de338801f007e09f4002800f0b0e00f400a8041045500ae01c801d007e007c0028671006e19cc3f9877d0f1e00ec013827d135a00140078587007a00ac00a8041869a2e5453d924f002602743004027803a19c4013403b800a00dc007801d135a00e400f80410aee000c5918bbb137e25d4000803b27110106007829b02da26aa01dd0e30ff61e9c3f887270ff21ef43f9877d06a211a43188635136e26cc106906d22f6232201cc7ab003b02c400e40378c9e1954530401d803a260a019c11f001d00be2dd85c3011100b6210800e80530d540074015805a284c01b89eb001e00bc01c813b000a28542658033007600545a18079169e15ec559849116a200a45a540158cb6132c1aa830512324be43a287470f5e1df43958c8b08e211a408181070c6218d4228853905724ff40fe80148077002c4bf40338072002c0198a57038212445484033801e00bc1aa8039006e001450a803300561dec805910b1686001450a84910d362d2a019c4cb001e001450a867f038211b400784911872315c03c857b18a900be01c8037005e2d341578033038212446294033800a28545a6800b15260c143258d5925f21d143a387430e661cac8058ce715ea4d04666803318b500e601b800b001e00bc0028a15007223ec4d8800f006e01b4005803b17862a1c0dc83550ded00ee0dc800f006e01b40028a15060a0c9c3a386f3029204144f5403995262d344ad8c23060a06e4082806d1baa0c9a01bc77f091e122c0078005039e13bc03b8f2b26ae2542017c9b1000a2854005802f060a440a017c005142a00b40178a131422302c2bc8a0c805f00b42be8a12805b002c058802d003a2a4a016c02f0c0600b2017c02f142100ce11785bb0b1e515462e402f801625fc03a8005142a193c33987fd0e96482c4d8402d80162844001897f000a28544d88305182e282a00ec901003a0ab405880cf0caa00145b4802d16c2376c11786730fe61ccc9a08ab4805b007415680b1000a0bec5b4401d855a02c400e8005144900760168305055a033c32a86730faa20443f887fd0e4e1d2c192824d080a0c142c592f9031e032c00d90df0ba1006e3a0879d0036007402d82b4805b19c40bf40179f82003c4008fbf072a3612007c017001e124400b802f138a23dc0058005005a00cc2bd8bd916322b2c53781b900f500ce0058005063213b40418064805f1dfc00b400f801626a400289d5006e25dc32d8305005e00cc4e8827721be37cc0078745178216ec3999455045e4d044cd403792ee00dc47b81c3123213544e2403792ee0c1401b802f002e123c17784d30af6274413b827d00b900de0178017006615e411940338af6005a017c9cd005b005c016857d13a226a400289d50f9a302a016c005139619244ea800b12ee27144c8851306120a2432b820d0f0a0adc394872d0fca1ef423e8554803f002c0674017805a26a44e980050016005c4e880030aee19443fe874b003d005e00b90e30f9a36fa016c00b03d900ae4d684cb140211a200fc97713aa41fc4e44015833201bc00a401d80de4c7200dc06f0dc1004e51a8277137d002e009801b0016271417488f7000a26a402189d48037004c175800b13a5005e00289d48027002c00280130036271400e883b003e082c00b802b007e015a00fc01b000a007c0a3801d2472007c0a591df006e004c0178f97271e16140168544803f00dc00f800b051a007442c801b107648e44e28013000a00e40858111029a00cc2498c8f01720b5c134826525ca4e34015886b010e15842ad8215028a1b04049807117c6094c03383ed090201145d68fd68073007c005801d10b248e40098039092d00ce00e9239002604440a68032805f0074005802f11ed00de00f800b003a216491c8013006e044401cc475021a126437d802a806f007491c8013092e05340029369002600ce7cb802b0925007e00e923900260c340898496803b004c00581fb003a080400f89d2803b002c4e28013000a00cc0158057003a1942019c01b001607ec4e28205002644f42bb80830452274c38c8653257900be00d883b001600cc5559071005e089c7a28f4d05e63bba019c00b002600144e989d502ee264200dc28d002600cc0158def0cda0b7c0d5800526d20994913831d04da48645e58f0b0b12005c86d801a8067002c4e28013000a015c3298673003b1ff43a5801c803f002c4e286530ce61fcc3d789cb0b0a16249b7866d01d6273a00ec9a913aa272482989908027199c1468005002609f4387857b003a48e49b4882505c1007613e86190e1e0a34002806a8027001401992e504ca002c00e88591396199c14682ad135227544c8801f03f6299400990f10e8a1d1c3d7871526de08a410282e3035646dc913824504da3e4c7d4823703c21c7c38682111016151c1c88fa08027002c041801d0af6010400289d505fe21644e58667051a07ec5329097011a027c1718001139e06ac112831f002500ce00e866700160a3417082df1076007c89e826b0096013c8f48991005e020c30d8717153d00be7798f9305e63e7200fc00b003d007600580050afa09f4041801d28f2223c4418f9c803b15f413e800b0106007400fc15f247100762bc84b10cce002c1468005040207fc29f8a670c8a) (q (ReplayFast.packedGroup 5 0xe8425d8014812b00ec0178081002616c402880590a561f641d08015002600a40b08ca48127014c04987da810300bc035c00b000a01c4001803b00a60154027802b0126196c144857700d62472017c02f00ad01e6002800b005601640138055009e014c0498c8c8073002c015400d801a00e2017c603000a013c03a80530b5e0144005802b1d2600bc11786c3007501b60078fc080d7083404340418b86021a01fc06b007e1344020401d803e0072007c395001d01a61cb800e80cf0e64007404780da003a00ac3b50029006e19e801a806b011c01a848d000a002c025c0710632003c044915d00da3612023c4cb00b100d601a8047009500d601a806900ce134c1b2813100a2116491d80970d1e15dc04089c7010e0e84729830300f1011e01a84d300ce01a404b8365026201442df80970016025403c8d47008d00d6009809700ce134c0348081001601e402386750a361acc01a80510f5a044421c4097800a131c01f4047898e011a025c4c70095025602a80938382014a047c005007e356c022408d86323e72009c013144500be009802e8113004c4834031802600c2006c013001900d600980348043004c010408580260212043c0131451020e0098fda8103004c847407f8026343203dc0131a6501e60098e6480ef004c585407580261842039c013226d01c6009929c80df004c97d406b80263112034c0131cdd019e0098c0680cb004c55e405f80262dda02ec01313cd016e0098a5e80b3004c4fb4057802628ca02ac0131439014e00989bc80a3004c517404f802628da025c01318dd011e0098a9a808b004c5bd40438026306a020c01318a100fe0098c70807b004c61b403b8026269201cc013160d00de0098aea8057004c4c540278026281a011c0131869007e22c8014803b12cc00a401b88ee2d5a00bc2770e92437a009c00b003a00fc0ff801f03b219c400780171776150c00985770006290400d86130c324f6c01182f1039e000453d8d070bfe08940394023883e181411d401b840207fc011800f054e047a009c01f0ce2161c0098975000a26fc212898e8027003c00e801f002e19c42c38013172a09f401f867104ee00aa009c03f172a151c13e8671000a162c93586730fe21ff480587270e96009c015801304e209d44c483051086339c97c84050ba2063c00d402b8a8629ec50f82f1083e123421f4027800a2de452e84251575005e01386710b0e007400f80370076009c13e802b007200fc002800f0a862e5401e8a7b0a1a0c646838323002d00f600e801f007e2e542a18039006500ee00e8027006e00e401f801f0ce2003c21f85430b0e2e5408f4037804e) (ReplayFast.packedGroup 4 0xc003800b00ea09f4004841f05e202140464009801601fc01c805300ba015c0158305005a005a003c015000e001403b8085001a001c00280130c92023c2dc8042800f00140058015000e00fc027805300aa32a401540078026192401a800500ee005400480510b620214005808f0062001c83d4009800a000c00a80090b090056002800b00961234001400d8cfe01cc00986490006014c02e8d5b05ca015424680888013002400f80150116005400e400780aa13540134003805e000c01a80070046017c3258083000a008433f800d2049001e01d8035005e01044d68005007a09dc01b804d000e43c42dd862317b61d1403093da808300d401780590c9600140228065001601c4020805a80b30014017807700c500ee002805100de011402c864b005e16fc01a806528ae00ea037c02f00b2014434080638c9600d404293ac80b3000c028803d00f601364d68035005e00dc0378277009a001a020c65b00b2010420740598cb61a14401840f219616ec2df934100c60142001c00500f201dc0018013005e0164014803509d500ee005805a80730014027402f805e001403f8073009e00ec013800301260152017c095007600bc0028081002616c4028868f0d0e016402780550052025c95180870a26195c01c9179004d00e61448038812f))) (q (ReplayFast.packedGroup 3 0x97400387e90af6159c2238fc100d23f0a009c005040a0244092827d000600146c280b70afa15ec30c8a651f860e44008c0691f8100360338fc280130024002c00b000a2482004c00b000a0c64001800909160a74001867b1b0a00947df800f00ce3f0456c8fc28013001400589210006002c0028319001215e424580030af60494003856704ba439c7ff8bed00650026001848b000600240058005001a2d040fc8011008e36249318019071e361c90c80291d6a15f44b9400d8016001418c800d0556190c31e93e302490036004800b000a0c6441b821b024900262488002800f36147a682271f39000e003806b000a) (q (ReplayFast.packedGroup 2 0x242bd807d000a36140038001001a3efc0488fff1d6a3f0c8c48010801b002403e80051b0a001c00780671f823f0c8e0856700923e72004c00500fa3614004800d1f810026003821d000201f40028d8500d200247e1400da4c63b940068fbe80134704048400780fa000c05b80a3000a00246c280130002) (ReplayFast.packedGroup 1 0x1877f0016000c003800500fa361400486650002209c10b93250af20a3c155801b1f7e159c03640018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35736 : (runProg 6 (evenMask 217) (s35736,get4 s35736 0) p35736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 23] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 23] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h52 h64 h68 h84 h90 h94 h100 h107 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s35736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z910 90),(R (R (R Z5280 u22 22) u86 86) u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1995 7),Z5730,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2877,Z6964,Z2877,Z2877⟩⟩,⟨⟨Z247,(R (R Z4374 u93 93) u100 100),Z247,Z247⟩,⟨(R (R Z1232 u86 86) u96 96),Z5458,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2207,Z5869,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7127,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4779 u22 22) u86 86),Z440,Z440⟩,⟨Z1554,(R Z5580 u93 93),Z1554,Z1554⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6735 u68 68),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3454,(R Z7359 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R (R Z5215 u22 22) u86 86),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1787,(R Z5655 u100 100),Z1787,Z1787⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6836 u68 68),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3712,Z7605,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R (R Z5300 u22 22) u86 86),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2042,Z5761,Z2042,Z2042⟩,⟨(R u57 Z2936 57),Z7040,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4475 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 Z1322 90),Z5501,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2310,Z6125,Z2310,Z2310⟩,⟨Z3256,Z7164,Z3256,Z3256⟩⟩,⟨⟨Z512,(R Z4825 u93 93),Z512,Z512⟩,⟨(R Z1605 u93 93),(R (R Z5597 u96 96) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2541 121),(R Z6756 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,Z7441,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1871,(R (R Z5672 u100 100) u107 107),Z1871,Z1871⟩,⟨Z2761,(R Z6858 u68 68),Z2761,Z2761⟩,⟨Z3758,(R Z7690 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4042,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5422 u93 93) u107 107),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),(R Z5796 u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2962 121),Z7069,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4554 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1369,(R (R Z5522 u93 93) u100 100),Z1369,Z1369⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6533 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3339,Z7241,Z3339,Z3339⟩⟩,⟨⟨Z551,(R Z4843 u100 100),Z551,Z551⟩,⟨(R u65 Z1698 65),(R Z5616 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,(R Z6785 u68 68),Z2596,Z2596⟩,⟨Z3613,Z7494,Z3613,Z3613⟩⟩,⟨⟨(R u14 Z774 14),(R (R (R Z5247 u22 22) u86 86) u100 100),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1920,(R Z5689 u100 100),Z1920,Z1920⟩,⟨Z2828,(R Z6891 u28 28),Z2828,Z2828⟩,⟨Z3803,(R Z7734 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4215 u22 22) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5442 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z5833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4662,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R (R Z5542 u93 93) u107 107),Z1390,Z1390⟩,⟨Z2429,(R Z6717 u68 68),Z2429,Z2429⟩,⟨Z3390,(R Z7297 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z609 14),Z4883,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1744,(R Z5638 u96 96),Z1744,Z1744⟩,⟨(R u116 Z2646 116),(R Z6810 u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3661,Z7547,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5263 u22 22) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1954,(R Z5705 u100 100),Z1954,Z1954⟩,⟨Z2856,Z6925,Z2856,Z2856⟩,⟨Z3831,Z7771,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z921 20),(R (R (R Z5284 u22 22) u86 86) u107 107),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u71 Z2010 71),Z5737,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2894,(R Z6982 u28 28),Z2894,Z2894⟩⟩,⟨⟨(R Z295 u78 78),(R Z4399 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),Z5471,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u44 44),(R Z5959 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 Z3182 62),(R Z7132 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4783 u22 22) u86 86),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1566,(R Z5585 u93 93),Z1566,Z1566⟩,⟨(R u108 Z2487 108),(R Z6740 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3472,Z7404,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5219 u22 22) u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5659 u100 100),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R (R Z6841 u28 28) u68 68),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3719,Z7613,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3947,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5305 u22 22) u86 86),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2048,Z5772,Z2048,Z2048⟩,⟨(R u57 Z2940 57),Z7046,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4494 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5508,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2320,Z6249,Z2320,Z2320⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7192 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z519,(R Z4830 u96 96),Z519,Z519⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5601 u96 96),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6764 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,(R Z7448 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z5235 u22 22) u86 86) u96 96) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,(R (R Z5677 u100 100) u107 107),Z1897,Z1897⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6866 u68 68),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3763,(R Z7696 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4196 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),(R Z5428 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),(R Z5806 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7075,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4590 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R (R Z5526 u93 93) u100 100),Z1375,Z1375⟩,⟨(R u62 Z2365 62),Z6581,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,(R Z7250 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4848 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1704 65),(R (R Z5624 u96 96) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,(R Z6790 u68 68),Z2625,Z2625⟩,⟨Z3617,Z7515,Z3617,Z3617⟩⟩,⟨⟨Z802,(R (R (R Z5251 u22 22) u86 86) u100 100),Z802,Z802⟩,⟨Z1925,(R Z5693 u100 100),Z1925,Z1925⟩,⟨Z2834,Z6895,Z2834,Z2834⟩,⟨Z3809,(R Z7745 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4232 u22 22) u86 86),Z159,Z159⟩,⟨(R u71 Z1172 71),(R Z5446 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2157 u44 44),Z5842,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3055 121),Z7101,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4686,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1423 90),(R Z5547 u93 93),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2437,(R (R Z6721 u28 28) u68 68),Z2437,Z2437⟩,⟨Z3424,Z7302,Z3424,Z3424⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4888,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1757,(R Z5642 u96 96),Z1757,Z1757⟩,⟨Z2651,(R Z6815 u68 68),Z2651,Z2651⟩,⟨Z3668,(R Z7568 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5267 u22 22) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1973 u118 118),Z5710,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2862,(R Z6936 u28 28),Z2862,Z2862⟩,⟨Z3839,Z7779,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R (R Z5289 u22 22) u86 86),Z943,Z943⟩,⟨(R u71 Z2018 71),Z5742,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6993 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4434 u96 96) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5481,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z2287 108),(R Z5987 u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7145,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u90 Z482 90),Z4802,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1579,(R (R (R Z5589 u96 96) u100 100) u107 107),Z1579,Z1579⟩,⟨Z2507,(R Z6745 u68 68),Z2507,Z2507⟩,⟨Z3505,Z7415,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5223 u22 22) u86 86) u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1817 u107 107),(R Z5664 u100 100),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2726,(R (R Z6847 u28 28) u68 68),Z2726,Z2726⟩,⟨Z3737,Z7624,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4003 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1038,(R (R Z5309 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2055,Z5784,Z2055,Z2055⟩,⟨(R u57 Z2945 57),Z7055,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4512 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R (R Z5512 u93 93) u96 96) u107 107),Z1358,Z1358⟩,⟨Z2339,(R Z6311 u28 28),Z2339,Z2339⟩,⟨Z3319,(R Z7205 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z540,(R Z4834 u96 96),Z540,Z540⟩,⟨(R u1 Z1666 1),(R Z5607 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6771 u68 68),Z2560,Z2560⟩,⟨Z3589,Z7454,Z3589,Z3589⟩⟩,⟨⟨Z758,(R (R (R Z5239 u22 22) u86 86) u96 96),Z758,Z758⟩,⟨Z1902,(R Z5681 u100 100),Z1902,Z1902⟩,⟨(R u62 Z2777 62),(R Z6875 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3778,Z7707,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4204 u22 22) u86 86) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1143 7),(R Z5432 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),(R Z5816 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4614 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,(R (R Z5530 u93 93) u100 100),Z1379,Z1379⟩,⟨Z2402,Z6653,Z2402,Z2402⟩,⟨Z3373,Z7258,Z3373,Z3373⟩⟩,⟨⟨(R u108 Z579 108),(R Z4868 u107 107),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1723,(R Z5629 u96 96),Z1723,Z1723⟩,⟨(R Z2634 u52 52),(R (R Z6796 u28 28) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3633,(R Z7524 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5255 u22 22) u86 86) u100 100),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1937,(R Z5697 u100 100),Z1937,Z1937⟩,⟨Z2848,Z6904,Z2848,Z2848⟩,⟨Z3823,(R Z7751 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4247 u22 22) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),(R Z5450 u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R Z2162 u44 44),Z5852,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3071,Z7107,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4769 u22 22) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5558 u93 93) u107 107),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2449 u107 107),(R Z6725 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3430,(R Z7322 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z651 u93 93),Z4903,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1761 u100 100),(R Z5646 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2657,(R Z6821 u68 68),Z2657,Z2657⟩,⟨Z3689,(R Z7588 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5272 u22 22) u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1977,Z5714,Z1977,Z1977⟩,⟨Z2866,Z6941,Z2866,Z2866⟩,⟨Z3858,Z7802,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z5294 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2023 71),Z5748,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2923 116),Z7001,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4460 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1316 90),Z5487,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),Z6031,(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨(R Z3233 u64 64),Z7153,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z499,(R (R Z4813 u93 93) u96 96),Z499,Z499⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5593 u96 96) u100 100),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u57 Z2521 57),(R Z6751 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3515,Z7427,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z5668 u100 100),Z1831,Z1831⟩,⟨Z2741,(R Z6851 u68 68),Z2741,Z2741⟩,⟨Z3753,Z7667,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R Z5418 u93 93) u96 96),Z1049,Z1049⟩,⟨Z2071,(R Z5789 u107 107),Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z7061,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4524,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1364 u28 28),(R (R Z5517 u93 93) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6493 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3328,Z7219,Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),(R Z4838 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1689 65),(R Z5611 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2584 u52 52),(R Z6780 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3596,Z7468,Z3596,Z3596⟩⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5243 u22 22) u86 86) u96 96),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1909,(R Z5685 u100 100),Z1909,Z1909⟩,⟨(R u62 Z2789 62),Z6887,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,Z7715,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4208 u22 22) u86 86) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5437 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3030 57),Z7090,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4624,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,(R Z5536 u93 93),Z1386,Z1386⟩,⟨Z2413,(R Z6713 u68 68),Z2413,Z2413⟩,⟨Z3384,Z7273,Z3384,Z3384⟩⟩,⟨⟨(R u108 Z591 108),Z4876,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1731,(R Z5633 u96 96),Z1731,Z1731⟩,⟨(R u116 Z2642 116),(R Z6806 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3647,Z7531,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5259 u22 22) u86 86) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1943,(R Z5701 u100 100),Z1943,Z1943⟩,⟨Z2852,Z6919,Z2852,Z2852⟩,⟨Z3827,(R Z7760 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1202,Z5454,Z1202,Z1202⟩,⟨(R u108 Z2177 108),Z5862,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7120,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4773 u22 22) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R Z5565 u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2453 u107 107),(R Z6731 u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3443,(R Z7353 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5211 u22 22) u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1767,(R Z5651 u96 96),Z1767,Z1767⟩,⟨(R u116 Z2694 116),(R Z6831 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3696,(R Z7592 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z859,(R (R Z5276 u22 22) u86 86),Z859,Z859⟩,⟨(R u7 Z1987 7),(R Z5724 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2873,Z6956,Z2873,Z2873⟩,⟨Z3862,Z7822,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5281 u22 22) u86 86) u107 107),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1996 7),Z5731,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6965,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4376 u93 93) u100 100),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5462,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2209,Z5871,Z2209,Z2209⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4780 u22 22) u86 86),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1557,(R Z5582 u93 93),Z1557,Z1557⟩,⟨(R Z2478 u64 64),(R Z6737 u68 68),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3458,Z7398,Z3458,Z3458⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R (R Z5216 u22 22) u86 86),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1788,(R Z5656 u100 100),Z1788,Z1788⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6838 u68 68),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3713,Z7607,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3927 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R (R Z5301 u22 22) u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2044,Z5762,Z2044,Z2044⟩,⟨(R u57 Z2937 57),Z7042,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4478 u100 100) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5502,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2316,Z6149,Z2316,Z2316⟩,⟨Z3257,Z7166,Z3257,Z3257⟩⟩,⟨⟨Z514,(R (R Z4826 u96 96) u100 100),Z514,Z514⟩,⟨Z1614,(R Z5598 u96 96),Z1614,Z1614⟩,⟨(R u121 Z2542 121),(R Z6757 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3524,(R Z7444 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5232 u22 22) u86 86) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1879,(R (R Z5673 u100 100) u107 107),Z1879,Z1879⟩,⟨Z2764,(R Z6860 u68 68),Z2764,Z2764⟩,⟨Z3759,(R Z7691 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4046,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u93 93),(R Z5423 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2079 u100 100),(R Z5799 u107 107),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2963 121),(R Z7072 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4564,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1372,Z1372⟩,⟨(R u62 Z2360 62),(R Z6537 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3341,Z7243,Z3341,Z3341⟩⟩,⟨⟨Z557,(R Z4845 u100 100),Z557,Z557⟩,⟨(R u65 Z1700 65),(R (R Z5617 u96 96) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),(R Z6786 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3614,Z7496,Z3614,Z3614⟩⟩,⟨⟨Z777,(R (R (R Z5248 u22 22) u86 86) u100 100),Z777,Z777⟩,⟨Z1921,(R Z5690 u100 100),Z1921,Z1921⟩,⟨Z2830,Z6892,Z2830,Z2830⟩,⟨Z3805,(R Z7736 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4218 u22 22) u86 86) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5443 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2131 u107 107),Z5834,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z3045 121),Z7098,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4666,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1391,(R Z5543 u93 93),Z1391,Z1391⟩,⟨Z2430,(R Z6718 u68 68),Z2430,Z2430⟩,⟨Z3412,Z7298,Z3412,Z3412⟩⟩,⟨⟨Z615,Z4884,Z615,Z615⟩,⟨Z1746,(R Z5639 u96 96),Z1746,Z1746⟩,⟨(R u116 Z2647 116),(R Z6811 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3663,Z7549,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5264 u22 22) u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1957,(R Z5706 u100 100),Z1957,Z1957⟩,⟨Z2857,Z6927,Z2857,Z2857⟩,⟨Z3833,Z7773,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z922 20),(R (R Z5285 u22 22) u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2012 71),Z5739,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6983,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4422 u96 96) u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u57 Z1250 57),Z5472,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2280 108),(R Z5969 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u62 Z3188 62),(R Z7136 u28 28),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4799 u93 93),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1569,(R Z5586 u93 93),Z1569,Z1569⟩,⟨Z2489,(R Z6741 u68 68),Z2489,Z2489⟩,⟨Z3500,Z7406,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5220 u22 22) u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1814 u100 100),(R Z5660 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2719,(R (R Z6842 u28 28) u68 68),Z2719,Z2719⟩,⟨Z3722,Z7615,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3982 u22 22) u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5306 u22 22) u86 86),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2052,Z5777,Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z7048,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4500 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5509 u93 93) u96 96) u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2332,Z6265,Z2332,Z2332⟩,⟨(R (R Z3261 u125 125) u128 128),Z7195,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z522,(R Z4831 u96 96),Z522,Z522⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5602 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6765 u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3575,(R Z7450 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5236 u22 22) u86 86) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1898,(R (R Z5678 u100 100) u107 107),Z1898,Z1898⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6868 u68 68),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3764,Z7697,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4197 u22 22) u86 86) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),(R Z5429 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5809 u107 107),Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7077,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4594 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R (R Z5527 u93 93) u100 100),Z1376,Z1376⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6617,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3355,(R Z7252 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z573,Z4853,Z573,Z573⟩,⟨Z1706,(R Z5625 u96 96),Z1706,Z1706⟩,⟨Z2629,(R Z6792 u68 68),Z2629,Z2629⟩,⟨Z3619,Z7517,Z3619,Z3619⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5252 u22 22) u86 86) u100 100),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1928,(R Z5694 u100 100),Z1928,Z1928⟩,⟨Z2836,Z6896,Z2836,Z2836⟩,⟨Z3818,(R Z7747 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4235 u22 22) u86 86),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1174 71),(R Z5447 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2159 u44 44),Z5844,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3057 121),Z7102,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4698,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1424 90),(R Z5549 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2441,(R Z6722 u68 68),Z2441,Z2441⟩,⟨Z3425,Z7307,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u78 78),Z4892,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1758,(R Z5643 u96 96),Z1758,Z1758⟩,⟨Z2652,(R Z6817 u68 68),Z2652,Z2652⟩,⟨Z3670,(R Z7578 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5269 u22 22) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5711,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2863,Z6937,Z2863,Z2863⟩,⟨Z3840,Z7781,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,(R (R Z5290 u22 22) u86 86),Z956,Z956⟩,⟨(R u71 Z2019 71),Z5745,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2910 116),(R Z6994 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4442 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1276 121),Z5482,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z6001 u68 68),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3211,Z7147,Z3211,Z3211⟩⟩,⟨⟨(R u90 Z486 90),Z4806,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1597,(R (R Z5590 u96 96) u100 100),Z1597,Z1597⟩,⟨(R u57 Z2509 57),(R Z6747 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3508,Z7416,Z3508,Z3508⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1819,(R Z5665 u100 100),Z1819,Z1819⟩,⟨Z2731,(R Z6848 u68 68),Z2731,Z2731⟩,⟨Z3738,(R Z7633 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R (R Z5310 u22 22) u86 86),Z1041,Z1041⟩,⟨Z2058,Z5785,Z2058,Z2058⟩,⟨(R u57 Z2946 57),(R Z7058 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4514,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1361,(R (R Z5513 u93 93) u96 96),Z1361,Z1361⟩,⟨(R (R Z2342 u110 110) u125 125),Z6329,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3321,Z7210,Z3321,Z3321⟩⟩,⟨⟨(R Z541 u107 107),(R Z4835 u96 96),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z5608 u96 96) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2566,(R Z6772 u68 68),Z2566,Z2566⟩,⟨Z3591,Z7461,Z3591,Z3591⟩⟩,⟨⟨(R u14 Z761 14),(R (R (R Z5240 u22 22) u86 86) u96 96),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1903,(R Z5682 u100 100),Z1903,Z1903⟩,⟨(R u62 Z2780 62),Z6884,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3780,Z7709,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4205 u22 22) u86 86) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R Z5433 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),Z5817,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3021 57),(R Z7085 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4616 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R (R Z5531 u93 93) u100 100),Z1381,Z1381⟩,⟨Z2404,Z6677,Z2404,Z2404⟩,⟨Z3375,Z7265,Z3375,Z3375⟩⟩,⟨⟨(R u108 Z582 108),(R Z4869 u107 107),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1724,(R Z5630 u96 96),Z1724,Z1724⟩,⟨(R Z2635 u52 52),(R Z6798 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3635,(R Z7525 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z5256 u22 22) u86 86) u100 100),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1939,(R Z5698 u100 100),Z1939,Z1939⟩,⟨Z2849,Z6906,Z2849,Z2849⟩,⟨Z3824,(R Z7753 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4248 u22 22) u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1189 20),(R Z5451 u100 100),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u108 Z2164 108),Z5855,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7108 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4770 u22 22) u86 86) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,(R Z5559 u93 93),Z1461,Z1461⟩,⟨(R Z2450 u107 107),(R Z6726 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3434,(R Z7343 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5208 u22 22) u86 86) u93 93),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R Z1762 u100 100),(R Z5647 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2658,(R Z6822 u68 68),Z2658,Z2658⟩,⟨Z3690,(R Z7589 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5273 u22 22) u86 86),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z6946,Z2868,Z2868⟩,⟨Z3859,Z7809,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R (R Z5295 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨(R (R Z2928 u118 118) u128 128),Z7011,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4470 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1317 90),Z5492,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6049,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R Z3234 u64 64),Z7155,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4814 u93 93) u100 100),Z500,Z500⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5594 u96 96) u100 100),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u57 Z2522 57),(R Z6753 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3517,(R Z7434 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5669 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2744,(R Z6853 u68 68),Z2744,Z2744⟩,⟨Z3754,Z7672,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5419 u93 93) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2072,(R Z5790 u107 107),Z2072,Z2072⟩,⟨(R u121 Z2956 121),Z7063,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,Z4526,Z334,Z334⟩,⟨(R Z1365 u28 28),(R (R Z5518 u93 93) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2351 62),(R Z6495 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,Z7222,Z3333,Z3333⟩⟩,⟨⟨Z546,(R (R Z4840 u100 100) u107 107),Z546,Z546⟩,⟨(R u65 Z1692 65),(R Z5612 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),(R Z6782 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3606,Z7471,Z3606,Z3606⟩⟩,⟨⟨(R u14 Z771 14),(R (R (R Z5244 u22 22) u86 86) u96 96),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1911,(R Z5686 u100 100),Z1911,Z1911⟩,⟨Z2825,Z6888,Z2825,Z2825⟩,⟨Z3787,Z7717,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4209 u22 22) u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5438 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5823,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3031 57),Z7092,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4650,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1387,(R Z5537 u93 93),Z1387,Z1387⟩,⟨Z2423,(R Z6714 u68 68),Z2423,Z2423⟩,⟨Z3385,Z7275,Z3385,Z3385⟩⟩,⟨⟨(R Z593 u68 68),Z4877,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1734,(R Z5634 u96 96),Z1734,Z1734⟩,⟨(R u116 Z2643 116),(R Z6807 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3651,Z7539,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5260 u22 22) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1948,(R Z5702 u100 100),Z1948,Z1948⟩,⟨Z2853,(R Z6922 u28 28),Z2853,Z2853⟩,⟨Z3828,(R Z7762 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4342,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5455 u107 107),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5864,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7121,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4776 u22 22) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z5570 u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2454,(R Z6732 u68 68),Z2454,Z2454⟩,⟨Z3446,(R Z7354 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z5212 u22 22) u86 86),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1770,(R Z5652 u96 96),Z1770,Z1770⟩,⟨(R u116 Z2697 116),(R Z6832 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3707,(R Z7594 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R (R Z5277 u22 22) u86 86) u107 107),Z864,Z864⟩,⟨(R u7 Z1990 7),Z5725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2874,Z6960,Z2874,Z2874⟩,⟨Z3863,Z7824,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R (R Z5282 u22 22) u86 86) u107 107),Z917,Z917⟩,⟨(R u7 Z1997 7),Z5735,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2881,Z6968,Z2881,Z2881⟩⟩,⟨⟨(R Z270 u22 22),(R Z4379 u93 93),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5463,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2210 u44 44),Z5872,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4781 u22 22) u86 86),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1560,(R Z5583 u93 93),Z1560,Z1560⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z6738 u28 28) u68 68),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3469,Z7400,Z3469,Z3469⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R (R Z5217 u22 22) u86 86),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1790,(R Z5657 u100 100),Z1790,Z1790⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z6839 u28 28) u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3715,Z7609,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z976 20),(R (R Z5302 u22 22) u86 86),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2046,Z5766,Z2046,Z2046⟩,⟨(R u57 Z2938 57),(R Z7043 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4486 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5504,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2318,Z6151,Z2318,Z2318⟩,⟨(R (R Z3258 u125 125) u128 128),Z7189,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z515,(R Z4827 u96 96),Z515,Z515⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5599 u96 96) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),(R Z6759 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3525,(R Z7445 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5233 u22 22) u86 86) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,(R (R Z5674 u100 100) u107 107),Z1893,Z1893⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6863 u68 68),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3760,(R Z7692 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4193 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,(R Z5425 u93 93),Z1129,Z1129⟩,⟨Z2080,(R Z5800 u107 107),Z2080,Z2080⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7073,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),Z4566,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R (R Z5524 u93 93) u100 100),Z1373,Z1373⟩,⟨(R u62 Z2362 62),(R Z6539 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3351,(R Z7248 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4846 u100 100),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R (R Z5622 u96 96) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6787 u68 68),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3615,(R Z7502 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z783,(R (R (R (R Z5249 u22 22) u86 86) u100 100) u107 107),Z783,Z783⟩,⟨Z1923,(R Z5691 u100 100),Z1923,Z1923⟩,⟨Z2832,Z6893,Z2832,Z2832⟩,⟨Z3806,(R Z7741 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R (R Z4219 u22 22) u86 86) u107 107),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u71 Z1169 71),(R Z5444 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z5836,Z2136,Z2136⟩,⟨(R u121 Z3046 121),Z7099,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4670,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1392,(R Z5544 u93 93),Z1392,Z1392⟩,⟨Z2431,(R Z6719 u68 68),Z2431,Z2431⟩,⟨Z3413,Z7299,Z3413,Z3413⟩⟩,⟨⟨Z618,Z4886,Z618,Z618⟩,⟨Z1755,(R Z5640 u96 96),Z1755,Z1755⟩,⟨(R u116 Z2648 116),(R Z6812 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3665,Z7551,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5265 u22 22) u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1963,(R Z5707 u100 100),Z1963,Z1963⟩,⟨Z2859,Z6932,Z2859,Z2859⟩,⟨Z3835,Z7776,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z926 20),(R (R Z5287 u22 22) u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2013 71),Z5740,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6984,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4423 u96 96) u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5479 u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u108 Z2281 108),(R Z5971 u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u62 Z3189 62),Z7137,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4800 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1574,(R (R Z5587 u96 96) u100 100),Z1574,Z1574⟩,⟨(R u108 Z2498 108),(R Z6742 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3501,Z7412,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5221 u22 22) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5661 u100 100),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2722,(R (R Z6843 u28 28) u68 68),Z2722,Z2722⟩,⟨Z3733,Z7617,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3983 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5307 u22 22) u86 86),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2053,Z5781,Z2053,Z2053⟩,⟨(R u57 Z2942 57),Z7050,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4502 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1341,(R (R Z5510 u93 93) u96 96),Z1341,Z1341⟩,⟨Z2334,Z6273,Z2334,Z2334⟩,⟨(R Z3263 u125 125),Z7202,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z525,(R Z4832 u96 96),Z525,Z525⟩,⟨Z1659,(R Z5603 u96 96),Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6766 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3577,(R Z7452 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5237 u22 22) u86 86) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1899,(R (R Z5679 u100 100) u107 107),Z1899,Z1899⟩,⟨(R Z2771 u125 125),(R Z6869 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3775,Z7704,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4199 u22 22) u86 86) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z5430 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),(R Z5810 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z7079,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),(R Z4602 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,(R (R Z5528 u93 93) u100 100),Z1377,Z1377⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6619,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3359,(R Z7254 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u108 Z576 108),Z4857,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1712,(R Z5626 u96 96),Z1712,Z1712⟩,⟨Z2632,(R Z6793 u68 68),Z2632,Z2632⟩,⟨Z3620,(R Z7522 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z5253 u22 22) u86 86) u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1930,(R Z5695 u100 100),Z1930,Z1930⟩,⟨Z2838,Z6898,Z2838,Z2838⟩,⟨Z3821,(R Z7748 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4238 u22 22) u86 86),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1175 71),(R Z5448 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u44 44),Z5845,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z3059 121),Z7104,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4702,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1430,(R Z5550 u93 93),Z1430,Z1430⟩,⟨Z2443,(R Z6723 u68 68),Z2443,Z2443⟩,⟨Z3427,Z7309,Z3427,Z3427⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4896,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1759 u100 100),(R Z5644 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2655,(R (R Z6819 u28 28) u68 68),Z2655,Z2655⟩,⟨Z3672,Z7581,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5270 u22 22) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5712,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2864,Z6938,Z2864,Z2864⟩,⟨Z3841,Z7797,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R Z5291 u22 22) u86 86),Z958,Z958⟩,⟨(R u71 Z2021 71),Z5746,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2911 116),(R Z6996 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4450 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1277 121),Z5485,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R Z6003 u68 68),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3231,Z7149,Z3231,Z3231⟩⟩,⟨⟨(R Z488 u78 78),Z4811,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1598,(R (R Z5591 u96 96) u100 100),Z1598,Z1598⟩,⟨(R u57 Z2512 57),(R Z6749 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3510,Z7418,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R Z5666 u100 100),Z1822,Z1822⟩,⟨Z2735,(R Z6849 u68 68),Z2735,Z2735⟩,⟨Z3739,Z7636,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4014 u107 107),Z35,Z35⟩,⟨(R Z1044 u22 22),(R (R Z5311 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2059,Z5786,Z2059,Z2059⟩,⟨(R u57 Z2947 57),Z7059,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4516,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1362 u28 28),(R (R Z5515 u93 93) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6409 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3323,Z7216,Z3323,Z3323⟩⟩,⟨⟨(R Z543 u107 107),(R Z4836 u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u1 Z1674 1),(R Z5609 u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2581 u52 52),(R Z6776 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3593,Z7463,Z3593,Z3593⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z5241 u22 22) u86 86) u96 96),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1905,(R Z5683 u100 100),Z1905,Z1905⟩,⟨(R u62 Z2783 62),Z6885,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3782,Z7712,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4206 u22 22) u86 86) u100 100),Z88,Z88⟩,⟨(R u7 Z1146 7),(R (R Z5434 u96 96) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2097 57),Z5818,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3022 57),Z7086,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4618 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R Z5534 u93 93),Z1384,Z1384⟩,⟨Z2407,Z6685,Z2407,Z2407⟩,⟨Z3380,Z7267,Z3380,Z3380⟩⟩,⟨⟨(R u108 Z585 108),(R Z4874 u107 107),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1726,(R Z5631 u96 96),Z1726,Z1726⟩,⟨(R Z2637 u52 52),(R Z6799 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3642,(R Z7526 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z5257 u22 22) u86 86) u100 100),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1940,(R Z5699 u100 100),Z1940,Z1940⟩,⟨Z2850,Z6909,Z2850,Z2850⟩,⟨Z3825,(R Z7754 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4251 u22 22) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1199 20),(R Z5452 u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u108 Z2166 108),Z5857,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7118 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4771 u22 22) u86 86) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,(R Z5560 u93 93),Z1464,Z1464⟩,⟨Z2451,(R Z6728 u68 68),Z2451,Z2451⟩,⟨Z3437,Z7344,Z3437,Z3437⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5209 u22 22) u86 86) u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1763,(R Z5648 u96 96),Z1763,Z1763⟩,⟨Z2665,(R (R Z6829 u28 28) u68 68),Z2665,Z2665⟩,⟨Z3691,(R Z7590 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5274 u22 22) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z5716,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z6948,Z2869,Z2869⟩,⟨Z3860,Z7818,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R (R Z5296 u22 22) u86 86),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2035,(R Z5759 u107 107),Z2035,Z2035⟩,⟨(R u57 Z2933 57),Z7016,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4473 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z5497,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2295,Z6051,Z2295,Z2295⟩,⟨Z3254,Z7157,Z3254,Z3254⟩⟩,⟨⟨Z503,(R Z4821 u93 93),Z503,Z503⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5595 u96 96) u100 100),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨(R u121 Z2535 121),(R (R Z6754 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z7436,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5670 u100 100),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2757,(R Z6855 u68 68),Z2757,Z2757⟩,⟨Z3756,(R Z7688 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),(R Z5420 u93 93),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,(R Z5794 u107 107),Z2076,Z2076⟩,⟨(R u121 Z2957 121),Z7065,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4530,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R (R Z5519 u93 93) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2354 62),Z6497,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,(R Z7238 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z547,(R Z4841 u100 100),Z547,Z547⟩,⟨(R u65 Z1694 65),(R Z5613 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),(R (R Z6783 u28 28) u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3610,Z7473,Z3610,Z3610⟩⟩,⟨⟨(R u14 Z772 14),(R (R (R Z5245 u22 22) u86 86) u96 96),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1914,(R Z5687 u100 100),Z1914,Z1914⟩,⟨Z2826,Z6889,Z2826,Z2826⟩,⟨Z3789,Z7718,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4211 u22 22) u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5440 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5824,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z7095,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z386 u68 68),Z4654,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1388,(R Z5540 u93 93),Z1388,Z1388⟩,⟨Z2425,(R Z6715 u68 68),Z2425,Z2425⟩,⟨Z3386,Z7293,Z3386,Z3386⟩⟩,⟨⟨Z599,Z4881,Z599,Z599⟩,⟨Z1735,(R Z5635 u96 96),Z1735,Z1735⟩,⟨(R u116 Z2644 116),(R (R Z6808 u28 28) u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3653,Z7541,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z5261 u22 22) u86 86),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1949,(R Z5703 u100 100),Z1949,Z1949⟩,⟨Z2854,Z6923,Z2854,Z2854⟩,⟨Z3829,(R Z7767 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4358,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5456,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2200,Z5866,Z2200,Z2200⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7122,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4777 u22 22) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),(R Z5575 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2463,(R Z6733 u68 68),Z2463,Z2463⟩,⟨Z3451,(R Z7355 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u14 Z665 14),(R (R (R Z5213 u22 22) u86 86) u107 107),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1773,(R Z5653 u100 100),Z1773,Z1773⟩,⟨(R u116 Z2703 116),(R Z6833 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3708,(R Z7596 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R Z5278 u22 22) u86 86) u107 107),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1992 7),Z5726,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2875,(R Z6961 u28 28),Z2875,Z2875⟩,⟨Z3864,Z7831,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z919 20),(R (R (R Z5283 u22 22) u86 86) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2007 71),Z5736,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2888,Z6970,Z2888,Z2888⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4394 u93 93),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1235,Z5465,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R Z5957 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 Z3181 62),(R Z7131 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u14 Z458 14),(R (R Z4782 u22 22) u86 86),(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1562,(R Z5584 u93 93),Z1562,Z1562⟩,⟨(R u108 Z2485 108),(R Z6739 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3471,(R Z7401 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z705,(R (R Z5218 u22 22) u86 86),Z705,Z705⟩,⟨Z1791,(R Z5658 u100 100),Z1791,Z1791⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R Z6840 u28 28) u68 68),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3716,Z7612,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3939 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z982 20),(R (R Z5304 u22 22) u86 86),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2047,Z5767,Z2047,Z2047⟩,⟨(R u57 Z2939 57),Z7045,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4490 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 Z1328 90),Z5507,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2319,Z6213,Z2319,Z2319⟩,⟨(R (R Z3259 u125 125) u128 128),Z7191,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z518,(R (R Z4829 u96 96) u107 107),Z518,Z518⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5600 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6761 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,(R Z7446 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5234 u22 22) u86 86) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1894,(R (R Z5675 u100 100) u107 107),Z1894,Z1894⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6864 u68 68),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3762,(R Z7694 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4195 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),(R Z5426 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),(R Z5805 u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7074,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4570,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R (R Z5525 u93 93) u100 100),Z1374,Z1374⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6549 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3352,(R Z7249 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4847 u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R (R Z5623 u96 96) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6788 u68 68),Z2613,Z2613⟩,⟨Z3616,(R Z7512 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z791,(R (R (R Z5250 u22 22) u86 86) u100 100),Z791,Z791⟩,⟨Z1924,(R Z5692 u100 100),Z1924,Z1924⟩,⟨Z2833,Z6894,Z2833,Z2833⟩,⟨Z3808,(R Z7743 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4227 u22 22) u86 86),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u71 Z1171 71),(R (R Z5445 u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2154,Z5841,Z2154,Z2154⟩,⟨(R u121 Z3048 121),Z7100,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4674,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5546 u93 93),Z1393,Z1393⟩,⟨Z2435,(R Z6720 u68 68),Z2435,Z2435⟩,⟨Z3422,Z7300,Z3422,Z3422⟩⟩,⟨⟨Z625,Z4887,Z625,Z625⟩,⟨Z1756,(R Z5641 u96 96),Z1756,Z1756⟩,⟨(R u116 Z2649 116),(R Z6813 u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3666,Z7558,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5266 u22 22) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5709,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2860,Z6933,Z2860,Z2860⟩,⟨Z3837,Z7777,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R (R Z5288 u22 22) u86 86),Z932,Z932⟩,⟨(R u71 Z2016 71),Z5741,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6992 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4424 u96 96) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5480 u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2284 108),(R Z5975 u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u62 Z3191 62),Z7140,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4801 u100 100),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1578,(R (R Z5588 u96 96) u100 100),Z1578,Z1578⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6743 u68 68),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3503,(R Z7413 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5663 u100 100) u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2723,(R (R Z6845 u28 28) u68 68),Z2723,Z2723⟩,⟨Z3735,Z7622,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5308 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2054,Z5782,Z2054,Z2054⟩,⟨(R u57 Z2943 57),Z7054,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4508 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1355,(R (R Z5511 u93 93) u96 96),Z1355,Z1355⟩,⟨Z2336,(R Z6309 u28 28),Z2336,Z2336⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩,⟨⟨Z531,(R Z4833 u96 96),Z531,Z531⟩,⟨(R u1 Z1663 1),(R Z5606 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R (R Z6769 u28 28) u68 68),Z2556,Z2556⟩,⟨Z3579,Z7453,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z5238 u22 22) u86 86) u96 96) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1900,(R Z5680 u100 100),Z1900,Z1900⟩,⟨(R u62 Z2774 62),(R Z6873 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3776,Z7705,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4203 u22 22) u86 86) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),(R (R Z5431 u96 96) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z5812 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3019 57),Z7082,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4610 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R (R Z5529 u93 93) u100 100),Z1378,Z1378⟩,⟨Z2401,Z6633,Z2401,Z2401⟩,⟨Z3372,Z7257,Z3372,Z3372⟩⟩,⟨⟨Z578,Z4866,Z578,Z578⟩,⟨Z1718,(R Z5627 u96 96),Z1718,Z1718⟩,⟨Z2633,(R Z6795 u68 68),Z2633,Z2633⟩,⟨Z3632,(R Z7523 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z5254 u22 22) u86 86) u100 100),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1931,(R Z5696 u100 100),Z1931,Z1931⟩,⟨Z2842,Z6900,Z2842,Z2842⟩,⟨Z3822,(R Z7749 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4240 u22 22) u86 86),Z163,Z163⟩,⟨Z1182,(R Z5449 u100 100),Z1182,Z1182⟩,⟨Z2161,Z5850,Z2161,Z2161⟩,⟨(R Z3069 u107 107),Z7106,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1436 90),(R (R Z5557 u93 93) u107 107),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2448 u107 107),(R Z6724 u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3428,(R Z7310 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4899,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1760 u100 100),(R Z5645 u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2656,(R Z6820 u68 68),Z2656,Z2656⟩,⟨Z3677,Z7583,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5271 u22 22) u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5713,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2865,Z6939,Z2865,Z2865⟩,⟨Z3854,Z7800,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R (R Z5292 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2022 71),Z5747,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,(R Z6998 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z315 7),(R Z4455 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z5486,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),Z6029,(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨(R Z3232 u64 64),Z7152,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z493,Z4812,Z493,Z493⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5592 u96 96) u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u57 Z2518 57),(R Z6750 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3512,Z7420,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5226 u22 22) u86 86) u93 93) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z5667 u100 100),Z1825,Z1825⟩,⟨Z2740,(R Z6850 u68 68),Z2740,Z2740⟩,⟨Z3750,(R Z7647 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4022,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),(R (R Z5312 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2070,Z5788,Z2070,Z2070⟩,⟨(R u57 Z2948 57),Z7060,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4518 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),(R (R Z5516 u93 93) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6411 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3326,(R Z7217 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z544 u107 107),(R Z4837 u96 96),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u1 Z1675 1),(R Z5610 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2582 u52 52),(R Z6779 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3595,Z7465,Z3595,Z3595⟩⟩,⟨⟨Z768,(R (R (R Z5242 u22 22) u86 86) u96 96),Z768,Z768⟩,⟨Z1908,(R Z5684 u100 100),Z1908,Z1908⟩,⟨(R u62 Z2786 62),Z6886,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3784,Z7713,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4207 u22 22) u86 86) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5435 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z5820,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3029 57),Z7088,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4619 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1385,(R Z5535 u93 93),Z1385,Z1385⟩,⟨Z2408,Z6705,Z2408,Z2408⟩,⟨Z3382,Z7269,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z588 108),(R Z4875 u107 107),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1729,(R Z5632 u96 96),Z1729,Z1729⟩,⟨(R u116 Z2640 116),(R Z6801 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3645,(R Z7530 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z811,(R (R Z5258 u22 22) u86 86),Z811,Z811⟩,⟨Z1942,(R Z5700 u100 100),Z1942,Z1942⟩,⟨Z2851,Z6918,Z2851,Z2851⟩,⟨Z3826,(R Z7756 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1200 20),(R Z5453 u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2171,Z5858,Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7119,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4772 u22 22) u86 86) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),(R Z5564 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2452 u107 107),(R Z6730 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3439,Z7350,Z3439,Z3439⟩⟩,⟨⟨(R u14 Z656 14),(R (R (R Z5210 u22 22) u86 86) u100 100),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1764 u100 100),(R Z5650 u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2693 116),(R Z6830 u68 68),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3692,(R Z7591 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5275 u22 22) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1986 7),(R Z5723 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2872,Z6950,Z2872,Z2872⟩,⟨Z3861,Z7820,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5299 u22 22) u86 86),Z969,Z969⟩,⟨Z2041,(R Z5760 u107 107),Z2041,Z2041⟩,⟨(R u57 Z2935 57),Z7019,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4474 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5498,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2306,Z6057,Z2306,Z2306⟩,⟨Z3255,Z7158,Z3255,Z3255⟩⟩,⟨⟨Z509,(R Z4824 u93 93),Z509,Z509⟩,⟨(R Z1604 u96 96),(R (R Z5596 u96 96) u100 100),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2538 121),(R Z6755 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,Z7437,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5230 u22 22) u86 86) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5671 u100 100),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2758,(R Z6856 u68 68),Z2758,Z2758⟩,⟨Z3757,(R Z7689 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4038,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5421 u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),(R Z5795 u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2961 121),Z7068,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4552,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1368,(R (R Z5521 u93 93) u100 100),Z1368,Z1368⟩,⟨(R u62 Z2356 62),Z6513,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,Z7240,Z3337,Z3337⟩⟩,⟨⟨Z548,(R Z4842 u100 100),Z548,Z548⟩,⟨(R u65 Z1695 65),(R Z5615 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),(R Z6784 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3611,(R Z7491 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u14 Z773 14),(R (R (R Z5246 u22 22) u86 86) u96 96),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1919,(R Z5688 u100 100),Z1919,Z1919⟩,⟨Z2827,Z6890,Z2827,Z2827⟩,⟨Z3801,(R Z7733 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4212 u22 22) u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5441 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7096,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4658,Z387,Z387⟩,⟨Z1389,(R Z5541 u93 93),Z1389,Z1389⟩,⟨Z2426,(R Z6716 u68 68),Z2426,Z2426⟩,⟨Z3388,Z7294,Z3388,Z3388⟩⟩,⟨⟨(R u14 Z602 14),Z4882,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1743,(R Z5636 u96 96),Z1743,Z1743⟩,⟨(R u116 Z2645 116),(R Z6809 u68 68),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3656,Z7546,Z3656,Z3656⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5262 u22 22) u86 86),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1951,(R Z5704 u100 100),Z1951,Z1951⟩,⟨Z2855,Z6924,Z2855,Z2855⟩,⟨Z3830,Z7769,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4365,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5457,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7123,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z436,(R (R Z4778 u22 22) u86 86),Z436,Z436⟩,⟨Z1553,(R Z5576 u93 93),Z1553,Z1553⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6734 u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3452,(R Z7357 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z5214 u22 22) u86 86),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1779,(R (R Z5654 u100 100) u107 107),Z1779,Z1779⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6834 u68 68),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3710,Z7597,Z3710,Z3710⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5279 u22 22) u86 86) u107 107),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1993 7),Z5728,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2876,Z6963,Z2876,Z2876⟩,⟨Z3866,Z7834,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35736 ok35736)
